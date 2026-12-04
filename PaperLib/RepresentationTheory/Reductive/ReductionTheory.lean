module

public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import PaperLib.GroupTheory.ArithmeticLattice.Lattice
public import PaperLib.Meta.Megatheorem
public import PaperLib.RepresentationTheory.ReductiveGroup.ArithmeticSubgroups
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic

import PaperLib.RepresentationTheory.ReductiveGroup.AlgebraicTori
import PaperLib.RepresentationTheory.ReductiveGroup.TorusDecomposition
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Derived.Character
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Descent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Derived
import TauCeti.Algebra.AlgebraicGroup.Semisimple.RadicalQuotient
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Center
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Descent
import TauCeti.Algebra.AlgebraicGroup.Solvable.Radical.Reductive
import TauCeti.Algebra.Bialgebra.Augmentation
import TauCeti.Algebra.Bialgebra.GroupLike.Map
import TauCeti.RingTheory.Idempotents.Connected.Component

/-!
# Reduction Theory, Unimodular Real Subgroups, and Siegel Fundamental Sets

For a closed linear algebraic `ℚ`-group `G = Spec(H) ⊆ GL_{n, ℚ}` with coordinate Hopf `ℚ`-algebra
`H = O(GL_{n, ℚ}) / I`, this module develops the unimodular real subgroup
`G(ℝ)^1 = ⋂_{χ ∈ X^*(G)_ℚ} ker(|χ_ℝ|)` and real cocharacter cones, proves unconditionally under
standard Lean axioms the reductive character–cocharacter pairing theorem and both necessity
directions of the Borel–Harish-Chandra and Godement criteria, and records the Borel–Harish-Chandra
fundamental theorem of reduction theory asserting the existence of a finite-Haar-measure covering
Siegel set on `G(ℝ)^1`.

## Main definitions

* `PaperLib.ReductiveGroup.unimodularRealPointsSubgroup`: the closed subgroup
  `G(ℝ)^1 = ⋂_{χ ∈ GroupLike ℚ H} ker(|χ_ℝ|) ≤ G(ℝ)`.
* `PaperLib.ReductiveGroup.unimodularIntegralSubgroup`: the integral subgroup `G(ℤ)^1 ≤ G(ℝ)^1`.
* `PaperLib.ReductiveGroup.realPointOfCocharacter`: the group homomorphism `ℝˣ →* G(ℝ)` induced by
  a `ℚ`-cocharacter `H →ₐc[ℚ] ℚ[T; T⁻¹]`.
* `PaperLib.ReductiveGroup.unimodularCocharCone`: the real cocharacter cone
  `A_t(λ₁, …, λ_r) ⊆ G(ℝ)^1`.

## Main results

* `PaperLib.ReductiveGroup.integralSubgroup_le_unimodularRealPointsSubgroup`: `G(ℤ) ≤ G(ℝ)^1`
  under standard Lean axioms.
* `PaperLib.ReductiveGroup.exists_cocharacter_pairing_ne_zero_of_groupLike_ne_one`: every
  nontrivial `ℚ`-character of a connected reductive `ℚ`-group pairs nontrivially with some
  `ℚ`-cocharacter (standard Lean axioms).
* `PaperLib.ReductiveGroup.subsingleton_groupLike_of_isLattice`: necessity of character triviality
  for finite Haar covolume of an arithmetic subgroup (standard Lean axioms).
* `PaperLib.ReductiveGroup.trivial_cocharacter_of_isUniformLattice`: necessity of `ℚ`-anisotropy
  for cocompactness of an arithmetic subgroup (standard Lean axioms).
* `PaperLib.ReductiveGroup.borel_harish_chandra_siegel_fundamental_set`: the Borel–Harish-Chandra
  fundamental theorem of reduction theory (`megatheorem`) producing a finite-Haar-measure covering
  Siegel set `K · A_t · ω` for `G(ℤ)^1` in `G(ℝ)^1`.
* `PaperLib.ReductiveGroup.isLattice_unimodularIntegralSubgroup`: `@[megatheorem_corollary]`
  consequence that `G(ℤ)^1` is always a Haar lattice in `G(ℝ)^1`.

## References

* A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. (2) **75**
  (1962), 485–535, Theorems 6.5, 7.8, 9.4, and 11.8 (DOI: `10.2307/1970210`).
* A. Borel, *Introduction aux groupes arithmétiques*, Publications de l'Institut de Mathématique
  de l'Université de Strasbourg XV, Hermann, Paris (1969), Théorème 13.1 and Corollaire 13.2.
* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Pure and Applied Mathematics
  **139**, Academic Press, Boston (1994), Theorem 4.15 (DOI: `10.1016/s0079-8169(08)x6121-5`).
* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete **68**, Springer, Berlin (1972) (DOI: `10.1007/978-3-642-86426-1`).

-/

public section

open CategoryTheory Matrix MeasureTheory Topology WithConv
open scoped LaurentPolynomial Pointwise TensorProduct

namespace PaperLib.ReductiveGroup

/-! ### 1. Unimodular real subgroup `G(ℝ)^1` and real cocharacter cones -/

private lemma eval_groupLike_mul {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (χ : GroupLike ℚ (HopfAlgebra.generalLinearQuotient ℚ n I).obj)
    (g₁ g₂ : ↥(HopfAlgebra.realPointsSubgroup I)) :
    ((HopfAlgebra.realPointsMulEquiv I).symm (g₁ * g₂)).ofConv (χ : _) =
      ((HopfAlgebra.realPointsMulEquiv I).symm g₁).ofConv (χ : _) *
        ((HopfAlgebra.realPointsMulEquiv I).symm g₂).ofConv (χ : _) := by
  rw [map_mul]
  change (toConv ((HopfAlgebra.realPointsMulEquiv I).symm g₁).ofConv *
    toConv ((HopfAlgebra.realPointsMulEquiv I).symm g₂).ofConv) (χ : _) = _
  rw [AlgHom.convMul_apply, χ.isGroupLikeElem_val.comul_eq_tmul_self]; simp

private lemma eval_groupLike_one {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (χ : GroupLike ℚ (HopfAlgebra.generalLinearQuotient ℚ n I).obj) :
    ((HopfAlgebra.realPointsMulEquiv I).symm 1).ofConv (χ : _) = 1 := by
  rw [map_one]
  change (1 : WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] ℝ)).ofConv (χ : _) = 1
  rw [AlgHom.convOne_apply, χ.isGroupLikeElem_val.counit_eq_one, map_one]

private lemma eval_groupLike_inv {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (χ : GroupLike ℚ (HopfAlgebra.generalLinearQuotient ℚ n I).obj)
    (g : ↥(HopfAlgebra.realPointsSubgroup I)) :
    ((HopfAlgebra.realPointsMulEquiv I).symm g⁻¹).ofConv (χ : _) =
      (((HopfAlgebra.realPointsMulEquiv I).symm g).ofConv (χ : _))⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← eval_groupLike_mul, mul_inv_cancel, eval_groupLike_one])

private lemma eval_groupLike_ne_zero {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (χ : GroupLike ℚ (HopfAlgebra.generalLinearQuotient ℚ n I).obj)
    (g : ↥(HopfAlgebra.realPointsSubgroup I)) :
    ((HopfAlgebra.realPointsMulEquiv I).symm g).ofConv (χ : _) ≠ 0 := fun h0 ↦ by
  have hmul : ((HopfAlgebra.realPointsMulEquiv I).symm g).ofConv (χ : _) *
      ((HopfAlgebra.realPointsMulEquiv I).symm g⁻¹).ofConv (χ : _) = 1 := by
    rw [← eval_groupLike_mul, mul_inv_cancel, eval_groupLike_one]
  rw [h0, zero_mul] at hmul; exact zero_ne_one hmul

/-- The **unimodular real subgroup** `G(ℝ)^1 = ⋂_{χ ∈ GroupLike ℚ H} ker(|χ_ℝ|) ≤ G(ℝ)` cut out
by unit modulus on all `ℚ`-rational characters of `G = Spec(O(GL_{n, ℚ}) / I)`. -/
noncomputable def unimodularRealPointsSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    Subgroup ↥(HopfAlgebra.realPointsSubgroup I) where
  carrier := { g | ∀ χ : GroupLike ℚ (HopfAlgebra.generalLinearQuotient ℚ n I).obj,
    |((HopfAlgebra.realPointsMulEquiv I).symm g).ofConv (χ : _)| = 1 }
  mul_mem' {a b} ha hb χ := by
    rw [eval_groupLike_mul, abs_mul, ha χ, hb χ, mul_one]
  one_mem' χ := by rw [eval_groupLike_one, abs_one]
  inv_mem' {a} ha χ := by rw [eval_groupLike_inv, abs_inv, ha χ, inv_one]

/-- Membership characterization for `unimodularRealPointsSubgroup`. -/
theorem mem_unimodularRealPointsSubgroup_iff {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (g : ↥(HopfAlgebra.realPointsSubgroup I)) :
    g ∈ unimodularRealPointsSubgroup I ↔
      ∀ χ : GroupLike ℚ (HopfAlgebra.generalLinearQuotient ℚ n I).obj,
        |((HopfAlgebra.realPointsMulEquiv I).symm g).ofConv (χ : _)| = 1 := Iff.rfl

/-- `unimodularRealPointsSubgroup I` is a closed subgroup of `realPointsSubgroup I`. -/
theorem isClosed_unimodularRealPointsSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    IsClosed (unimodularRealPointsSubgroup I : Set ↥(HopfAlgebra.realPointsSubgroup I)) := by
  have heq : (unimodularRealPointsSubgroup I : Set ↥(HopfAlgebra.realPointsSubgroup I)) =
      ⋂ χ : GroupLike ℚ (HopfAlgebra.generalLinearQuotient ℚ n I).obj,
        (fun g : ↥(HopfAlgebra.realPointsSubgroup I) ↦
          |((HopfAlgebra.realPointsContinuousMulEquiv I).symm g).ofConv (χ : _)|) ⁻¹' {1} := by
    ext g
    simp only [SetLike.mem_coe, mem_unimodularRealPointsSubgroup_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff]
    have hsymm : (HopfAlgebra.realPointsContinuousMulEquiv I).symm g =
        (HopfAlgebra.realPointsMulEquiv I).symm g :=
      congrArg (fun e : _ ≃* _ ↦ e.symm g) (HopfAlgebra.coe_realPointsContinuousMulEquiv I)
    simp only [hsymm]
  rw [heq]
  exact isClosed_iInter fun χ ↦ isClosed_singleton.preimage
    ((TauCeti.PointTopology.continuous_eval_ofConv (k := ℚ) (R := ℝ)
        (χ : (HopfAlgebra.generalLinearQuotient ℚ n I).obj)).comp
      (HopfAlgebra.realPointsContinuousMulEquiv I).symm.continuous).abs

/-- `↥(unimodularRealPointsSubgroup I)` is second-countable in its subspace topology. -/
instance instSecondCountableTopologyUnimodularRealPointsSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    SecondCountableTopology ↥(unimodularRealPointsSubgroup I) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- `↥(unimodularRealPointsSubgroup I)` is locally compact as a closed subgroup of `G(ℝ)`. -/
instance instLocallyCompactSpaceUnimodularRealPointsSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    LocallyCompactSpace ↥(unimodularRealPointsSubgroup I) :=
  (isClosed_unimodularRealPointsSubgroup I).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- The subtype measurable space on `↥(unimodularRealPointsSubgroup I)` is its Borel σ-algebra. -/
instance instBorelSpaceUnimodularRealPointsSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    BorelSpace ↥(unimodularRealPointsSubgroup I) :=
  Subtype.borelSpace _

/-- When `G` admits no nontrivial `ℚ`-character, `G(ℝ)^1 = G(ℝ)`. -/
@[simp] theorem unimodularRealPointsSubgroup_eq_top_of_subsingleton {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hsub : Subsingleton (GroupLike ℚ (HopfAlgebra.generalLinearQuotient ℚ n I).obj)) :
    unimodularRealPointsSubgroup I = ⊤ := by
  ext g
  simp only [Subgroup.mem_top, iff_true, mem_unimodularRealPointsSubgroup_iff]
  intro χ
  rw [hsub.elim χ 1, GroupLike.val_one, map_one, abs_one]

/-- Topological group isomorphism `G(ℝ)^1 ≃ₜ* G(ℝ)` when `G` has trivial `ℚ`-character group. -/
noncomputable def unimodularRealPointsTopEquiv {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hsub : Subsingleton (GroupLike ℚ (HopfAlgebra.generalLinearQuotient ℚ n I).obj)) :
    ↥(unimodularRealPointsSubgroup I) ≃ₜ* ↥(HopfAlgebra.realPointsSubgroup I) where
  toFun g := g.1
  invFun g := ⟨g, by rw [unimodularRealPointsSubgroup_eq_top_of_subsingleton I hsub]; trivial⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

private noncomputable def glEntryGen (n : ℕ) :
    (Fin n × Fin n) ⊕ (Fin n × Fin n) → TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n
  | .inl ij =>
    TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℚ n
      (TauCeti.GeneralLinear.coordinateRingMap ℚ n (MvPolynomial.X ij))
  | .inr ij =>
    HopfAlgebra.antipode ℚ (A := TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)
      (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℚ n
        (TauCeti.GeneralLinear.coordinateRingMap ℚ n (MvPolynomial.X ij)))

private lemma aeval_glEntryGen_surjective (n : ℕ) :
    Function.Surjective (MvPolynomial.aeval (R := ℚ) (glEntryGen n)) := by
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]
  refine top_unique ?_
  rw [← TauCeti.GeneralLinear.adjoin_coordinateHopfAlgebra_X_union_antipode_X ℚ n,
    Algebra.adjoin_le_iff]
  rintro x (⟨ij, rfl⟩ | ⟨ij, rfl⟩)
  · exact Algebra.subset_adjoin ⟨.inl ij, rfl⟩
  · exact Algebra.subset_adjoin ⟨.inr ij, rfl⟩

private lemma exists_denom_mul_eval_int {n : ℕ}
    (P : MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℚ) :
    ∃ D : ℕ, 0 < D ∧
      ∀ v : (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℤ,
        ∃ z : ℤ, (D : ℚ) * MvPolynomial.eval (fun k ↦ (v k : ℚ)) P = (z : ℚ) := by
  classical
  let D : ℕ := ∏ m ∈ P.support, (P.coeff m).den
  have hDpos : 0 < D := Finset.prod_pos fun m _ ↦ (P.coeff m).pos
  refine ⟨D, hDpos, fun v ↦ ?_⟩
  have hterm : ∀ m ∈ P.support,
      ∃ z : ℤ, (D : ℚ) * (P.coeff m * ∏ k, (v k : ℚ) ^ m k) = (z : ℚ) := by
    intro m hm
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun s ↦ (P.coeff s).den) hm
    have hD_eq : D = (P.coeff m).den * q := hq
    refine ⟨(q : ℤ) * (P.coeff m).num * ∏ k, v k ^ m k, ?_⟩
    have hden0 : ((P.coeff m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff m).pos.ne'
    have hmul : ((P.coeff m).den : ℚ) * P.coeff m = (P.coeff m).num := by
      conv_lhs => rhs; rw [← Rat.num_div_den (P.coeff m)]
      exact mul_div_cancel₀ _ hden0
    have hprod : ((∏ k, v k ^ m k : ℤ) : ℚ) = ∏ k, (v k : ℚ) ^ m k := by push_cast; rfl
    rw [hD_eq, Nat.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast, hprod]
    calc (((P.coeff m).den : ℚ) * (q : ℚ)) * (P.coeff m * ∏ k, (v k : ℚ) ^ m k)
        = (q : ℚ) * (((P.coeff m).den : ℚ) * P.coeff m) * ∏ k, (v k : ℚ) ^ m k := by ring
      _ = (q : ℚ) * (P.coeff m).num * ∏ k, (v k : ℚ) ^ m k := by rw [hmul]
  choose z hz using hterm
  refine ⟨∑ m : P.support, z m.1 m.2, ?_⟩
  rw [MvPolynomial.eval_eq', Finset.mul_sum, Int.cast_sum, ← Finset.sum_attach P.support]
  exact Finset.sum_congr rfl fun m _ ↦ hz m.1 m.2

private lemma rat_abs_eq_one_of_forall_zpow_mul_int {q : ℚ} (hq : q ≠ 0) {D : ℕ} (hD : 0 < D)
    (h : ∀ k : ℤ, ∃ z : ℤ, (D : ℚ) * q ^ k = (z : ℚ)) :
    |q| = 1 := by
  have hden_one : ∀ r : ℚ, (∀ k : ℕ, ∃ z : ℤ, (D : ℚ) * r ^ k = (z : ℚ)) → r.den = 1 := by
    intro r hr
    by_contra hne
    have hgt : 1 < r.den := Nat.lt_of_le_of_ne r.pos (Ne.symm hne)
    let k : ℕ := D + 1
    obtain ⟨z, hz⟩ := hr k
    have hpow : r ^ k = ((r.num ^ k : ℤ) : ℚ) / ((r.den ^ k : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den r]
      rw [div_pow]; norm_cast
    rw [hpow] at hz
    have hden_pos : ((r.den ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos r.pos k).ne'
    have hmul : (D : ℚ) * (r.num ^ k : ℤ) = (z : ℚ) * (r.den ^ k : ℕ) := by
      have := congrArg (· * ((r.den ^ k : ℕ) : ℚ)) hz
      simp only [mul_assoc, div_mul_cancel₀ _ hden_pos] at this; exact this
    have hint : (D : ℤ) * r.num ^ k = z * (r.den ^ k : ℕ) := by exact_mod_cast hmul
    have hdvd_nat : r.den ^ k ∣ D * r.num.natAbs ^ k := by
      have := Int.natAbs_dvd_natAbs.mpr (show ((r.den ^ k : ℕ) : ℤ) ∣ (D : ℤ) * r.num ^ k from
        ⟨z, by linarith⟩)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hle : r.den ^ k ≤ D :=
      Nat.le_of_dvd hD (((r.reduced.symm).pow k k).dvd_of_dvd_mul_right hdvd_nat)
    have hlt : k < r.den ^ k := Nat.lt_pow_self hgt
    omega
  have hq_den : q.den = 1 := hden_one q fun k ↦ by simpa using h (k : ℤ)
  have hqi_den : (q⁻¹).den = 1 := hden_one q⁻¹ fun k ↦ by
    simpa [_root_.zpow_neg, inv_pow] using h (-(k : ℤ))
  have hq_int : q = (q.num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [hq_den, Nat.cast_one, div_one]
  have hqi_int : q⁻¹ = ((q⁻¹).num : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q⁻¹]
    rw [hqi_den, Nat.cast_one, div_one]
  have hmul1 : q.num * (q⁻¹).num = 1 := by
    have : ((q.num * (q⁻¹).num : ℤ) : ℚ) = 1 := by
      rw [Int.cast_mul, ← hq_int, ← hqi_int, mul_inv_cancel₀ hq]
    exact_mod_cast this
  have h1 : |q.num| = 1 :=
    Int.isUnit_iff_abs_eq.mp ⟨⟨q.num, (q⁻¹).num, hmul1, mul_comm q.num (q⁻¹).num ▸ hmul1⟩, rfl⟩
  rw [hq_int]; exact_mod_cast h1

private lemma realPointsMulEquiv_symm_mk {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (g : ↥(HopfAlgebra.realPointsSubgroup I))
    (x : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n) :
    ((HopfAlgebra.realPointsMulEquiv I).symm g).ofConv (Ideal.Quotient.mkₐ ℚ I.toIdeal x) =
      ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).symm g.1).ofConv x := by
  have hcoe :=
    HopfAlgebra.coe_realPointsMulEquiv_apply I ((HopfAlgebra.realPointsMulEquiv I).symm g)
  rw [MulEquiv.apply_symm_apply] at hcoe
  have hq := congrArg (TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).symm hcoe
  rw [MulEquiv.symm_apply_apply] at hq
  have hpt := congrArg (fun p : WithConv (_ →ₐ[ℚ] ℝ) ↦ p.ofConv x) hq.symm
  rwa [TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply] at hpt

/-- Every integral point `γ ∈ G(ℤ)` belongs to `G(ℝ)^1` under standard Lean axioms. -/
theorem integralSubgroup_le_unimodularRealPointsSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    HopfAlgebra.integralSubgroup I ≤ unimodularRealPointsSubgroup I := by
  intro γ hγ χ
  obtain ⟨x, hx⟩ := Ideal.Quotient.mkₐ_surjective ℚ I.toIdeal (χ : _)
  obtain ⟨P, rfl⟩ := aeval_glEntryGen_surjective n x
  obtain ⟨D, hDpos, hD⟩ := exists_denom_mul_eval_int P
  have heval_int : ∀ g : ↥(HopfAlgebra.realPointsSubgroup I), g ∈ HopfAlgebra.integralSubgroup I →
      ∃ q : ℚ, ((HopfAlgebra.realPointsMulEquiv I).symm g).ofConv (χ : _) = (q : ℝ) ∧
        ∃ z : ℤ, (D : ℚ) * q = (z : ℚ) := by
    intro g hg
    obtain ⟨g₀, hg₀⟩ := (HopfAlgebra.mem_integralSubgroup_iff).mp hg
    let v : (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℤ
      | .inl ij => (g₀ : Matrix (Fin n) (Fin n) ℤ) ij.1 ij.2
      | .inr ij => (↑g₀⁻¹ : Matrix (Fin n) (Fin n) ℤ) ij.1 ij.2
    refine ⟨MvPolynomial.eval (fun k ↦ (v k : ℚ)) P, ?_, hD v⟩
    rw [← hx, realPointsMulEquiv_symm_mk]
    have hcomp : ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).symm g.1).ofConv.comp
        (MvPolynomial.aeval (R := ℚ) (glEntryGen n)) =
        MvPolynomial.aeval (R := ℚ) (fun k ↦ ((v k : ℚ) : ℝ)) := by
      apply MvPolynomial.algHom_ext; intro k
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X]
      have hmat : (g.1 : Matrix (Fin n) (Fin n) ℝ) =
          (g₀ : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ) := by rw [← hg₀]; rfl
      have hmat_inv : (↑g.1⁻¹ : Matrix (Fin n) (Fin n) ℝ) =
          (↑g₀⁻¹ : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ) := by
        have hinv : g.1⁻¹ = Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) g₀⁻¹ := by
          rw [map_inv, hg₀]
        rw [hinv]; rfl
      cases k with
      | inl ij =>
        have hM := (TauCeti.GeneralLinear.pointsMulEquiv_apply (R := ℚ) (A := ℝ) n
          ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).symm g.1)).symm
        rw [MulEquiv.apply_symm_apply] at hM
        have hent := congrArg (fun M : Matrix.GeneralLinearGroup (Fin n) ℝ ↦
          (M : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2) hM
        rw [TauCeti.GeneralLinear.pointToGeneralLinear_apply] at hent
        simp [glEntryGen, v, hmat, Matrix.map_apply, Int.coe_castRingHom, Rat.cast_intCast]
      | inr ij =>
        have hS := (TauCeti.GeneralLinear.coe_inv_pointsMulEquiv_apply (R := ℚ) (A := ℝ) n
          ((TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) n).symm g.1) ij.1 ij.2).symm
        rw [MulEquiv.apply_symm_apply] at hS
        simpa [glEntryGen, v, hmat_inv, Matrix.map_apply, Int.coe_castRingHom,
          Rat.cast_intCast] using hS
    have happ := AlgHom.congr_fun hcomp P
    simp only [AlgHom.coe_comp, Function.comp_apply] at happ
    rw [happ, MvPolynomial.aeval_def, MvPolynomial.eval]
    change MvPolynomial.eval₂ ((algebraMap ℚ ℝ).comp (RingHom.id ℚ))
      (fun k ↦ algebraMap ℚ ℝ (v k : ℚ)) P =
      algebraMap ℚ ℝ (MvPolynomial.eval₂ (RingHom.id ℚ) (fun k ↦ (v k : ℚ)) P)
    exact (MvPolynomial.hom_eval₂ P (RingHom.id ℚ) (algebraMap ℚ ℝ) (fun k ↦ (v k : ℚ))).symm
  obtain ⟨q, hq_eq, _⟩ := heval_int γ hγ
  have hq_ne : q ≠ 0 := fun h0 ↦ eval_groupLike_ne_zero I χ γ (by rw [hq_eq, h0, Rat.cast_zero])
  have hpow_z : ∀ k : ℤ, ∃ z : ℤ, (D : ℚ) * q ^ k = (z : ℚ) := by
    intro k
    obtain ⟨qk, hqk_eq, hqk_z⟩ := heval_int (γ ^ k) (zpow_mem hγ k)
    have heq_pow : ((HopfAlgebra.realPointsMulEquiv I).symm (γ ^ k)).ofConv (χ : _) =
        (((HopfAlgebra.realPointsMulEquiv I).symm γ).ofConv (χ : _)) ^ k := by
      let f : ↥(HopfAlgebra.realPointsSubgroup I) →* ℝˣ :=
        { toFun := fun g ↦ Units.mk0 (((HopfAlgebra.realPointsMulEquiv I).symm g).ofConv (χ : _))
            (eval_groupLike_ne_zero I χ g)
          map_one' := Units.ext (eval_groupLike_one I χ)
          map_mul' := fun a b ↦ Units.ext (eval_groupLike_mul I χ a b) }
      simpa [f] using congrArg Units.val (map_zpow f γ k)
    have hqk_val : qk = q ^ k := by
      apply Rat.cast_injective (α := ℝ); rw [← hqk_eq, heq_pow, hq_eq]; push_cast; rfl
    rwa [← hqk_val]
  rw [hq_eq]
  exact_mod_cast rat_abs_eq_one_of_forall_zpow_mul_int hq_ne hDpos hpow_z

/-- The integral subgroup `G(ℤ)^1 = G(ℤ)` viewed inside `G(ℝ)^1`. -/
noncomputable def unimodularIntegralSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    Subgroup ↥(unimodularRealPointsSubgroup I) :=
  (HopfAlgebra.integralSubgroup I).subgroupOf (unimodularRealPointsSubgroup I)

/-- Transporting `G(ℤ)^1` along `unimodularRealPointsTopEquiv` recovers `G(ℤ)`. -/
theorem map_unimodularIntegralSubgroup_topEquiv {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hsub : Subsingleton (GroupLike ℚ (HopfAlgebra.generalLinearQuotient ℚ n I).obj)) :
    (unimodularIntegralSubgroup I).map (unimodularRealPointsTopEquiv I hsub).toMonoidHom =
      HopfAlgebra.integralSubgroup I := by
  ext g; simp only [Subgroup.mem_map, unimodularIntegralSubgroup, Subgroup.mem_subgroupOf]
  exact ⟨fun ⟨_, hx, hgx⟩ ↦ hgx ▸ hx, fun hg ↦
    ⟨⟨g, integralSubgroup_le_unimodularRealPointsSubgroup I hg⟩, hg, rfl⟩⟩

/-- `unimodularIntegralSubgroup I` carries the discrete subspace topology inside `G(ℝ)^1`. -/
instance discreteTopology_unimodularIntegralSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n)) :
    DiscreteTopology ↥(unimodularIntegralSubgroup I) := by
  let f : ↥(unimodularIntegralSubgroup I) → ↥(HopfAlgebra.integralSubgroup I) :=
    fun x ↦ ⟨x.1.1, x.2⟩
  have hf_cont : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hf_inj : Function.Injective f := fun a b h ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : ↥(HopfAlgebra.integralSubgroup I) ↦ x.1) h))
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hpre : f ⁻¹' {f x} = {x} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact hf_inj.eq_iff
  rw [← hpre]; exact (isOpen_discrete {f x}).preimage hf_cont

/-- Evaluation of a `ℚ`-cocharacter `φ : H →ₐc[ℚ] ℚ[T; T⁻¹]` at real units `ℝˣ →* G(ℝ)`. -/
noncomputable def realPointOfCocharacter {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (φ : (HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐc[ℚ] LaurentPolynomial ℚ) :
    ℝˣ →* ↥(HopfAlgebra.realPointsSubgroup I) where
  toFun u :=
    HopfAlgebra.realPointsMulEquiv I
      (toConv (((TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := ℝ)).symm u).ofConv.comp
        φ.toAlgHom))
  map_one' := by
    rw [map_one]
    have h1 : toConv (((1 : WithConv (LaurentPolynomial ℚ →ₐ[ℚ] ℝ)).ofConv).comp φ.toAlgHom) =
        (1 : WithConv ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐ[ℚ] ℝ)) := by
      apply WithConv.ext; ext x
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.convOne_apply]
      change algebraMap ℚ ℝ (Coalgebra.counit (R := ℚ) (φ x)) = _
      rw [CoalgHomClass.counit_comp_apply]
    rw [h1, map_one]
  map_mul' u v := by
    rw [map_mul, ← map_mul (HopfAlgebra.realPointsMulEquiv I)]
    congr 1
    let F := ((CommHopfAlgCat.ofHom φ).mapPointsFunctor.app (CommAlgCat.of ℚ ℝ)).hom
    have hF : ∀ p, F p = toConv (p.ofConv.comp φ.toAlgHom) := fun p ↦
      WithConv.ext (AlgHom.ext fun x ↦ CommHopfAlgCat.Hom.mapPointsFunctor_app_apply_apply _ _ p x)
    let p₁ := (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := ℝ)).symm u
    let p₂ := (TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := ℝ)).symm v
    exact (hF (p₁ * p₂)).symm.trans ((map_mul F p₁ p₂).trans (congrArg₂ (· * ·) (hF p₁) (hF p₂)))

/-- A trivial `ℚ`-cocharacter (`η ∘ ε`) evaluates to `1 ∈ G(ℝ)` at every `u : ℝˣ`. -/
theorem realPointOfCocharacter_eq_one_of_trivial {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (φ : (HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐc[ℚ] LaurentPolynomial ℚ)
    (hφ : ∀ h, φ h = algebraMap ℚ (LaurentPolynomial ℚ) (Coalgebra.counit (R := ℚ) h))
    (u : ℝˣ) :
    realPointOfCocharacter I φ u = 1 := by
  change HopfAlgebra.realPointsMulEquiv I _ = 1
  rw [← map_one (HopfAlgebra.realPointsMulEquiv I)]
  congr 1
  apply WithConv.ext; ext x
  change ((TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := ℝ)).symm u).ofConv (φ x) =
    algebraMap ℚ ℝ (Coalgebra.counit (R := ℚ) x)
  rw [hφ x, AlgHom.commutes]

/-- The **unimodular cocharacter cone** `A_t(lam) ⊆ G(ℝ)^1` generated by a finite family of
`ℚ`-cocharacters landing in `G(ℝ)^1` on `(0, t]^r`. -/
noncomputable def unimodularCocharCone {n r : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (lam : Fin r → ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐc[ℚ] LaurentPolynomial ℚ))
    (hlam : ∀ i (u : ℝˣ),
      realPointOfCocharacter I (lam i) u ∈ unimodularRealPointsSubgroup I)
    (t : ℝ) : Set ↥(unimodularRealPointsSubgroup I) :=
  (fun u : Fin r → ℝˣ ↦
    (List.ofFn fun i : Fin r ↦
      (⟨realPointOfCocharacter I (lam i) (u i), hlam i (u i)⟩ :
        ↥(unimodularRealPointsSubgroup I))).prod) ''
    { u : Fin r → ℝˣ | ∀ i : Fin r, 0 < (u i : ℝ) ∧ (u i : ℝ) ≤ t }

/-- When `t > 0` and every `ℚ`-cocharacter `lam i` is trivial, `unimodularCocharCone = {1}`. -/
theorem unimodularCocharCone_eq_singleton_one_of_trivial {n r : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (lam : Fin r → ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐc[ℚ] LaurentPolynomial ℚ))
    (hlam : ∀ i (u : ℝˣ),
      realPointOfCocharacter I (lam i) u ∈ unimodularRealPointsSubgroup I)
    {t : ℝ} (ht : 0 < t)
    (htriv : ∀ i h, lam i h = algebraMap ℚ (LaurentPolynomial ℚ) (Coalgebra.counit (R := ℚ) h)) :
    unimodularCocharCone I lam hlam t = {1} := by
  ext x
  simp only [unimodularCocharCone, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, -, rfl⟩
    refine List.prod_eq_one fun y hy ↦ ?_
    rw [List.mem_ofFn] at hy
    obtain ⟨i, rfl⟩ := hy
    exact Subtype.ext (realPointOfCocharacter_eq_one_of_trivial I (lam i) (htriv i) (u i))
  · rintro rfl
    refine ⟨fun _ ↦ Units.mk0 t ht.ne', fun _ ↦ ⟨ht, le_rfl⟩, ?_⟩
    refine List.prod_eq_one fun y hy ↦ ?_
    rw [List.mem_ofFn] at hy
    obtain ⟨i, rfl⟩ := hy
    exact Subtype.ext (realPointOfCocharacter_eq_one_of_trivial I (lam i) (htriv i) _)

/-! ### 2. Unconditional character–cocharacter pairing and necessity criteria -/

private theorem baseChangeHopfIdeal_solvableRadicalDefiningIdeal_of_reductive
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ H) :
    TauCeti.CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure ℚ)
        (TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H) =
      TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal
        (TauCeti.FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure ℚ) H) := by
  let L := AlgebraicClosure ℚ
  let _ : IsGalois ℚ L := inferInstance
  let HL := TauCeti.FiniteTypeCommHopfAlgCat.baseChange (K := L) H
  have hRedL : TauCeti.reductiveCommHopfAlgProperty L HL := hRed.algebraicClosureBaseChange
  let I_geo := TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal HL
  have hI_geo_eq : I_geo = (TauCeti.CommHopfAlgCat.centerDefiningIdeal HL.obj).identityComponent :=
    hRedL.solvableRadicalDefiningIdeal_eq_identityComponent_centerDefiningIdeal
  have hstab : ∀ σ : L ≃ₐ[ℚ] L, ∀ x ∈ I_geo,
      TensorProduct.map σ.toLinearMap LinearMap.id x ∈ I_geo := by
    intro σ x hx
    rw [hI_geo_eq] at hx ⊢
    let C := TauCeti.CommHopfAlgCat.centerDefiningIdeal H.obj
    let CL := TauCeti.CommHopfAlgCat.centerDefiningIdeal HL.obj
    have hCL : CL = TauCeti.CommHopfAlgCat.baseChangeHopfIdeal (K := L) C :=
      (TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_centerDefiningIdeal (K := L) H.obj).symm
    let eHL : HL.obj ≃+* HL.obj :=
      (Algebra.TensorProduct.congr σ (AlgEquiv.refl : H.obj ≃ₐ[ℚ] H.obj)).toRingEquiv
    have heHL_CL : ∀ y ∈ CL, eHL y ∈ CL := fun y hy ↦ by
      rw [hCL] at hy ⊢; exact TauCeti.CommHopfAlgCat.map_mem_baseChangeHopfIdeal C σ.toAlgHom hy
    have heHL_CL_inv : ∀ y ∈ CL, eHL.symm y ∈ CL := fun y hy ↦ by
      rw [hCL] at hy ⊢
      exact TauCeti.CommHopfAlgCat.map_mem_baseChangeHopfIdeal C σ.symm.toAlgHom hy
    have hCL_map : Ideal.map (eHL : HL.obj →+* HL.obj) CL.toIdeal = CL.toIdeal := by
      refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun y hy ↦
        TauCeti.HopfIdeal.mem_toIdeal.mpr (heHL_CL y (TauCeti.HopfIdeal.mem_toIdeal.mp hy))) ?_
      intro y hy
      have hmem := Ideal.mem_map_of_mem (eHL : HL.obj →+* HL.obj)
        (TauCeti.HopfIdeal.mem_toIdeal.mpr (heHL_CL_inv y (TauCeti.HopfIdeal.mem_toIdeal.mp hy)))
      simpa using hmem
    let ZL := TauCeti.FiniteTypeCommHopfAlgCat.quotient HL CL
    let eZL : ZL.obj ≃+* ZL.obj := Ideal.quotientEquiv CL.toIdeal CL.toIdeal eHL hCL_map.symm
    have haug : PrimeSpectrum.comap (eZL : ZL.obj →+* ZL.obj)
        (TauCeti.Bialgebra.augmentationPoint L ZL.obj) =
        TauCeti.Bialgebra.augmentationPoint L ZL.obj := by
      apply PrimeSpectrum.ext
      let p₀ : PrimeSpectrum ZL.obj := TauCeti.Bialgebra.augmentationPoint L ZL.obj
      change (PrimeSpectrum.comap (eZL : ZL.obj →+* ZL.obj) p₀).asIdeal = p₀.asIdeal
      rw [PrimeSpectrum.comap_asIdeal, show p₀.asIdeal =
        RingHom.ker (Bialgebra.counitAlgHom L ZL.obj : ZL.obj →+* L) from
        AlgHom.kernelPoint_asIdeal _]
      ext q
      obtain ⟨y, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective HL.obj CL q
      simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.coe_toRingHom,
        Bialgebra.counitAlgHom_apply, RingEquiv.coe_toRingHom]
      have hcounit (w : HL.obj) :
          Coalgebra.counit (R := L) ((CommHopfAlgCat.mkQuotient HL.obj CL).hom w) =
            Coalgebra.counit (R := L) w := CoalgHomClass.counit_comp_apply _ w
      change Coalgebra.counit (R := L) ((CommHopfAlgCat.mkQuotient HL.obj CL).hom (eHL y)) = 0 ↔ _
      rw [hcounit, hcounit,
        show Coalgebra.counit (R := L) (eHL y) = σ (Coalgebra.counit (R := L) y) from
          LinearMap.counit_rTensor σ.toLinearMap y, map_eq_zero_iff σ σ.injective]
    let _ : IsNoetherianRing ZL.obj := Algebra.FiniteType.isNoetherianRing L ZL.obj
    let _ : LocallyConnectedSpace (PrimeSpectrum ZL.obj) := inferInstance
    rw [TauCeti.HopfIdeal.mem_identityComponent,
      TauCeti.HopfAlgebra.mem_identityComponentHopfIdeal] at hx ⊢
    rw [← PrimeSpectrum.map_connectedComponentIdeal_eq_self eZL
      (TauCeti.Bialgebra.augmentationPoint L ZL.obj) haug]
    exact Ideal.mem_map_of_mem (eZL : ZL.obj →+* ZL.obj) hx
  obtain ⟨I₀, hI₀, -⟩ :=
    (TauCeti.CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff (k := ℚ) (L := L)
      (H := H.obj) I_geo).mpr hstab
  have hcand₀ : TauCeti.HopfIdeal.IsSolvableRadicalCandidate H I₀ :=
    TauCeti.HopfIdeal.IsSolvableRadicalCandidate.of_baseChange (K := L)
      (hI₀.symm ▸
        TauCeti.FiniteTypeCommHopfAlgCat.isSolvableRadicalCandidate_solvableRadicalDefiningIdeal HL)
  refine le_antisymm ?_
    (TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_baseChange_le H)
  change TauCeti.CommHopfAlgCat.baseChangeHopfIdeal (K := L)
    (TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H) ≤ I_geo
  rw [← hI₀]
  exact TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_mono
    (TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal_le H I₀ hcand₀)

private noncomputable def baseChangeGroupLike (L : Type*) [Field L] [Algebra ℚ L]
    (H : CommHopfAlgCat.{0, 0} ℚ) (χ : GroupLike ℚ H) :
    GroupLike L (TauCeti.CommHopfAlgCat.baseChange (K := L) H) :=
  ⟨(1 : L) ⊗ₜ[ℚ] (χ : H),
    { comul_eq_tmul_self := by
        rw [TauCeti.Coalgebra.baseChange_comul_tmul, χ.isGroupLikeElem_val.comul_eq_tmul_self]; simp
      counit_eq_one := by
        simp [TensorProduct.counit_tmul, CommSemiring.counit_apply,
          χ.isGroupLikeElem_val.counit_eq_one] }⟩

private lemma groupLike_map_solvableRadical_ne_one
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ H)
    (χ : GroupLike ℚ H.obj) (hχ : χ ≠ 1) :
    (TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalCoordinateMap H).hom.hom.mapGroupLike χ ≠
      1 := by
  intro h1
  let L := AlgebraicClosure ℚ
  let HL := TauCeti.FiniteTypeCommHopfAlgCat.baseChange (K := L) H
  have hRedL : TauCeti.reductiveCommHopfAlgProperty L HL := hRed.algebraicClosureBaseChange
  let _ : Algebra.Smooth L HL := hRedL.smooth
  let I_rat := TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal H
  let I_geo := TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalDefiningIdeal HL
  have hbase : TauCeti.CommHopfAlgCat.baseChangeHopfIdeal (K := L) I_rat = I_geo :=
    baseChangeHopfIdeal_solvableRadicalDefiningIdeal_of_reductive H hRed
  have hmem_rat : (χ : H.obj) - 1 ∈ I_rat := by
    rw [← CommHopfAlgCat.mkQuotient_eq_zero_iff H.obj I_rat]
    have hval := congrArg GroupLike.val h1
    simp only [GroupLike.val_one, BialgHom.val_mapGroupLike] at hval
    rw [TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalCoordinateMap_def] at hval
    change (CommHopfAlgCat.mkQuotient H.obj I_rat).hom ((χ : H.obj) - 1) = 0
    rw [map_sub, map_one, sub_eq_zero]; exact hval
  let χL : GroupLike L HL.obj := baseChangeGroupLike L H.obj χ
  have hmem_geo : (χL : HL.obj) - 1 ∈ I_geo := by
    rw [← hbase, show (χL : HL.obj) - 1 = (1 : L) ⊗ₜ[ℚ] ((χ : H.obj) - 1) by
      change (1 : L) ⊗ₜ[ℚ] (χ : H.obj) - 1 = _
      rw [TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def]]
    exact TauCeti.CommHopfAlgCat.one_tmul_mem_baseChangeHopfIdeal (K := L) hmem_rat
  have hmk_geo : Ideal.Quotient.mk I_geo.toIdeal (χL : HL.obj) = 1 := by
    have h0 := (CommHopfAlgCat.mkQuotient_eq_zero_iff HL.obj I_geo _).mpr hmem_geo
    rw [map_sub, map_one, sub_eq_zero] at h0; exact h0
  have hcoinv : (χL : HL.obj) ∈ I_geo.coinvariants := by
    rw [TauCeti.HopfIdeal.mem_coinvariants_iff, χL.isGroupLikeElem_val.comul_eq_tmul_self]
    simp [hmk_geo]
  let hN := TauCeti.FiniteTypeCommHopfAlgCat.isNormal_solvableRadicalDefiningIdeal HL
  let _ := hN.isHopfSubalgebra_coinvariants.hopfAlgebra
  let Qobj := TauCeti.CommHopfAlgCat.coinvariants hN
  let QL : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} L :=
    ⟨Qobj, (TauCeti.finiteTypeCommHopfAlgProperty_iff _).mpr hN.finiteType_coinvariants⟩
  have hSS : TauCeti.semisimpleCommHopfAlgProperty L QL :=
    TauCeti.FiniteTypeCommHopfAlgCat.semisimple_coinvariants_solvableRadical HL
      hRedL.geometricallyConnected
  let ι := TauCeti.CommHopfAlgCat.coinvariantsι hN
  have hι_inj : Function.Injective ι.hom :=
    TauCeti.CommHopfAlgCat.hopfSubalgebraι_injective hN.isHopfSubalgebra_coinvariants
  let fι : Qobj →ₗ[L] HL.obj := ι.hom.toLinearMap
  have hmap_inj : Function.Injective (TensorProduct.map fι fι) := by
    have hl : Function.Injective (LinearMap.lTensor HL.obj fι) :=
      Module.Flat.lTensor_preserves_injective_linearMap fι hι_inj
    have hr : Function.Injective (LinearMap.rTensor Qobj fι) :=
      Module.Flat.rTensor_preserves_injective_linearMap fι hι_inj
    have hcomp : ∀ z : Qobj ⊗[L] Qobj,
        TensorProduct.map fι fι z =
          LinearMap.lTensor HL.obj fι (LinearMap.rTensor Qobj fι z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    exact fun a b hab ↦ hr (hl (by rwa [← hcomp, ← hcomp]))
  let χQ : GroupLike L QL.obj :=
    ⟨⟨(χL : HL.obj), hcoinv⟩,
      { comul_eq_tmul_self := by
          apply hmap_inj
          have hcom := CoalgHomClass.map_comp_comul_apply ι.hom ⟨(χL : HL.obj), hcoinv⟩
          change TensorProduct.map fι fι (Coalgebra.comul (R := L) ⟨(χL : HL.obj), hcoinv⟩) =
            TensorProduct.map fι fι (⟨(χL : HL.obj), hcoinv⟩ ⊗ₜ[L] ⟨(χL : HL.obj), hcoinv⟩)
          rw [TensorProduct.map_tmul]
          exact hcom.trans χL.isGroupLikeElem_val.comul_eq_tmul_self
        counit_eq_one :=
          (CoalgHomClass.counit_comp_apply ι.hom ⟨(χL : HL.obj), hcoinv⟩).symm.trans
            χL.isGroupLikeElem_val.counit_eq_one }⟩
  have hχQ_one : χQ = 1 := by
    apply GroupLike.ext
    have hmem := GroupLike.sub_one_mem_derivedDefiningIdeal χQ
    rw [hSS.derivedDefiningIdeal_eq_bot] at hmem
    exact sub_eq_zero.mp (TauCeti.HopfIdeal.mem_bot.mp hmem)
  have hχL_one : (1 : L) ⊗ₜ[ℚ] (χ : H.obj) = (1 : L) ⊗ₜ[ℚ] (1 : H.obj) := by
    have h0 : (χL : HL.obj) = 1 := congrArg (fun z : GroupLike L QL.obj ↦ (z : QL.obj).1) hχQ_one
    change (1 : L) ⊗ₜ[ℚ] (χ : H.obj) = 1 at h0
    rwa [Algebra.TensorProduct.one_def] at h0
  exact hχ (GroupLike.ext (Algebra.TensorProduct.includeRight_injective (R := ℚ) (A := L)
    (B := H.obj) (algebraMap ℚ L).injective hχL_one))

/-- **Reductive Character–Cocharacter Pairing** (standard Lean axioms): every nontrivial
`ℚ`-character `χ` of a smooth, geometrically connected, reductive linear algebraic `ℚ`-group `G`
pairs nontrivially with some `ℚ`-cocharacter `φ : O(G) →ₐc[ℚ] ℚ[T; T⁻¹]`, i.e., `φ(χ) = T^m` for
some nonzero integer `m ≠ 0`. -/
theorem exists_cocharacter_pairing_ne_zero_of_groupLike_ne_one
    (H : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ H)
    (χ : GroupLike ℚ H.obj) (hχ : χ ≠ 1) :
    ∃ (φ : H.obj →ₐc[ℚ] LaurentPolynomial ℚ) (m : ℤ),
      m ≠ 0 ∧ φ (χ : H.obj) = LaurentPolynomial.T m := by
  let R := TauCeti.FiniteTypeCommHopfAlgCat.solvableRadical H
  let q := TauCeti.FiniteTypeCommHopfAlgCat.solvableRadicalCoordinateMap H
  let η : GroupLike ℚ R.obj := q.hom.hom.mapGroupLike χ
  have hη : η ≠ 1 := groupLike_map_solvableRadical_ne_one H hRed χ hχ
  let T : TauCeti.TorusCommHopfAlgCat.{0} ℚ := ⟨R, hRed.torus_solvableRadical⟩
  let M : TauCeti.GaloisLatticeCat.{0} ℚ :=
    (TauCeti.TorusCommHopfAlgCat.characterLatticeFunctor (k := ℚ)).obj T
  let eM : TauCeti.CommHopfAlgCat.geometricCharacterRepresentation R.obj ≅ M.obj :=
    eqToIso (TauCeti.TorusCommHopfAlgCat.characterLatticeFunctor_obj_obj T).symm
  let L := AlgebraicClosure ℚ
  let ηL : TauCeti.CommHopfAlgCat.geometricCharacterGroup R.obj := baseChangeGroupLike L R.obj η
  have hηL_ne : ηL ≠ 1 := by
    intro h1; apply hη; apply GroupLike.ext
    have hinj := Algebra.TensorProduct.includeRight_injective (R := ℚ) (A := L) (B := R.obj)
      (algebraMap ℚ L).injective
    exact hinj (by
      simpa [ηL, baseChangeGroupLike, Algebra.TensorProduct.one_def] using
        congrArg GroupLike.val h1)
  have hηL_fix : ∀ σ : Field.absoluteGaloisGroup ℚ, σ • ηL = ηL := fun σ ↦ by
    apply GroupLike.val_injective; rw [TauCeti.CommHopfAlgCat.val_smul]
    change TensorProduct.map (Field.absoluteGaloisGroup.toAlgEquiv σ).toLinearMap LinearMap.id
      ((1 : L) ⊗ₜ[ℚ] (η : R.obj)) = (1 : L) ⊗ₜ[ℚ] (η : R.obj)
    simp
  let x₀ : M.obj := eM.hom.hom (Additive.ofMul ηL)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; apply hηL_ne
    have h1 : Additive.ofMul ηL = 0 := by
      have := congrArg eM.inv.hom h0
      have hcomp : eM.inv.hom (eM.hom.hom (Additive.ofMul ηL)) = Additive.ofMul ηL :=
        congrArg (fun f ↦ f.hom (Additive.ofMul ηL)) eM.hom_inv_id
      rw [map_zero] at this; exact hcomp.symm.trans this
    exact Additive.ofMul.injective h1
  have hx₀_inv : x₀ ∈ M.obj.ρ.invariants := by
    rw [M.obj.ρ.mem_invariants]; intro σ
    have hinv := Rep.hom_comm_apply eM.hom σ (Additive.ofMul ηL)
    change M.obj.ρ σ x₀ = x₀
    rw [← hinv]; congr 1; exact congrArg Additive.ofMul (hηL_fix σ)
  have hx₀_not_ann : x₀ ∉ (TauCeti.GaloisLatticeCat.dualFixedAnnihilator M).toSubmodule := by
    intro hann
    have hmem : x₀ ∈ M.obj.ρ.invariants ⊓
        (TauCeti.GaloisLatticeCat.dualFixedAnnihilator M).toSubmodule := ⟨hx₀_inv, hann⟩
    rw [TauCeti.GaloisLatticeCat.invariants_inf_dualFixedAnnihilator M] at hmem
    exact hx₀_ne hmem
  rw [Subrepresentation.mem_toSubmodule,
    TauCeti.GaloisLatticeCat.mem_dualFixedAnnihilator_iff] at hx₀_not_ann
  push Not at hx₀_not_ann
  obtain ⟨f_dual, hf_inv, hfx₀⟩ := hx₀_not_ann
  let Gm : TauCeti.FiniteTypeCommHopfAlgCat.{0, 0} ℚ :=
    ⟨CommHopfAlgCat.of ℚ (LaurentPolynomial ℚ),
      (TauCeti.finiteTypeCommHopfAlgProperty_iff _).mpr inferInstance⟩
  let TL : GroupLike L (TauCeti.CommHopfAlgCat.baseChange (K := L) Gm.obj) :=
    baseChangeGroupLike L Gm.obj (TauCeti.MultiplicativeGroup.groupLikeT ℚ)
  have hTL_fix : ∀ σ : Field.absoluteGaloisGroup ℚ, σ • TL = TL := fun σ ↦ by
    apply GroupLike.val_injective; rw [TauCeti.CommHopfAlgCat.val_smul]
    change TensorProduct.map (Field.absoluteGaloisGroup.toAlgEquiv σ).toLinearMap LinearMap.id
      ((1 : L) ⊗ₜ[ℚ] (TauCeti.MultiplicativeGroup.groupLikeT ℚ : LaurentPolynomial ℚ)) = _
    simp [TL, baseChangeGroupLike]
  let φ_add : TauCeti.CommHopfAlgCat.geometricCharacterRepresentation R.obj →ₗ[ℤ] ℤ :=
    f_dual.comp eM.hom.hom.toLinearMap
  let f_char : TauCeti.CommHopfAlgCat.geometricCharacterGroup R.obj →*
      TauCeti.CommHopfAlgCat.geometricCharacterGroup Gm.obj :=
    { toFun := fun g ↦ TL ^ φ_add (Additive.ofMul g)
      map_one' := by change TL ^ φ_add 0 = 1; rw [map_zero, zpow_zero]
      map_mul' := fun g₁ g₂ ↦ by
        let a₁ : TauCeti.CommHopfAlgCat.geometricCharacterRepresentation R.obj := Additive.ofMul g₁
        let a₂ : TauCeti.CommHopfAlgCat.geometricCharacterRepresentation R.obj := Additive.ofMul g₂
        change TL ^ φ_add (a₁ + a₂) = TL ^ φ_add a₁ * TL ^ φ_add a₂
        rw [map_add, _root_.zpow_add] }
  have hf_char_equiv : ∀ (σ : Field.absoluteGaloisGroup ℚ) x, f_char (σ • x) = σ • f_char x := by
    intro σ x
    have hfσ := (M.dual.obj.ρ.mem_invariants f_dual).mp hf_inv σ
    have hval : φ_add (Additive.ofMul (σ • x)) = φ_add (Additive.ofMul x) := by
      have heq_y :
          eM.hom.hom (Additive.ofMul (σ • x)) = M.obj.ρ σ (eM.hom.hom (Additive.ofMul x)) :=
        Rep.hom_comm_apply eM.hom σ (Additive.ofMul x)
      change f_dual (eM.hom.hom (Additive.ofMul (σ • x))) = f_dual (eM.hom.hom (Additive.ofMul x))
      rw [heq_y]
      have heval : (M.dual.obj.ρ σ f_dual) (M.obj.ρ σ (eM.hom.hom (Additive.ofMul x))) =
          f_dual (eM.hom.hom (Additive.ofMul x)) := by
        change f_dual (M.obj.ρ σ⁻¹ (M.obj.ρ σ _)) = _
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      rw [← heval, hfσ]
    change TL ^ φ_add (Additive.ofMul (σ • x)) = σ • (TL ^ φ_add (Additive.ofMul x))
    rw [hval]
    have hpow := map_zpow (MulDistribMulAction.toMonoidHom
      (GroupLike L (TauCeti.CommHopfAlgCat.baseChange (K := L) Gm.obj)) σ) TL
      (φ_add (Additive.ofMul x))
    simp only [MulDistribMulAction.toMonoidHom_apply, hTL_fix σ] at hpow
    exact hpow.symm
  have hGm_mult : TauCeti.multiplicativeTypeCommHopfAlgProperty ℚ Gm := by
    let eZ : ℤ ≃+ (PUnit →₀ ℤ) :=
      { toFun := fun n ↦ Finsupp.single PUnit.unit n
        invFun := fun f ↦ f PUnit.unit
        left_inv := fun _ ↦ Finsupp.single_eq_same
        right_inv := fun f ↦ Finsupp.ext fun ⟨⟩ ↦ Finsupp.single_eq_same
        map_add' := fun a b ↦ Finsupp.single_add PUnit.unit a b }
    let eB : LaurentPolynomial ℚ ≃ₐc[ℚ] MonoidAlgebra ℚ (Multiplicative (PUnit →₀ ℤ)) :=
      (AddMonoidAlgebra.toMultiplicativeBialgEquiv ℚ ℚ ℤ).trans
        (MonoidAlgebra.domCongrBialgEquiv ℚ ℚ eZ.toMultiplicative)
    exact (TauCeti.multiplicativeTypeCommHopfAlgProperty ℚ).prop_of_iso
      (ObjectProperty.isoMk _ (CommHopfAlgCat.isoMk eB.symm))
      ((TauCeti.SplitTorus.splitTorus_coordinateRing ℚ PUnit).torus ℚ _
        |>.multiplicativeType ℚ _)
  obtain ⟨g_torus, hg_torus, -⟩ :=
    HopfAlgebra.existsUnique_geometricCharacterMap_eq_of_multiplicativeType
      (T.property.multiplicativeType ℚ R) hGm_mult f_char hf_char_equiv
  let φ : H.obj →ₐc[ℚ] LaurentPolynomial ℚ := g_torus.hom.comp q.hom.hom
  refine ⟨φ, f_dual x₀, hfx₀, ?_⟩
  have hbase_eq := congrArg GroupLike.val (DFunLike.congr_fun hg_torus ηL)
  rw [TauCeti.CommHopfAlgCat.val_geometricCharacterMap,
    TauCeti.CommHopfAlgCat.hom_baseChangeMap] at hbase_eq
  have hTL_pow : ∀ n : ℤ, ((TL ^ n : GroupLike L _) : L ⊗[ℚ] LaurentPolynomial ℚ) =
      (1 : L) ⊗ₜ[ℚ] LaurentPolynomial.T n := fun n ↦ by
    have h1 : ∀ k : ℕ, ((TL ^ k : GroupLike L _) : L ⊗[ℚ] LaurentPolynomial ℚ) =
        (1 : L) ⊗ₜ[ℚ] LaurentPolynomial.T (k : ℤ) := fun k ↦ by
      induction k with
      | zero => simp [LaurentPolynomial.T_zero, Algebra.TensorProduct.one_def]
      | succ k ih =>
        rw [pow_succ, GroupLike.val_mul, ih]
        change ((1 : L) ⊗ₜ[ℚ] LaurentPolynomial.T (k : ℤ)) *
          ((1 : L) ⊗ₜ[ℚ] (TauCeti.MultiplicativeGroup.groupLikeT ℚ : LaurentPolynomial ℚ)) = _
        rw [TauCeti.MultiplicativeGroup.groupLikeT_val, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, ← LaurentPolynomial.T_add]; push_cast; rfl
    cases n with
    | ofNat k => simpa using h1 k
    | negSucc k =>
      have hns : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl; rw [hns]
      have hmul : ((TL ^ ((k + 1 : ℕ) : ℤ) : GroupLike L _) : L ⊗[ℚ] LaurentPolynomial ℚ) *
          ((1 : L) ⊗ₜ[ℚ] LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ))) = 1 := by
        rw [zpow_natCast, h1 (k + 1), Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
          ← Algebra.TensorProduct.one_def]
      have hcancel : ((TL ^ (-((k + 1 : ℕ) : ℤ)) : GroupLike L _) : L ⊗[ℚ] LaurentPolynomial ℚ) *
          ((TL ^ ((k + 1 : ℕ) : ℤ) : GroupLike L _) : L ⊗[ℚ] LaurentPolynomial ℚ) = 1 := by
        rw [← GroupLike.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, GroupLike.val_one]
      exact left_inv_eq_right_inv hcancel hmul
  have h1 : (1 : L) ⊗ₜ[ℚ] φ (χ : H.obj) = (1 : L) ⊗ₜ[ℚ] LaurentPolynomial.T (f_dual x₀) := by
    have hmap_tmul : Bialgebra.TensorProduct.map (BialgHom.id L L) g_torus.hom (ηL : _) =
        (1 : L) ⊗ₜ[ℚ] φ (χ : H.obj) := by
      change Bialgebra.TensorProduct.map (BialgHom.id L L) g_torus.hom
        ((1 : L) ⊗ₜ[ℚ] (η : R.obj)) = _
      rw [Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply]
      congr 1; exact congrArg g_torus.hom (BialgHom.val_mapGroupLike q.hom.hom χ)
    rw [← hmap_tmul, hbase_eq]; exact hTL_pow (f_dual x₀)
  exact Algebra.TensorProduct.includeRight_injective (R := ℚ) (A := L)
    (B := LaurentPolynomial ℚ) (algebraMap ℚ L).injective h1

private lemma exists_zpow_Ico {c y : ℝ} (hc1 : 1 < c) (hy : 0 < y) :
    ∃ k : ℤ, c ^ k ≤ y ∧ y < c ^ (k + 1) := by
  classical
  have hc0 : 0 < c := zero_lt_one.trans hc1
  have hstep : ∀ z : ℝ, 1 ≤ z → ∃ n : ℕ, c ^ n ≤ z ∧ z < c ^ (n + 1) := fun z hz ↦ by
    have hex : ∃ n : ℕ, z < c ^ n := by
      obtain ⟨n, hn⟩ := exists_nat_gt ((z - 1) / (c - 1))
      have hbern : 1 + (n : ℝ) * (c - 1) ≤ c ^ n := by
        simpa using one_add_mul_le_pow (show (-2 : ℝ) ≤ c - 1 by linarith) n
      exact ⟨n, by have := (div_lt_iff₀ (sub_pos.mpr hc1)).mp hn; linarith⟩
    let n := Nat.find hex
    have hn_lt : z < c ^ n := Nat.find_spec hex
    have hn_pos : 0 < n := by
      by_contra h0; rw [show n = 0 by omega, pow_zero] at hn_lt; linarith
    refine ⟨n - 1, not_lt.mp (Nat.find_min hex (Nat.sub_lt hn_pos zero_lt_one)), ?_⟩
    rwa [show n - 1 + 1 = n by omega]
  by_cases hy1 : 1 ≤ y
  · obtain ⟨n, h1, h2⟩ := hstep y hy1
    exact ⟨(n : ℤ), by simpa using h1, by
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]; exact h2⟩
  · obtain ⟨n, h1, h2⟩ := hstep y⁻¹ ((one_lt_inv₀ hy).mpr (not_le.mp hy1)).le
    have hle : y ≤ (c ^ n)⁻¹ := by
      simpa [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hy) (pow_pos hc0 n)).mpr h1
    by_cases heq : y = (c ^ n)⁻¹
    · exact ⟨-(n : ℤ), by rw [_root_.zpow_neg, zpow_natCast, heq], by
        rw [heq, ← zpow_natCast, ← _root_.zpow_neg]; exact zpow_lt_zpow_right₀ hc1 (by omega)⟩
    · refine ⟨-((n + 1 : ℕ) : ℤ), ?_, ?_⟩
      · rw [_root_.zpow_neg, zpow_natCast]
        have hinv := (inv_lt_inv₀ (pow_pos hc0 (n + 1)) (inv_pos.mpr hy)).mpr h2
        rw [inv_inv] at hinv; exact hinv.le
      · rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega, _root_.zpow_neg, zpow_natCast]
        exact lt_of_le_of_ne hle heq

/-- **Necessity of Character Triviality for Finite Haar Covolume** (standard Lean axioms):
if an arithmetic subgroup `Γ` of a connected reductive linear algebraic `ℚ`-group `G` is a Haar
lattice in `G(ℝ)`, then `G` admits no nontrivial `ℚ`-rational character. -/
theorem subsingleton_groupLike_of_isLattice {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ (HopfAlgebra.generalLinearQuotient ℚ n I))
    {Γ : Subgroup ↥(HopfAlgebra.realPointsSubgroup I)}
    (hΓ : HopfAlgebra.IsArithmeticSubgroupOf I Γ)
    (μ : Measure ↥(HopfAlgebra.realPointsSubgroup I)) [μ.IsHaarMeasure]
    (hLat : Γ.IsLattice μ) :
    Subsingleton (GroupLike ℚ (HopfAlgebra.generalLinearQuotient ℚ n I).obj) := by
  refine Subsingleton.intro fun x y ↦ ?_
  suffices h1 : ∀ χ : GroupLike ℚ (HopfAlgebra.generalLinearQuotient ℚ n I).obj, χ = 1 from
    (h1 x).trans (h1 y).symm
  intro χ; by_contra hχ
  let G := ↥(HopfAlgebra.realPointsSubgroup I)
  let f : G →* ℝ :=
    { toFun := fun g ↦ |((HopfAlgebra.realPointsMulEquiv I).symm g).ofConv (χ : _)|
      map_one' := by rw [eval_groupLike_one, abs_one]
      map_mul' := fun a b ↦ by rw [eval_groupLike_mul, abs_mul] }
  have hf_cont : Continuous f := by
    have hcont : Continuous (fun g : G ↦
        |((HopfAlgebra.realPointsContinuousMulEquiv I).symm g).ofConv
          (χ : (HopfAlgebra.generalLinearQuotient ℚ n I).obj)|) :=
      ((TauCeti.PointTopology.continuous_eval_ofConv (k := ℚ) (R := ℝ)
          (χ : (HopfAlgebra.generalLinearQuotient ℚ n I).obj)).comp
        (HopfAlgebra.realPointsContinuousMulEquiv I).symm.continuous).abs
    exact hcont.congr fun g ↦ by
      have hsymm : (HopfAlgebra.realPointsContinuousMulEquiv I).symm g =
          (HopfAlgebra.realPointsMulEquiv I).symm g :=
        congrArg (fun e : _ ≃* _ ↦ e.symm g) (HopfAlgebra.coe_realPointsContinuousMulEquiv I)
      change |((HopfAlgebra.realPointsContinuousMulEquiv I).symm g).ofConv (χ : _)| = f g
      rw [hsymm]; rfl
  have hf_pos : ∀ g : G, 0 < f g := fun g ↦ abs_pos.mpr (eval_groupLike_ne_zero I χ g)
  have hf_int : ∀ γ ∈ HopfAlgebra.integralSubgroup I, f γ = 1 :=
    fun γ hγ ↦ integralSubgroup_le_unimodularRealPointsSubgroup I hγ χ
  have hf_Γ : ∀ γ ∈ Γ, f γ = 1 := by
    intro γ hγ
    have hcomm := (HopfAlgebra.isArithmeticSubgroupOf_iff).mp hΓ
    have hrel : (Γ ⊓ HopfAlgebra.integralSubgroup I).IsFiniteRelIndex Γ :=
      ⟨Subgroup.inf_relIndex_left Γ (HopfAlgebra.integralSubgroup I) ▸ hcomm.2.relIndex_ne_zero⟩
    have hfi : ((Γ ⊓ HopfAlgebra.integralSubgroup I).subgroupOf Γ).FiniteIndex :=
      Subgroup.IsFiniteRelIndex.to_finiteIndex_subgroupOf
    have hfin_q : Finite (Γ ⧸ (Γ ⊓ HopfAlgebra.integralSubgroup I).subgroupOf Γ) :=
      Subgroup.finite_quotient_of_finiteIndex
    let g_bar : Γ := ⟨γ, hγ⟩
    have hpow : ∃ k : ℕ, 0 < k ∧ γ ^ k ∈ HopfAlgebra.integralSubgroup I := by
      have hnotinj : ¬ Function.Injective
          (fun m : ℕ ↦ (QuotientGroup.mk (g_bar ^ m) :
            Γ ⧸ (Γ ⊓ HopfAlgebra.integralSubgroup I).subgroupOf Γ)) :=
        fun hinj ↦ not_finite_iff_infinite.mpr inferInstance (Finite.of_injective _ hinj)
      rw [Function.Injective] at hnotinj; push Not at hnotinj
      obtain ⟨a, b, hab, hne⟩ := hnotinj
      wlog hlt : a < b generalizing a b
      · exact this b a hab.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
      refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
      rw [QuotientGroup.eq] at hab
      have hmem : (g_bar ^ a)⁻¹ * g_bar ^ b ∈ (Γ ⊓ HopfAlgebra.integralSubgroup I).subgroupOf Γ :=
        hab
      have hpow_eq : (g_bar ^ a)⁻¹ * g_bar ^ b = g_bar ^ (b - a) := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← _root_.zpow_add, ← zpow_natCast]
        congr 1; omega
      rw [hpow_eq] at hmem; exact hmem.2
    obtain ⟨k, hkpos, hγk⟩ := hpow
    have hfk : (f γ) ^ k = (1 : ℝ) ^ k := by rw [← map_pow, hf_int (γ ^ k) hγk, one_pow]
    exact (pow_left_inj₀ (hf_pos γ).le zero_le_one hkpos.ne').mp hfk
  obtain ⟨φ, m, hm, hφχ⟩ :=
    exists_cocharacter_pairing_ne_zero_of_groupLike_ne_one
      (HopfAlgebra.generalLinearQuotient ℚ n I) hRed χ hχ
  let g₂ : G := realPointOfCocharacter I φ (Units.mk0 (2 : ℝ) (by norm_num))
  have hfg₂ : f g₂ = (2 : ℝ) ^ m := by
    have hev : ((HopfAlgebra.realPointsMulEquiv I).symm g₂).ofConv (χ : _) = (2 : ℝ) ^ m := by
      have hsym : (HopfAlgebra.realPointsMulEquiv I).symm g₂ =
          toConv (((TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := ℝ)).symm
            (Units.mk0 (2 : ℝ) (by norm_num))).ofConv.comp φ.toAlgHom) :=
        MulEquiv.symm_apply_apply (HopfAlgebra.realPointsMulEquiv I) _
      rw [hsym]
      change ((TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := ℝ)).symm
        (Units.mk0 (2 : ℝ) (by norm_num))).ofConv (φ (χ : _)) = (2 : ℝ) ^ m
      rw [hφχ, TauCeti.MultiplicativeGroup.pointsMulEquiv_symm_apply, WithConv.ofConv_toConv,
        TauCeti.laurentEval_T]
      simp
    change |((HopfAlgebra.realPointsMulEquiv I).symm g₂).ofConv (χ : _)| = (2 : ℝ) ^ m
    rw [hev, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) m)]
  have hfg₂_ne : f g₂ ≠ 1 := by
    rw [hfg₂]; intro heq
    have h1 : (2 : ℝ) ^ m = (2 : ℝ) ^ (0 : ℤ) := by simpa using heq
    exact hm (zpow_right_injective₀ (by norm_num) (by norm_num) h1)
  obtain ⟨g₀, hfg₀⟩ : ∃ g₀ : G, 1 < f g₀ := by
    rcases lt_or_gt_of_ne hfg₂_ne with hlt | hgt
    · exact ⟨g₂⁻¹, by rw [map_inv]; exact (one_lt_inv₀ (hf_pos g₂)).mpr hlt⟩
    · exact ⟨g₂, hgt⟩
  let c : ℝ := f g₀
  have hc1 : 1 < c := hfg₀
  have hc0 : 0 < c := zero_lt_one.trans hc1
  let _ : DiscreteTopology Γ := hLat.discreteTopology
  let _ : Countable Γ := Γ.countable_of_discreteTopology
  let _ : μ.IsMulRightInvariant := hLat.isMulRightInvariant
  obtain ⟨F, hF⟩ := hLat.hasFundamentalDomain.ExistsIsFundamentalDomain
  have hμF_pos : 0 < μ F := by
    rw [← hF.covolume_eq_volume μ]; exact Subgroup.IsLattice.covolume_pos Γ μ (NeZero.ne μ)
  have hμF_lt : μ F < ⊤ := by rw [← hF.covolume_eq_volume μ]; exact hLat.covolume_lt_top
  let S : ℤ → Set G := fun k ↦ f ⁻¹' Set.Ico (c ^ k) (c ^ (k + 1))
  have hS_meas : ∀ k : ℤ, MeasurableSet (S k) :=
    fun _ ↦ measurableSet_Ico.preimage hf_cont.measurable
  have hS_inv : ∀ k : ℤ, ∀ γ : Γ, (fun x : G ↦ γ • x) ⁻¹' S k = S k := fun k γ ↦ by
    ext x; simp only [Set.mem_preimage, S]; change f ((γ : G) * x) ∈ _ ↔ f x ∈ _
    rw [map_mul, hf_Γ γ.1 γ.2, one_mul]
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ by
      simp only [S, Set.mem_preimage, Set.mem_Ico] at hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := zpow_le_zpow_right₀ hc1.le (show i + 1 ≤ j by omega); linarith
      · have := zpow_le_zpow_right₀ hc1.le (show j + 1 ≤ i by omega); linarith
  have hS_univ : ⋃ k : ℤ, S k = Set.univ := by
    ext x; simp only [Set.mem_iUnion, S, Set.mem_preimage, Set.mem_Ico, Set.mem_univ, iff_true]
    exact exists_zpow_Ico hc1 (hf_pos x)
  have hEq : ∀ k : ℤ, μ (F ∩ S k) = μ (F ∩ S 0) := fun k ↦ by
    have hmeq : μ (S k ∩ F) = μ (S k ∩ (F * {g₀ ^ k})) :=
      hF.measure_set_eq (hF.mul_singleton_of_regular (g₀ ^ k)) (hS_meas k) (hS_inv k)
    rw [Set.inter_comm F (S k), hmeq, Set.inter_comm (S k)]
    have hck : 0 < c ^ k := zpow_pos hc0 k
    have hfg0k : f (g₀ ^ k) = c ^ k := map_zpow f g₀ k
    have hck1 : c ^ (k + 1) = c * c ^ k := by rw [zpow_add₀ hc0.ne', zpow_one, mul_comm]
    have hset : (F * {g₀ ^ k}) ∩ S k = (fun x : G ↦ x * g₀ ^ k) '' (F ∩ S 0) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_mul, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨x, hxF, _, rfl, rfl⟩, hyS⟩
        refine ⟨x, ⟨hxF, ?_, ?_⟩, rfl⟩
        · have := hyS.1; rw [map_mul, hfg0k] at this
          rw [zpow_zero]; exact (mul_le_mul_iff_left₀ hck).mp (by linarith)
        · have := hyS.2; rw [map_mul, hfg0k, hck1] at this
          rw [zero_add, zpow_one]; exact (mul_lt_mul_iff_left₀ hck).mp this
      · rintro ⟨x, ⟨hxF, hxS⟩, rfl⟩
        have hx1 : 1 ≤ f x := by simpa [S, zpow_zero] using hxS.1
        have hx2 : f x < c := by simpa [S, zero_add, zpow_one] using hxS.2
        refine ⟨⟨x, hxF, g₀ ^ k, rfl, rfl⟩, ?_, ?_⟩
        · change c ^ k ≤ f (x * g₀ ^ k); rw [map_mul, hfg0k]; nlinarith
        · change f (x * g₀ ^ k) < c ^ (k + 1)
          rw [map_mul, hfg0k, hck1]; exact mul_lt_mul_of_pos_right hx2 hck
    rw [hset, ← (measurePreserving_mul_right μ (g₀ ^ k)).measure_preimage_emb
      (measurableEmbedding_mulRight (g₀ ^ k)),
      Set.preimage_image_eq _ (mul_left_injective (g₀ ^ k))]
  have hsum : μ F = ∑' _ : ℤ, μ (F ∩ S 0) := by
    have hF_eq : F = ⋃ k : ℤ, (F ∩ S k) := by rw [← Set.inter_iUnion, hS_univ, Set.inter_univ]
    have hmeas_union : μ (⋃ k : ℤ, (F ∩ S k)) = ∑' k : ℤ, μ (F ∩ S k) :=
      measure_iUnion₀ (fun i j hij ↦
          ((hS_disj hij).mono Set.inter_subset_right Set.inter_subset_right).aedisjoint)
        fun k ↦ hF.nullMeasurableSet.inter (hS_meas k).nullMeasurableSet
    conv_lhs => rw [hF_eq]
    rw [hmeas_union]; exact tsum_congr hEq
  by_cases ha0 : μ (F ∩ S 0) = 0
  · rw [ha0, tsum_zero] at hsum; exact hμF_pos.ne' hsum
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero ha0] at hsum; exact hμF_lt.ne hsum

private lemma laurent_eval_eq_zero_of_forall_real_units {S : Finset ℤ} {c : ℤ → ℝ}
    (h : ∀ u : ℝˣ, ∑ w ∈ S, c w * (u : ℝ) ^ w = 0) :
    ∀ w ∈ S, c w = 0 := by
  classical
  by_cases hS : S.Nonempty
  · let m : ℤ := S.min' hS
    let P : Polynomial ℝ := ∑ w ∈ S, Polynomial.C (c w) * Polynomial.X ^ (w - m).toNat
    have hP_eval : ∀ x : ℝ, x ≠ 0 → P.eval x = 0 := by
      intro x hx
      have h0 : ∑ w ∈ S, c w * x ^ w = 0 := h (Units.mk0 x hx)
      have hsum_eq : P.eval x = x ^ (-m) * ∑ w ∈ S, c w * x ^ w := by
        rw [Finset.mul_sum]
        change Polynomial.evalRingHom x P = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
          Polynomial.eval_X]
        have hwm : 0 ≤ w - m := sub_nonneg.mpr (S.min'_le w hw)
        have hpow : x ^ (w - m).toNat = x ^ (w - m) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hwm]
        rw [hpow, sub_eq_add_neg, zpow_add₀ hx]
        ring
      rw [hsum_eq, h0, mul_zero]
    have hP_zero : P = 0 := by
      by_contra hne
      have hfin : (P.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
      have hinf : ({x : ℝ | x ≠ 0} : Set ℝ).Infinite := by
        have hset : ({x : ℝ | x ≠ 0} : Set ℝ) = Set.univ \ {0} := by ext x; simp
        rw [hset]; exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
      obtain ⟨x, hx0, hxnot⟩ := (hinf.sdiff hfin).nonempty
      exact hxnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hP_eval x hx0)))
    intro w hw
    have hcoeff := congrArg (fun Q : Polynomial ℝ ↦ Polynomial.lcoeff ℝ (w - m).toNat Q) hP_zero
    simp only [P, map_zero, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at hcoeff
    have hsingle : ∀ w' ∈ S, w' ≠ w →
        c w' * (if (w - m).toNat = (w' - m).toNat then (1 : ℝ) else 0) = 0 := by
      intro w' hw' hne
      have hwm : 0 ≤ w - m := sub_nonneg.mpr (S.min'_le w hw)
      have hw'm : 0 ≤ w' - m := sub_nonneg.mpr (S.min'_le w' hw')
      have hneq : (w - m).toNat ≠ (w' - m).toNat := by omega
      simp [hneq]
    rw [Finset.sum_eq_single w hsingle (fun habs ↦ (habs hw).elim)] at hcoeff
    simpa using hcoeff
  · intro w hw; exact (hS ⟨w, hw⟩).elim

/-- **Necessity of `ℚ`-Anisotropy for Uniform Lattices** (standard Lean axioms):
for ANY closed linear algebraic `ℚ`-group `G = Spec(O(GL_{n, ℚ}) / I)` (even without reductivity),
if an arithmetic subgroup `Γ ≤ G(ℝ)` is a uniform lattice, then every `ℚ`-cocharacter
`φ : O(G) →ₐc[ℚ] ℚ[T; T⁻¹]` factors through the counit. -/
theorem trivial_cocharacter_of_isUniformLattice {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    {Γ : Subgroup ↥(HopfAlgebra.realPointsSubgroup I)}
    (hΓ : HopfAlgebra.IsArithmeticSubgroupOf I Γ)
    (hUnif : Γ.IsUniformLattice)
    (φ : (HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐc[ℚ] LaurentPolynomial ℚ) :
    ∀ h, φ h = algebraMap ℚ (LaurentPolynomial ℚ) (Coalgebra.counit (R := ℚ) h) := by
  classical
  by_contra hnot
  let ψ : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n →ₐc[ℚ] LaurentPolynomial ℚ :=
    φ.comp (CommHopfAlgCat.mkQuotient _ I).hom
  let M : Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℚ) :=
    TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := LaurentPolynomial ℚ) n
      (toConv ψ.toAlgHom)
  let E : ℤ → Matrix (Fin n) (Fin n) ℚ := fun w ↦
    Matrix.of fun i j ↦ ((M : Matrix (Fin n) (Fin n) (LaurentPolynomial ℚ)) i j).coeff w
  let S : Finset ℤ := Finset.univ.biUnion fun ij : Fin n × Fin n ↦
    ((M : Matrix (Fin n) (Fin n) (LaurentPolynomial ℚ)) ij.1 ij.2).coeff.support
  have hM_eval : ∀ (u : ℝˣ) (i j : Fin n),
      (((realPointOfCocharacter I φ u : ↥(HopfAlgebra.realPointsSubgroup I)).1 :
        Matrix (Fin n) (Fin n) ℝ) i j) =
        ∑ w ∈ S, ((E w i j : ℚ) : ℝ) * (u : ℝ) ^ w := by
    intro u i j
    let ev_u : LaurentPolynomial ℚ →ₐ[ℚ] ℝ :=
      ((TauCeti.MultiplicativeGroup.pointsMulEquiv (R := ℚ) (A := ℝ)).symm u).ofConv
    have hpt_eq : ((realPointOfCocharacter I φ u).1 : Matrix (Fin n) (Fin n) ℝ) =
        (M : Matrix (Fin n) (Fin n) (LaurentPolynomial ℚ)).map ev_u := by
      have hcoe := HopfAlgebra.coe_realPointsMulEquiv_apply I (toConv (ev_u.comp φ.toAlgHom))
      change ((((HopfAlgebra.realPointsMulEquiv I (toConv (ev_u.comp φ.toAlgHom))) :
        ↥(HopfAlgebra.realPointsSubgroup I)) : Matrix.GeneralLinearGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) = _
      rw [hcoe]
      ext a b
      dsimp only [M]
      rw [Matrix.map_apply, TauCeti.GeneralLinear.pointsMulEquiv_apply,
        TauCeti.GeneralLinear.pointsMulEquiv_apply,
        TauCeti.GeneralLinear.pointToGeneralLinear_apply,
        TauCeti.GeneralLinear.pointToGeneralLinear_apply,
        TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply]
      rfl
    rw [hpt_eq, Matrix.map_apply]
    let p := (M : Matrix (Fin n) (Fin n) (LaurentPolynomial ℚ)) i j
    have hp_eq : p = ∑ w ∈ S, LaurentPolynomial.C (p.coeff w) * LaurentPolynomial.T w := by
      ext k
      simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
      rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
      change p.coeff k = ∑ w ∈ S, Finsupp.single w (p.coeff w) k
      rw [Finset.sum_eq_single k (fun w _ hwk ↦ Finsupp.single_eq_of_ne (Ne.symm hwk))]
      · exact (Finsupp.single_eq_same).symm
      · intro hk; rw [Finsupp.single_eq_same]
        by_contra hnz
        exact hk (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
          Finsupp.mem_support_iff.mpr hnz⟩)
    change ev_u p = _
    rw [hp_eq, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_mul, AlgHom.apply_laurentPolynomial_C]
    simp [ev_u, E, TauCeti.MultiplicativeGroup.pointsMulEquiv_symm_apply, TauCeti.laurentEval_T, p]
  have hE_mul : ∀ w₁ ∈ S, ∀ w₂ ∈ S, E w₁ * E w₂ = if w₁ = w₂ then E w₁ else 0 := by
    intro w₁ hw₁ w₂ hw₂
    ext i k; apply Rat.cast_injective (α := ℝ)
    have hstep1 : ∀ v : ℝˣ,
        (∑ w₂' ∈ S, (((E w₁ * E w₂') i k : ℚ) : ℝ) * (v : ℝ) ^ w₂') -
          ((E w₁ i k : ℚ) : ℝ) * (v : ℝ) ^ w₁ = 0 := fun v ↦
      laurent_eval_eq_zero_of_forall_real_units
        (c := fun w₁' ↦ (∑ w₂' ∈ S, (((E w₁' * E w₂') i k : ℚ) : ℝ) * (v : ℝ) ^ w₂') -
          ((E w₁' i k : ℚ) : ℝ) * (v : ℝ) ^ w₁')
        (fun u ↦ by
        have hhom := congrArg (fun g : ↥(HopfAlgebra.realPointsSubgroup I) ↦
          (g.1 : Matrix (Fin n) (Fin n) ℝ) i k) (map_mul (realPointOfCocharacter I φ) u v)
        have hlhs : ((realPointOfCocharacter I φ (u * v)).1 : Matrix (Fin n) (Fin n) ℝ) i k =
            ∑ w ∈ S, ((E w i k : ℚ) : ℝ) * (v : ℝ) ^ w * (u : ℝ) ^ w := by
          rw [hM_eval (u * v) i k]
          exact Finset.sum_congr rfl fun w _ ↦ by rw [Units.val_mul, mul_zpow]; ring
        have hrhs : ((realPointOfCocharacter I φ u * realPointOfCocharacter I φ v).1 :
            Matrix (Fin n) (Fin n) ℝ) i k =
            ∑ w₁' ∈ S, (∑ w₂' ∈ S, (((E w₁' * E w₂') i k : ℚ) : ℝ) * (v : ℝ) ^ w₂') *
              (u : ℝ) ^ w₁' := by
          change ∑ j : Fin n, ((realPointOfCocharacter I φ u).1 : Matrix (Fin n) (Fin n) ℝ) i j *
            ((realPointOfCocharacter I φ v).1 : Matrix (Fin n) (Fin n) ℝ) j k = _
          calc ∑ j : Fin n, ((realPointOfCocharacter I φ u).1 : Matrix (Fin n) (Fin n) ℝ) i j *
                ((realPointOfCocharacter I φ v).1 : Matrix (Fin n) (Fin n) ℝ) j k
              = ∑ j : Fin n, ∑ w₁' ∈ S, ∑ w₂' ∈ S,
                  ((E w₁' i j : ℚ) : ℝ) * (u : ℝ) ^ w₁' *
                    (((E w₂' j k : ℚ) : ℝ) * (v : ℝ) ^ w₂') := Finset.sum_congr rfl fun j _ ↦ by
                rw [hM_eval u i j, hM_eval v j k, Finset.sum_mul]
                exact Finset.sum_congr rfl fun w₁' _ ↦ Finset.mul_sum _ _ _
            _ = ∑ w₁' ∈ S, ∑ w₂' ∈ S, ∑ j : Fin n,
                  ((E w₁' i j : ℚ) : ℝ) * ((E w₂' j k : ℚ) : ℝ) *
                    (v : ℝ) ^ w₂' * (u : ℝ) ^ w₁' := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w₁' _ ↦ ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun w₂' _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            _ = _ := Finset.sum_congr rfl fun w₁' _ ↦ by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun w₂' _ ↦ ?_
                rw [Matrix.mul_apply, Rat.cast_sum, Finset.sum_mul, Finset.sum_mul]
                exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
        rw [hlhs, hrhs] at hhom
        simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]; exact hhom.symm) w₁ hw₁
    have hres := laurent_eval_eq_zero_of_forall_real_units
      (c := fun w₂' ↦ (((E w₁ * E w₂') i k : ℚ) : ℝ) -
        (if w₁ = w₂' then ((E w₁ i k : ℚ) : ℝ) else 0))
      (fun v ↦ by
      simp only [sub_mul, Finset.sum_sub_distrib]
      have hsingle : ∑ w₂' ∈ S, (if w₁ = w₂' then ((E w₁ i k : ℚ) : ℝ) else 0) * (v : ℝ) ^ w₂' =
          ((E w₁ i k : ℚ) : ℝ) * (v : ℝ) ^ w₁ := by
        rw [Finset.sum_eq_single w₁ (fun _ _ hne ↦ by simp [Ne.symm hne])
          (fun h ↦ (h hw₁).elim)]; simp
      rw [hsingle]; exact hstep1 v) w₂ hw₂
    rw [sub_eq_zero] at hres
    by_cases h12 : w₁ = w₂ <;> simpa [h12] using hres
  have hex_nz : ∃ w₀ ∈ S, w₀ ≠ 0 ∧ E w₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hM_const : ∀ i j : Fin n,
        (M : Matrix (Fin n) (Fin n) (LaurentPolynomial ℚ)) i j = LaurentPolynomial.C (E 0 i j) := by
      intro i j; ext w
      by_cases hw0 : w = 0
      · subst hw0; simp [E]
      · rw [LaurentPolynomial.C_apply, ite_eq_right_iff.mpr (fun h ↦ (hw0 h).elim)]
        by_cases hwS : w ∈ S
        · exact congrArg (fun A : Matrix (Fin n) (Fin n) ℚ ↦ A i j) (hall w hwS hw0)
        · by_contra hnz
          exact hwS (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
            Finsupp.mem_support_iff.mpr hnz⟩)
    have hE0_one : E 0 = 1 := by
      ext i j; apply Rat.cast_injective (α := ℝ)
      have h1 := congrArg (fun g : ↥(HopfAlgebra.realPointsSubgroup I) ↦
        (g.1 : Matrix (Fin n) (Fin n) ℝ) i j) (map_one (realPointOfCocharacter I φ))
      rw [hM_eval 1 i j] at h1
      have hsum0 : ∑ w ∈ S, ((E w i j : ℚ) : ℝ) * ((1 : ℝˣ) : ℝ) ^ w = ((E 0 i j : ℚ) : ℝ) := by
        by_cases h0S : (0 : ℤ) ∈ S
        · rw [Finset.sum_eq_single 0 (fun w hw hw0 ↦ by
            simp [congrArg (fun A : Matrix (Fin n) (Fin n) ℚ ↦ A i j) (hall w hw hw0)])
            (fun h ↦ (h h0S).elim)]; simp
        · rw [Finset.sum_eq_zero fun w hw ↦ by
            simp [congrArg (fun A : Matrix (Fin n) (Fin n) ℚ ↦ A i j)
              (hall w hw fun h ↦ h0S (h ▸ hw))]]
          have h0z : E 0 i j = 0 := by
            by_contra hnz
            exact h0S (Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
              Finsupp.mem_support_iff.mpr hnz⟩)
          simp [h0z]
      rw [hsum0] at h1
      by_cases hij : i = j <;> simpa [hij, Matrix.one_apply] using h1
    have hM_one : M = 1 := Units.ext (Matrix.ext fun i j ↦ by
      rw [hM_const i j, hE0_one]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply])
    have hψ_one : toConv ψ.toAlgHom = 1 :=
      (TauCeti.GeneralLinear.pointsMulEquiv (R := ℚ) (A := LaurentPolynomial ℚ) n).injective
        (by simpa [M] using hM_one)
    apply hnot; intro h
    obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective _ I h
    have hx := congrArg (fun p : WithConv (_ →ₐ[ℚ] LaurentPolynomial ℚ) ↦ p.ofConv x) hψ_one
    change ψ x = algebraMap ℚ (LaurentPolynomial ℚ) (Coalgebra.counit (R := ℚ) x) at hx
    simpa [ψ, CoalgHomClass.counit_comp_apply] using hx
  obtain ⟨w₀, hw₀S, hw₀_ne, hEw₀_ne⟩ := hex_nz
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i₀ j₀ : Fin n, E w₀ i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hEw₀_ne (Matrix.ext hall)
  let u_rat : Fin n → ℚ := fun i ↦ E w₀ i j₀
  let D : ℕ := ∏ i : Fin n, (u_rat i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ ↦ (u_rat i).pos
  let v : Fin n → ℤ := fun i ↦ (D / (u_rat i).den : ℕ) * (u_rat i).num
  have hv_cast : ∀ i : Fin n, (v i : ℚ) = (D : ℚ) * u_rat i := fun i ↦ by
    have hdvd : (u_rat i).den ∣ D :=
      Finset.dvd_prod_of_mem (fun k ↦ (u_rat k).den) (Finset.mem_univ i)
    have hden0 : ((u_rat i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u_rat i).pos.ne'
    have hq : (D : ℚ) = ((D / (u_rat i).den : ℕ) : ℚ) * ((u_rat i).den : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdvd).symm
    have hmul : ((u_rat i).den : ℚ) * u_rat i = (u_rat i).num := by
      conv_lhs => rhs; rw [← Rat.num_div_den (u_rat i)]
      exact mul_div_cancel₀ _ hden0
    simp only [v, Int.cast_mul, Int.cast_natCast]; rw [hq, mul_assoc, hmul]
  have hvi₀ : v i₀ ≠ 0 := fun h0 ↦
    hij₀ ((mul_eq_zero.mp (by rw [← hv_cast i₀, h0]; simp)).resolve_left
      (Nat.cast_ne_zero.mpr hDpos.ne'))
  have heig : ∀ (t : ℝˣ) (i : Fin n),
      (((realPointOfCocharacter I φ t).1 : Matrix (Fin n) (Fin n) ℝ).mulVec
        (fun k ↦ (v k : ℝ))) i = (t : ℝ) ^ w₀ * (v i : ℝ) := fun t i ↦ by
    rw [Matrix.mulVec, dotProduct]; simp_rw [hM_eval t, Finset.sum_mul]; rw [Finset.sum_comm]
    have hterm : ∀ w ∈ S, ∑ j : Fin n, ((E w i j : ℚ) : ℝ) * (t : ℝ) ^ w * (v j : ℝ) =
        if w = w₀ then (t : ℝ) ^ w₀ * (v i : ℝ) else 0 := fun w hw ↦ by
      have hmul_v : ∑ j : Fin n, E w i j * (v j : ℚ) = if w = w₀ then (v i : ℚ) else 0 := by
        simp_rw [hv_cast, u_rat]
        have hsum_m : ∑ j : Fin n, E w i j * ((D : ℚ) * E w₀ j j₀) =
            (D : ℚ) * (E w * E w₀) i j₀ := by
          rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_m, hE_mul w hw w₀ hw₀S]; by_cases hww : w = w₀ <;> simp [hww]
      have hcast : ∑ j : Fin n, ((E w i j : ℚ) : ℝ) * (t : ℝ) ^ w * (v j : ℝ) =
          (t : ℝ) ^ w * ((∑ j : Fin n, E w i j * (v j : ℚ) : ℚ) : ℝ) := by
        rw [Rat.cast_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
      rw [hcast, hmul_v]; by_cases hww : w = w₀ <;> simp [hww]
    rw [Finset.sum_eq_single w₀ (fun w hw hne ↦ by simpa [hne] using hterm w hw)
      (fun h ↦ (h hw₀S).elim)]
    simpa using hterm w₀ hw₀S
  have hco : (HopfAlgebra.integralSubgroup I).IsCocompact :=
    ((((HopfAlgebra.isArithmeticSubgroupOf_iff).mp hΓ).isUniformLattice_iff).mp hUnif).toIsCocompact
  obtain ⟨K, hK, hK_univ⟩ :=
    Subgroup.IsCocompact.exists_isCompact_mul_eq_univ (HopfAlgebra.integralSubgroup I)
  let normF : ↥(HopfAlgebra.realPointsSubgroup I) → ℝ := fun c ↦
    ∑ i : Fin n, |(((↑c.1⁻¹ : Matrix (Fin n) (Fin n) ℝ).mulVec (fun j ↦ (v j : ℝ))) i)|
  have hinv_c : Continuous
      (fun c : ↥(HopfAlgebra.realPointsSubgroup I) ↦ (↑c.1⁻¹ : Matrix (Fin n) (Fin n) ℝ)) :=
    Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)
  have hnormF_cont : Continuous normF := by
    have hsum_c : ∀ {α : Type} (s : Finset α)
        (g : α → ↥(HopfAlgebra.realPointsSubgroup I) → ℝ),
        (∀ a ∈ s, Continuous (g a)) → Continuous fun c ↦ ∑ a ∈ s, g a c := fun s g hg ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a t hat ih =>
        exact ((hg a (Finset.mem_cons_self a t)).add
          (ih fun b hb ↦ hg b (Finset.mem_cons_of_mem hb))).congr fun c ↦ by
            change g a c + ∑ b ∈ t, g b c = _
            exact (Finset.sum_cons (f := fun b ↦ g b c) hat).symm
    exact hsum_c Finset.univ _ fun i _ ↦
      (hsum_c Finset.univ _ fun j _ ↦ (hinv_c.matrix_elem i j).mul continuous_const).abs
  obtain ⟨B, hB⟩ := (hK.image hnormF_cont).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt (max B 0 + 1)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by have := le_max_right B 0; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
  let t_m : ℝˣ := if 0 < w₀ then (Units.mk0 (m : ℝ) hm0)⁻¹ else Units.mk0 (m : ℝ) hm0
  have ht_pos : 0 < (t_m : ℝ) ^ w₀ := by
    by_cases hpos : 0 < w₀
    · simp only [t_m, hpos, ↓reduceIte, Units.val_inv_eq_inv_val, Units.val_mk0]
      exact zpow_pos (inv_pos.mpr hm_pos) w₀
    · simp only [t_m, hpos, ↓reduceIte, Units.val_mk0]; exact zpow_pos hm_pos w₀
  have ht_le : (t_m : ℝ) ^ w₀ ≤ (m : ℝ)⁻¹ := by
    have hpow_ge : (m : ℝ) ≤ (m : ℝ) ^ w₀.natAbs := by
      simpa using pow_le_pow_right₀ hm_ge1 (Int.natAbs_pos.mpr hw₀_ne)
    by_cases hpos : 0 < w₀
    · simp only [t_m, hpos, ↓reduceIte, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [show w₀ = (w₀.natAbs : ℤ) from (Int.natAbs_of_nonneg hpos.le).symm,
        zpow_natCast, inv_pow]; exact inv_anti₀ hm_pos hpow_ge
    · simp only [t_m, hpos, ↓reduceIte, Units.val_mk0]
      have hneg : w₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw₀_ne
      rw [show w₀ = -(w₀.natAbs : ℤ) by omega, _root_.zpow_neg, zpow_natCast]
      exact inv_anti₀ hm_pos hpow_ge
  let a_m := realPointOfCocharacter I φ t_m
  obtain ⟨c, hcK, γ, hγ, hca⟩ := Set.mem_mul.mp
    (show a_m ∈ K * (HopfAlgebra.integralSubgroup I : Set ↥(HopfAlgebra.realPointsSubgroup I)) from
      hK_univ.symm ▸ Set.mem_univ a_m)
  obtain ⟨γ₀, hγ₀⟩ := (HopfAlgebra.mem_integralSubgroup_iff).mp hγ
  have hγ_eq : (γ.1 : Matrix (Fin n) (Fin n) ℝ) =
      (↑c.1⁻¹ : Matrix (Fin n) (Fin n) ℝ) * (a_m.1 : Matrix (Fin n) (Fin n) ℝ) :=
    congrArg (fun x : ↥(HopfAlgebra.realPointsSubgroup I) ↦ (x.1 : Matrix (Fin n) (Fin n) ℝ))
      (eq_inv_mul_of_mul_eq hca)
  have hγv_ne : (γ₀ : Matrix (Fin n) (Fin n) ℤ).mulVec v ≠ 0 := fun h0 ↦ by
    have hinv := congrArg ((↑γ₀⁻¹ : Matrix (Fin n) (Fin n) ℤ).mulVec) h0
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact hvi₀ (congrFun hinv i₀)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, ((γ₀ : Matrix (Fin n) (Fin n) ℤ).mulVec v) k₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hγv_ne (funext hall)
  have hone_int : (1 : ℤ) ≤ ∑ i : Fin n, |((γ₀ : Matrix (Fin n) (Fin n) ℤ).mulVec v) i| :=
    (Int.one_le_abs hk₀).trans (Finset.single_le_sum
      (f := fun i : Fin n ↦ |((γ₀ : Matrix (Fin n) (Fin n) ℤ).mulVec v) i|)
      (fun i _ ↦ abs_nonneg _) (Finset.mem_univ k₀))
  have hone_real : (1 : ℝ) ≤
      ∑ i : Fin n, |(((γ.1 : Matrix (Fin n) (Fin n) ℝ).mulVec (fun j ↦ (v j : ℝ))) i)| := by
    have hmat_γ : (γ.1 : Matrix (Fin n) (Fin n) ℝ) =
        (γ₀ : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ) := by rw [← hγ₀]; rfl
    have hcast_vec : ∀ i : Fin n,
        (((γ.1 : Matrix (Fin n) (Fin n) ℝ).mulVec (fun j ↦ (v j : ℝ))) i) =
          ((((γ₀ : Matrix (Fin n) (Fin n) ℤ).mulVec v) i : ℤ) : ℝ) := fun i ↦ by
      rw [hmat_γ, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      simp [Int.cast_sum, Int.cast_mul]
    simp_rw [hcast_vec]; exact_mod_cast hone_int
  have hvec_eq : ∀ i : Fin n,
      (((γ.1 : Matrix (Fin n) (Fin n) ℝ).mulVec (fun j ↦ (v j : ℝ))) i) =
        (t_m : ℝ) ^ w₀ * (((↑c.1⁻¹ : Matrix (Fin n) (Fin n) ℝ).mulVec (fun j ↦ (v j : ℝ))) i) := by
    intro i
    rw [hγ_eq, ← Matrix.mulVec_mulVec,
      show (a_m.1 : Matrix (Fin n) (Fin n) ℝ).mulVec (fun j ↦ (v j : ℝ)) =
        (t_m : ℝ) ^ w₀ • (fun j ↦ (v j : ℝ)) from funext (heig t_m),
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hsum_eq : ∑ i : Fin n, |(((γ.1 : Matrix (Fin n) (Fin n) ℝ).mulVec (fun j ↦ (v j : ℝ))) i)| =
      (t_m : ℝ) ^ w₀ * normF c := by
    simp_rw [hvec_eq, abs_mul, abs_of_pos ht_pos, ← Finset.mul_sum]; rfl
  rw [hsum_eq] at hone_real
  have hbound : (1 : ℝ) ≤ (m : ℝ)⁻¹ * B :=
    hone_real.trans
      ((mul_le_mul_of_nonneg_right ht_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hB ⟨c, hcK, rfl⟩) (inv_nonneg.mpr hm_pos.le)))
  have hmul_le : (m : ℝ) ≤ B := by
    have := mul_le_mul_of_nonneg_left hbound hm_pos.le
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hm0, one_mul] at this
  have := le_max_left B 0; linarith

/-! ### 3. Borel–Harish-Chandra Fundamental Theorem of Reduction Theory (`megatheorem`) -/

/-- **Borel–Harish-Chandra Fundamental Theorem of Reduction Theory (Siegel Fundamental Set on
`G(ℝ)^1`)** (A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*,
Ann. of Math. (2) **75** (1962), 485–535, Theorems 6.5, 7.8, 9.4, and 11.8,
DOI: `10.2307/1970210`; A. Borel, *Introduction aux groupes arithmétiques*, Publications de
l'Institut de Mathématique de l'Université de Strasbourg XV, Hermann, Paris (1969),
Théorème 13.1 and Corollaire 13.2; V. Platonov and A. Rapinchuk, *Algebraic Groups and Number
Theory*, Pure and Applied Mathematics **139**, Academic Press, Boston (1994), Theorem 4.15,
DOI: `10.1016/s0079-8169(08)x6121-5`).

For any smooth, geometrically connected, reductive linear algebraic `ℚ`-group `G = Spec(H)` cut out
in `GL_{n, ℚ}` by `I` and any Haar measure `μ₁` on the unimodular real subgroup `G(ℝ)^1`, there
exist compact subsets `K, ω ⊆ G(ℝ)^1`, a finite family of `ℚ`-cocharacters `lam : Fin r → (H →ₐc[ℚ]
ℚ[T; T⁻¹])` landing in `G(ℝ)^1`, and a threshold `t > 0` such that the Siegel set
`𝔖 = K * unimodularCocharCone I lam hlam t * ω` satisfies `G(ℤ)^1 * 𝔖 = G(ℝ)^1` and `μ₁ 𝔖 < ⊤`. -/
megatheorem borel_harish_chandra_siegel_fundamental_set {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ (HopfAlgebra.generalLinearQuotient ℚ n I))
    (μ₁ : Measure ↥(unimodularRealPointsSubgroup I)) [μ₁.IsHaarMeasure] :
    ∃ (r : ℕ)
      (lam : Fin r → ((HopfAlgebra.generalLinearQuotient ℚ n I).obj →ₐc[ℚ] LaurentPolynomial ℚ))
      (hlam : ∀ i (u : ℝˣ),
        realPointOfCocharacter I (lam i) u ∈ unimodularRealPointsSubgroup I)
      (t : ℝ) (K ω : Set ↥(unimodularRealPointsSubgroup I)),
      0 < t ∧ IsCompact K ∧ IsCompact ω ∧
        (unimodularIntegralSubgroup I : Set ↥(unimodularRealPointsSubgroup I)) *
          (K * unimodularCocharCone I lam hlam t * ω) = Set.univ ∧
        μ₁ (K * unimodularCocharCone I lam hlam t * ω) < ⊤

/-- For every connected reductive linear algebraic `ℚ`-group `G`, the integral subgroup `G(ℤ)^1` is
a Haar lattice in `G(ℝ)^1`. -/
@[megatheorem_corollary]
theorem isLattice_unimodularIntegralSubgroup {n : ℕ}
    (I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ n))
    (hRed : TauCeti.reductiveCommHopfAlgProperty ℚ (HopfAlgebra.generalLinearQuotient ℚ n I))
    (μ₁ : Measure ↥(unimodularRealPointsSubgroup I)) [μ₁.IsHaarMeasure] :
    (unimodularIntegralSubgroup I).IsLattice μ₁ := by
  obtain ⟨r, lam, hlam, t, K, ω, -, -, -, hcov, hμ⟩ :=
    borel_harish_chandra_siegel_fundamental_set I hRed μ₁
  let _ : DiscreteTopology (unimodularIntegralSubgroup I) := inferInstance
  let _ : Countable (unimodularIntegralSubgroup I) :=
    (unimodularIntegralSubgroup I).countable_of_discreteTopology
  exact ⟨inferInstance, inferInstance,
    lt_of_le_of_lt (Subgroup.covolume_le_of_coe_mul_eq_univ _ μ₁ hcov) hμ⟩

/-! ### 4. Unconditional base case and hypothesis-sharpness checks (standard Lean axioms) -/

/-- Unconditional base case (`n = 0`, trivial group `GL₀`): the Siegel fundamental-set conclusion
holds with `r = 0`, `K = ω = {1}` under standard Lean axioms. -/
private example
    (μ₁ : Measure ↥(unimodularRealPointsSubgroup
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 0))))
    [μ₁.IsHaarMeasure] :
    let I0 : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 0) := ⊥
    ∃ (r : ℕ)
      (lam : Fin r → ((HopfAlgebra.generalLinearQuotient ℚ 0 I0).obj →ₐc[ℚ] LaurentPolynomial ℚ))
      (hlam : ∀ i (u : ℝˣ),
        realPointOfCocharacter I0 (lam i) u ∈ unimodularRealPointsSubgroup I0)
      (t : ℝ) (K ω : Set ↥(unimodularRealPointsSubgroup I0)),
      0 < t ∧ IsCompact K ∧ IsCompact ω ∧
        (unimodularIntegralSubgroup I0 : Set ↥(unimodularRealPointsSubgroup I0)) *
          (K * unimodularCocharCone I0 lam hlam t * ω) = Set.univ ∧
        μ₁ (K * unimodularCocharCone I0 lam hlam t * ω) < ⊤ := by
  let I0 : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 0) := ⊥
  refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, 1, {1}, {1}, zero_lt_one, isCompact_singleton,
    isCompact_singleton, ?_, ?_⟩
  · ext x
    have hx1 : x = 1 :=
      Subtype.ext (Subtype.ext (Units.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)))
    subst hx1
    exact ⟨fun _ ↦ trivial, fun _ ↦
      ⟨1, one_mem _, 1, ⟨1, ⟨1, rfl, 1, ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩, by simp⟩,
        1, rfl, by simp⟩, by simp⟩⟩
  · have hsub : ({1} * unimodularCocharCone I0 Fin.elim0 (fun i ↦ Fin.elim0 i) 1 * {1}) = {1} := by
      rw [unimodularCocharCone_eq_singleton_one_of_trivial _ _ _ zero_lt_one (fun i ↦ Fin.elim0 i)]
      simp
    rw [hsub]; exact isCompact_singleton.measure_lt_top

/-- Sharpness of passing to `G(ℝ)^1` (cannot drop `unimodularRealPointsSubgroup` in favor of
`G(ℝ)` on `GL₁`): `GL₁(ℤ)` has infinite covolume in `GL₁(ℝ)`, whereas `GL₁(ℝ)^1` is compact. -/
private example :
    CompactSpace ↥(unimodularRealPointsSubgroup
      (⊥ : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1))) := by
  let I : TauCeti.HopfIdeal ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1) := ⊥
  have hfin : Finite ↥(unimodularRealPointsSubgroup I) := by
    let q := CommHopfAlgCat.mkQuotient (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 1) I
    let d : GroupLike ℚ (HopfAlgebra.generalLinearQuotient ℚ 1 I).obj :=
      q.hom.mapGroupLike (TauCeti.GeneralLinear.determinantGroupLike ℚ 1)
    let toSign : ↥(unimodularRealPointsSubgroup I) → Bool :=
      fun g ↦ decide (0 ≤ (g.1.1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)
    refine Finite.of_injective toSign fun a b hab ↦ ?_
    have hdet : ∀ g : ↥(unimodularRealPointsSubgroup I),
        |(g.1.1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0| = 1 := fun g ↦ by
      have hg := g.2 d
      have hd_ev : ((HopfAlgebra.realPointsMulEquiv I).symm g.1).ofConv (d : _) =
          (g.1.1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
        rw [BialgHom.val_mapGroupLike]
        change ((HopfAlgebra.realPointsMulEquiv I).symm g.1).ofConv
          (Ideal.Quotient.mkₐ ℚ I.toIdeal (TauCeti.GeneralLinear.determinantGroupLike ℚ 1 : _)) = _
        rw [realPointsMulEquiv_symm_mk,
          TauCeti.GeneralLinear.point_apply_determinantGroupLike (R := ℚ) (A := ℝ),
          ← TauCeti.GeneralLinear.pointsMulEquiv_apply, MulEquiv.apply_symm_apply,
          Matrix.det_fin_one]
      rwa [hd_ev] at hg
    have ha := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hdet a)
    have hb := abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (hdet b)
    refine Subtype.ext (Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_)))
    fin_cases i; fin_cases j
    change (a.1.1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (b.1.1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    rcases ha with ha1 | ha1 <;> rcases hb with hb1 | hb1 <;>
      first | (rw [ha1, hb1]; done) | (exfalso; simp [toSign, ha1, hb1] at hab; linarith)
  exact Finite.compactSpace

end PaperLib.ReductiveGroup
