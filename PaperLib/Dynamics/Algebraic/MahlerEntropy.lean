module

public import PaperLib.Dynamics.Algebraic.Expansive
public import PaperLib.Dynamics.Algebraic.LaurentPolynomial
public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.Pi

/-!
# Principal Algebraic Subshifts and Standard Lean axioms Topological Entropy Cases

Principal algebraic $\mathbb{Z}^d$-subshifts $X_f \subset \mathbb{T}^{\mathbb{Z}^d}$ associated to
integer Laurent polynomials $f \in R_d = \mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}]$, topological
group conjugacy $X_{k u^m} \simeq (\mathbb{Z}/|k|\mathbb{Z})^{\mathbb{Z}^d}$ for nonzero monomials,
exact standard Lean axioms Bowen–Dinaburg topological entropy of finite-alphabet
$\mathbb{Z}^d$-shifts and
monomial principal subshifts, dimension $d = 0$ principal subshifts, and the $f = 0$ sharpness
counterexample to the Mahler-measure entropy formula.

## Main declarations

- `Dynamics.principalEval`, `Dynamics.PrincipalSubgroup`, `Dynamics.PrincipalSubshift`:
  principal algebraic $\mathbb{Z}^d$-subshifts $X_f \subset \mathbb{T}^{\mathbb{Z}^d}$ and their
  compact metrizable second-countable Borel topological group structure.
- `Dynamics.TorusTorsionSubgroup`, `Dynamics.principalMonomialContinuousAddEquivZMod`,
  `Dynamics.isEquivariant_principalMonomialContinuousAddEquivZMod`: $\mathbb{Z}^d$-equivariant
  topological group isomorphism $X_{k u^m} \simeq (\mathbb{Z}/|k|\mathbb{Z})^{\mathbb{Z}^d}$ for
  $k \ne 0$.
- `Dynamics.zdTopologicalEntropy_shiftSpace_finite`: exact standard Lean axioms Bowen–Dinaburg
  entropy
  $h_{\mathrm{top}}(S^{\mathbb{Z}^d}, \mathbb{Z}^d) = \log |S|$ for finite discrete uniform $S$.
- `Dynamics.zdTopologicalEntropy_principalSubshift_monomialZ`: verification (under standard Lean
  axioms) of
  $h_{\mathrm{top}}(X_{k u^m}, \mathbb{Z}^d) = \log M(k u^m) = \log |k|$ for $k \ne 0$.
- `Dynamics.zdTopologicalEntropy_principalSubshift_zero_dim`: verification (under standard Lean
  axioms) of
  $h_{\mathrm{top}}(X_f, \mathbb{Z}^0) = \log M(f)$ for nonzero $f \in R_0 \cong \mathbb{Z}$.
- `Dynamics.zdTopologicalEntropy_principalSubshift_zero_poly_ne`: sharpness witness showing
  $h_{\mathrm{top}}(X_0, \mathbb{Z}^d) = \top \ne \log M(0)$ for $1 \le d$.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped BigOperators ENNReal NNReal Uniformity

namespace Dynamics

open LaurentPolynomialZ

section PrincipalSubshiftDef
variable {d : ℕ}

/-- Evaluate $\sum_{m \in \mathbb{Z}^d} f_m x(n + m)$ in `UnitAddCircle` for $f \in R_d$,
$x \in \mathbb{T}^{\mathbb{Z}^d}$, and $n \in \mathbb{Z}^d$. -/
noncomputable def principalEval (f : LaurentPolynomialZ d)
    (x : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) (n : Fin d → ℤ) : UnitAddCircle :=
  f.coeff.sum fun m c ↦ c • x (Multiplicative.ofAdd (n + m))

lemma principalEval_def (f : LaurentPolynomialZ d)
    (x : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) (n : Fin d → ℤ) :
    principalEval f x n = f.coeff.sum fun m c ↦ c • x (Multiplicative.ofAdd (n + m)) := rfl

@[simp] lemma principalEval_zero (f : LaurentPolynomialZ d) (n : Fin d → ℤ) :
    principalEval f 0 n = 0 := by simp [principalEval, Finsupp.sum]

@[simp] lemma principalEval_zero_left
    (x : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) (n : Fin d → ℤ) :
    principalEval 0 x n = 0 := by simp [principalEval]

@[simp] lemma principalEval_add (f : LaurentPolynomialZ d)
    (x y : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) (n : Fin d → ℤ) :
    principalEval f (x + y) n = principalEval f x n + principalEval f y n := by
  simp only [principalEval, Finsupp.sum, ShiftSpace.add_apply, smul_add, Finset.sum_add_distrib]

@[simp] lemma principalEval_neg (f : LaurentPolynomialZ d)
    (x : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) (n : Fin d → ℤ) :
    principalEval f (-x) n = -principalEval f x n := by
  simp only [principalEval, Finsupp.sum, ShiftSpace.neg_apply, smul_neg, Finset.sum_neg_distrib]

@[simp] lemma principalEval_add_left (f g : LaurentPolynomialZ d)
    (x : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) (n : Fin d → ℤ) :
    principalEval (f + g) x n = principalEval f x n + principalEval g x n := by
  simp only [principalEval, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul ℤ _) (fun _ _ _ ↦ add_smul _ _ _)

@[simp] lemma principalEval_monomialZ (m : Fin d → ℤ) (c : ℤ)
    (x : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) (n : Fin d → ℤ) :
    principalEval (monomialZ d m c) x n = c • x (Multiplicative.ofAdd (n + m)) := by
  simp [principalEval, monomialZ_def, Finsupp.sum_single_index]

@[simp] lemma principalEval_smul (f : LaurentPolynomialZ d) (γ : Multiplicative (Fin d → ℤ))
    (x : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) (n : Fin d → ℤ) :
    principalEval f (γ • x) n = principalEval f x (n - Multiplicative.toAdd γ) := by
  simp only [principalEval, Finsupp.sum, ShiftSpace.smul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2; conv_lhs => rw [← ofAdd_toAdd γ, ← ofAdd_neg, ← ofAdd_add]
  congr 1; abel

lemma principalEval_mul_monomialZ (k : Fin d → ℤ) (c : ℤ) (f : LaurentPolynomialZ d)
    (x : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) (n : Fin d → ℤ) :
    principalEval (monomialZ d k c * f) x n = c • principalEval f x (n + k) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ihg ihh =>
    rw [mul_add, principalEval_add_left, principalEval_add_left, smul_add, ihg, ihh]
  | single m a =>
    change principalEval (monomialZ d k c * monomialZ d m a) x n =
      c • principalEval (monomialZ d m a) x (n + k)
    rw [monomialZ_mul, principalEval_monomialZ, principalEval_monomialZ, mul_smul, add_assoc]

lemma continuous_principalEval (f : LaurentPolynomialZ d) (n : Fin d → ℤ) :
    Continuous (fun x : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle ↦
      principalEval f x n) := by
  classical
  change Continuous fun x : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle ↦
    ∑ m ∈ f.coeff.support, f.coeff m • x (Multiplicative.ofAdd (n + m))
  induction f.coeff.support using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a _ ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((continuous_zsmul (f.coeff a)).comp (ShiftSpace.continuous_eval _)).add ih

/-- The principal closed $\mathbb{Z}^d$-invariant additive subgroup
$X_f = \{x \in \mathbb{T}^{\mathbb{Z}^d} : \forall n \in \mathbb{Z}^d, \sum_m f_m x(n + m) = 0\}$
associated to $f \in R_d$. -/
def PrincipalSubgroup (d : ℕ) (f : LaurentPolynomialZ d) :
    AddSubgroup (ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) where
  carrier := {x | ∀ n : Fin d → ℤ, principalEval f x n = 0}
  zero_mem' := principalEval_zero f
  add_mem' hx hy n := by rw [principalEval_add, hx n, hy n, add_zero]
  neg_mem' hx n := by rw [principalEval_neg, hx n, neg_zero]

@[simp] lemma mem_principalSubgroup_iff {f : LaurentPolynomialZ d}
    {x : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle} :
    x ∈ PrincipalSubgroup d f ↔ ∀ n : Fin d → ℤ, principalEval f x n = 0 := Iff.rfl

/-- `PrincipalSubgroup d f` is closed in the product topology on $\mathbb{T}^{\mathbb{Z}^d}$. -/
theorem isClosed_principalSubgroup (d : ℕ) (f : LaurentPolynomialZ d) :
    IsClosed (PrincipalSubgroup d f :
      Set (ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle)) := by
  rw [show (PrincipalSubgroup d f :
      Set (ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle)) =
      ⋂ n : Fin d → ℤ, (fun x ↦ principalEval f x n) ⁻¹' {0} by ext x; simp]
  exact isClosed_iInter fun n ↦ isClosed_singleton.preimage (continuous_principalEval f n)

/-- `PrincipalSubgroup d f` is invariant under the left $\mathbb{Z}^d$-shift action. -/
theorem smul_mem_principalSubgroup (d : ℕ) (f : LaurentPolynomialZ d)
    (γ : Multiplicative (Fin d → ℤ))
    {x : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle}
    (hx : x ∈ PrincipalSubgroup d f) : γ • x ∈ PrincipalSubgroup d f := fun n ↦ by
  rw [principalEval_smul]; exact hx _

/-- The principal algebraic $\mathbb{Z}^d$-subshift $X_f \subset \mathbb{T}^{\mathbb{Z}^d}$
defined by $f \in R_d$. -/
abbrev PrincipalSubshift (d : ℕ) (f : LaurentPolynomialZ d) : Type := ↥(PrincipalSubgroup d f)

/-- Restricted $\mathbb{Z}^d$-shift action on `PrincipalSubshift d f` by additive group
automorphisms. -/
instance instDistribMulActionPrincipalSubshift (d : ℕ) (f : LaurentPolynomialZ d) :
    DistribMulAction (Multiplicative (Fin d → ℤ)) (PrincipalSubshift d f) where
  smul γ x := ⟨γ • x.1, smul_mem_principalSubgroup d f γ x.2⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul γ₁ γ₂ x := Subtype.ext (mul_smul γ₁ γ₂ x.1)
  smul_zero γ := Subtype.ext (smul_zero γ)
  smul_add γ x y := Subtype.ext (smul_add γ x.1 y.1)

@[simp] lemma PrincipalSubshift.coe_smul {f : LaurentPolynomialZ d}
    (γ : Multiplicative (Fin d → ℤ)) (x : PrincipalSubshift d f) :
    ((γ • x : PrincipalSubshift d f) :
      ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle) = γ • x.1 := rfl

/-- Continuity of the $\mathbb{Z}^d$-shift action on `PrincipalSubshift d f`. -/
instance instContinuousConstSMulPrincipalSubshift (d : ℕ) (f : LaurentPolynomialZ d) :
    ContinuousConstSMul (Multiplicative (Fin d → ℤ)) (PrincipalSubshift d f) where
  continuous_const_smul γ :=
    Continuous.subtype_mk ((continuous_const_smul γ).comp continuous_subtype_val) _

private lemma compactSpace_unitAddCircle : CompactSpace UnitAddCircle := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩; exact AddCircle.compactSpace 1

private lemma secondCountableTopology_unitAddCircle : SecondCountableTopology UnitAddCircle :=
  (QuotientAddGroup.isOpenQuotientMap_mk
    (N := AddSubgroup.zmultiples (1 : ℝ))).secondCountableTopology

private lemma countable_multiplicative_zd (d : ℕ) : Countable (Multiplicative (Fin d → ℤ)) :=
  (Equiv.countable_iff Multiplicative.toAdd).mpr inferInstance

/-- `PrincipalSubshift d f` is compact as a closed subspace of $\mathbb{T}^{\mathbb{Z}^d}$. -/
instance instCompactSpacePrincipalSubshift (d : ℕ) (f : LaurentPolynomialZ d) :
    CompactSpace (PrincipalSubshift d f) := by
  have : CompactSpace UnitAddCircle := compactSpace_unitAddCircle
  exact isCompact_iff_compactSpace.mp (isClosed_principalSubgroup d f).isCompact

/-- `PrincipalSubshift d f` is Hausdorff. -/
instance instT2SpacePrincipalSubshift (d : ℕ) (f : LaurentPolynomialZ d) :
    T2Space (PrincipalSubshift d f) := inferInstance

/-- `PrincipalSubshift d f` is second-countable. -/
instance instSecondCountableTopologyPrincipalSubshift (d : ℕ) (f : LaurentPolynomialZ d) :
    SecondCountableTopology (PrincipalSubshift d f) := by
  have := countable_multiplicative_zd d; have := secondCountableTopology_unitAddCircle
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- `PrincipalSubshift d f` is metrizable. -/
instance instMetrizableSpacePrincipalSubshift (d : ℕ) (f : LaurentPolynomialZ d) :
    TopologicalSpace.MetrizableSpace (PrincipalSubshift d f) := by
  have := countable_multiplicative_zd d; exact Topology.IsEmbedding.subtypeVal.metrizableSpace

/-- The subspace measurable space on `PrincipalSubshift d f` coincides with its Borel
$\sigma$-algebra. -/
theorem borelSpace_principalSubshift (d : ℕ) (f : LaurentPolynomialZ d) :
    BorelSpace (PrincipalSubshift d f) := by
  have := countable_multiplicative_zd d; have := secondCountableTopology_unitAddCircle
  exact inferInstance
end PrincipalSubshiftDef

section MonomialConjugacyAndStandardLeanAxiomsEntropy
variable {d : ℕ}

/-- The $k$-torsion subgroup $\{t \in \mathbb{T} : k \cdot t = 0\}$ of `UnitAddCircle`. -/
def TorusTorsionSubgroup (k : ℤ) : AddSubgroup UnitAddCircle where
  carrier := {t | k • t = 0}
  zero_mem' := smul_zero k
  add_mem' ha hb := by change k • (_ + _) = 0; rw [smul_add, ha, hb, add_zero]
  neg_mem' ha := by change k • (-_) = 0; rw [smul_neg, ha, neg_zero]

@[simp] lemma mem_torusTorsionSubgroup_iff {k : ℤ} {t : UnitAddCircle} :
    t ∈ TorusTorsionSubgroup k ↔ k • t = 0 := Iff.rfl

private lemma zsmul_eq_zero_iff_natAbs_nsmul {k : ℤ} {t : UnitAddCircle} :
    k • t = 0 ↔ k.natAbs • t = 0 := by
  rcases Int.natAbs_eq k with h | h
  · conv_lhs => rw [h]
    rw [natCast_zsmul]
  · conv_lhs => rw [h]
    rw [neg_smul, neg_eq_zero, natCast_zsmul]

/-- For every nonzero integer $k \in \mathbb{Z}$, the $k$-torsion subgroup of `UnitAddCircle` is
isomorphic to $\mathbb{Z}/|k|\mathbb{Z}$. -/
@[no_expose] noncomputable def torusTorsionSubgroupEquivZMod {k : ℤ} (hk : k ≠ 0) :
    TorusTorsionSubgroup k ≃+ ZMod k.natAbs :=
  let _ : NeZero k.natAbs := ⟨Int.natAbs_ne_zero.mpr hk⟩
  let φ : ZMod k.natAbs →+ TorusTorsionSubgroup k :=
    { toFun := fun j ↦ ⟨ZMod.toAddCircle j, by
        rw [mem_torusTorsionSubgroup_iff, zsmul_eq_zero_iff_natAbs_nsmul, ← map_nsmul,
          nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]⟩
      map_zero' := Subtype.ext (map_zero ZMod.toAddCircle)
      map_add' := fun a b ↦ Subtype.ext (map_add ZMod.toAddCircle a b) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun _ _ h ↦ ZMod.toAddCircle_injective k.natAbs (congrArg Subtype.val h), ?_⟩
    rintro ⟨t, ht⟩; rw [mem_torusTorsionSubgroup_iff, zsmul_eq_zero_iff_natAbs_nsmul] at ht
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    change k.natAbs • (r : UnitAddCircle) = 0 at ht
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at ht
    obtain ⟨z, hz⟩ := ht; rw [zsmul_eq_mul, mul_one] at hz
    refine ⟨(z : ZMod k.natAbs), Subtype.ext ?_⟩
    change ZMod.toAddCircle (z : ZMod k.natAbs) = (r : UnitAddCircle)
    rw [ZMod.toAddCircle_intCast, show (z : ℝ) / (k.natAbs : ℝ) = r by
      rw [div_eq_iff (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk)), mul_comm]; exact hz]
  (AddEquiv.ofBijective φ hbij).symm

@[simp] lemma torusTorsionSubgroupEquivZMod_symm_apply {k : ℤ} (hk : k ≠ 0)
    [NeZero k.natAbs] (j : ZMod k.natAbs) :
    ((torusTorsionSubgroupEquivZMod hk).symm j : UnitAddCircle) = ZMod.toAddCircle j := by
  dsimp [torusTorsionSubgroupEquivZMod]; congr 1

/-- For every nonzero $k \in \mathbb{Z}$ and $m \in \mathbb{Z}^d$, the monomial principal subshift
$X_{k u^m}$ is isomorphic as a topological additive group to
$(\mathbb{Z}/|k|\mathbb{Z})^{\mathbb{Z}^d}$. -/
noncomputable def principalMonomialContinuousAddEquivZMod {k : ℤ} (hk : k ≠ 0) (m : Fin d → ℤ) :
    PrincipalSubshift d (monomialZ d m k) ≃ₜ+
      ShiftSpace (Multiplicative (Fin d → ℤ)) (ZMod k.natAbs) :=
  let _ : NeZero k.natAbs := ⟨Int.natAbs_ne_zero.mpr hk⟩
  have : Finite (TorusTorsionSubgroup k) :=
    Finite.of_equiv (ZMod k.natAbs) (torusTorsionSubgroupEquivZMod hk).symm.toEquiv
  have : DiscreteTopology (TorusTorsionSubgroup k) := Finite.instDiscreteTopology
  have hmem : ∀ (x : PrincipalSubshift d (monomialZ d m k)) (γ : Multiplicative (Fin d → ℤ)),
      x.1 γ ∈ TorusTorsionSubgroup k := fun x γ ↦ by
    have h := x.2 (Multiplicative.toAdd γ - m)
    rw [principalEval_monomialZ, sub_add_cancel, ofAdd_toAdd] at h; exact h
  { toFun := fun x ↦ ShiftSpace.ofFun fun γ ↦ torusTorsionSubgroupEquivZMod hk ⟨x.1 γ, hmem x γ⟩
    invFun := fun y ↦ ⟨ShiftSpace.ofFun fun γ ↦
      ((torusTorsionSubgroupEquivZMod hk).symm (y γ) : UnitAddCircle), fun n ↦ by
      rw [principalEval_monomialZ, ShiftSpace.ofFun_apply]
      exact ((torusTorsionSubgroupEquivZMod hk).symm (y (Multiplicative.ofAdd (n + m)))).2⟩
    left_inv := fun x ↦ Subtype.ext <| ShiftSpace.ext fun γ ↦
      congrArg Subtype.val ((torusTorsionSubgroupEquivZMod hk).symm_apply_apply ⟨x.1 γ, hmem x γ⟩)
    right_inv := fun y ↦ ShiftSpace.ext fun γ ↦
      (torusTorsionSubgroupEquivZMod hk).apply_symm_apply (y γ)
    map_add' := fun x y ↦ ShiftSpace.ext fun γ ↦
      map_add (torusTorsionSubgroupEquivZMod hk) ⟨x.1 γ, hmem x γ⟩ ⟨y.1 γ, hmem y γ⟩
    continuous_toFun := continuous_pi fun γ ↦ continuous_of_discreteTopology.comp <|
      Continuous.subtype_mk ((ShiftSpace.continuous_eval γ).comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk (continuous_pi fun γ ↦
      continuous_subtype_val.comp (continuous_of_discreteTopology.comp
        (ShiftSpace.continuous_eval γ))) _ }

/-- The monomial conjugacy `principalMonomialContinuousAddEquivZMod` is $\mathbb{Z}^d$-equivariant.
-/
theorem isEquivariant_principalMonomialContinuousAddEquivZMod {k : ℤ} (hk : k ≠ 0)
    (m : Fin d → ℤ) :
    IsEquivariant (Multiplicative (Fin d → ℤ))
      (principalMonomialContinuousAddEquivZMod (d := d) hk m) := fun _ _ ↦ rfl

private lemma tendsto_add_div_pow_one (R d : ℕ) :
    Tendsto (fun n : ℕ ↦ (((n + R : ℕ) : ℝ) / (n : ℝ)) ^ d) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 + (R : ℝ) * ((n : ℝ)⁻¹)) atTop (𝓝 (1 + (R : ℝ) * 0)) :=
    tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _)
  rw [mul_zero, add_zero] at h1
  have hpow := h1.pow d
  rw [one_pow] at hpow
  refine hpow.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1; push_cast; field_simp [hn0]

/-- **Exact standard Lean axioms Bowen–Dinaburg entropy of finite-alphabet $\mathbb{Z}^d$-shifts**:
  for every
$d \in \mathbb{N}$ and nonempty finite discrete uniform alphabet $S$,
$h_{\mathrm{top}}(S^{\mathbb{Z}^d}, \mathbb{Z}^d) = \log |S|$. -/
theorem zdTopologicalEntropy_shiftSpace_finite (d : ℕ) (S : Type*) [Fintype S] [Nonempty S]
    [u : UniformSpace S] [DiscreteTopology S] :
    zdTopologicalEntropy d (ShiftSpace (Multiplicative (Fin d → ℤ)) S) =
      (Real.log (Fintype.card S : ℝ) : EReal) := by
  classical
  have hu : u = ⊥ :=
    @unique_uniformity_of_compact S u.toTopologicalSpace _ u ⊥ rfl
      (@DiscreteTopology.eq_bot S u.toTopologicalSpace _).symm
  have hu_unif : 𝓤 S = 𝓟 SetRel.id := hu ▸ bot_uniformity
  let q : ℕ := Fintype.card S
  have hq1 : 1 ≤ q := Fintype.card_pos
  let s₀ : S := Classical.arbitrary S
  have hge : (Real.log (q : ℝ) : EReal) ≤
      zdTopologicalEntropy d (ShiftSpace (Multiplicative (Fin d → ℤ)) S) := by
    let U₀ : Set (ShiftSpace (Multiplicative (Fin d → ℤ)) S ×
        ShiftSpace (Multiplicative (Fin d → ℤ)) S) :=
      {p | p.1 1 = p.2 1}
    have hU₀ : U₀ ∈ 𝓤 (ShiftSpace (Multiplicative (Fin d → ℤ)) S) :=
      ShiftSpace.uniformContinuous_eval (1 : Multiplicative (Fin d → ℤ))
        (hu_unif ▸ Filter.mem_principal_self SetRel.id)
    have hcard : ∀ n : ℕ, ((q ^ (n ^ d) : ℕ) : ℕ∞) ≤
        zdCoverMincard d (ShiftSpace (Multiplicative (Fin d → ℤ)) S) U₀ n := fun n ↦
      le_zdCoverMincard fun F hF ↦ by
        let emb : (zdCube d n → S) → ShiftSpace (Multiplicative (Fin d → ℤ)) S :=
          fun φ ↦ ShiftSpace.ofFun fun h ↦
            if hg : (-Multiplicative.toAdd h) ∈ zdCube d n then
              φ ⟨-Multiplicative.toAdd h, hg⟩ else s₀
        let pick : (zdCube d n → S) → F := fun φ ↦
          ⟨(hF (emb φ) trivial).choose, (hF (emb φ) trivial).choose_spec.1⟩
        have hinj : Function.Injective pick := fun φ₁ φ₂ hφ ↦ funext fun ⟨g, hg⟩ ↦ by
          have hy : (pick φ₁).1 = (pick φ₂).1 := congrArg Subtype.val hφ
          have h1 : (Multiplicative.ofAdd g • emb φ₁) 1 =
              (Multiplicative.ofAdd g • (pick φ₁).1) 1 :=
            (hF (emb φ₁) trivial).choose_spec.2 g hg
          have h2 : (Multiplicative.ofAdd g • emb φ₂) 1 =
              (Multiplicative.ofAdd g • (pick φ₂).1) 1 :=
            (hF (emb φ₂) trivial).choose_spec.2 g hg
          have hev : ∀ φ : zdCube d n → S, (Multiplicative.ofAdd g • emb φ) 1 = φ ⟨g, hg⟩ :=
            fun φ ↦ by
              dsimp only [emb]
              rw [ShiftSpace.smul_apply, mul_one, ShiftSpace.ofFun_apply]
              have hneg : -Multiplicative.toAdd (Multiplicative.ofAdd g)⁻¹ = g := by
                change -(-g) = g; exact neg_neg g
              simp only [hneg, hg, ↓reduceDIte]
          rw [hev φ₁] at h1; rw [hev φ₂, ← hy] at h2
          exact h1.trans h2.symm
        simpa [q, Fintype.card_fun, card_zdCube] using
          Nat.cast_le (α := ℕ∞).mpr (Fintype.card_le_of_injective pick hinj)
    refine le_trans ?_
      (le_iSup₂ (f := fun W (_ : W ∈ 𝓤 _) ↦ zdCoverEntropyEntourage d _ W) U₀ hU₀)
    refine Filter.le_limsup_of_le (by isBoundedDefault) fun b hb ↦ ?_
    have hev : ∀ᶠ n : ℕ in Filter.atTop, (Real.log (q : ℝ) : EReal) ≤
        (ENNReal.log (zdCoverMincard d (ShiftSpace (Multiplicative (Fin d → ℤ)) S) U₀ n) : EReal) /
          ((n ^ d : ℕ) : EReal) :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hnd_pos : (0 : ℝ) < (n ^ d : ℕ) := by positivity
        have hpow_le : ((q : ℝ≥0∞) ^ (n ^ d)) ≤
            (zdCoverMincard d (ShiftSpace (Multiplicative (Fin d → ℤ)) S) U₀ n : ℝ≥0∞) :=
          (by norm_cast : ((q : ℝ≥0∞) ^ (n ^ d)) = (((q ^ (n ^ d) : ℕ) : ℕ∞) : ℝ≥0∞)).trans_le
            (ENat.toENNReal_le.mpr (hcard n))
        have hlog : (((n ^ d : ℕ) : EReal) * (Real.log (q : ℝ) : EReal)) ≤
            ENNReal.log (zdCoverMincard d (ShiftSpace (Multiplicative (Fin d → ℤ)) S) U₀ n) :=
          (ENNReal.log_le_log hpow_le).trans_eq' <| by
            rw [ENNReal.log_pow, ENNReal.log_pos_real (by positivity) (ENNReal.natCast_ne_top _),
              ENNReal.toReal_natCast]
        have hnd0 : (0 : EReal) ≤ ((n ^ d : ℕ) : EReal) := by
          rw [← EReal.coe_natCast]; exact EReal.coe_nonneg.mpr (Nat.cast_nonneg _)
        calc (Real.log (q : ℝ) : EReal)
            = ((((n ^ d : ℕ) : ℝ) * Real.log (q : ℝ) / ((n ^ d : ℕ) : ℝ) : ℝ) : EReal) := by
              rw [mul_div_cancel_left₀ _ hnd_pos.ne']
          _ = (((n ^ d : ℕ) : EReal) * (Real.log (q : ℝ) : EReal)) / ((n ^ d : ℕ) : EReal) := by
              rw [EReal.coe_div, EReal.coe_mul, EReal.coe_natCast]
          _ ≤ _ := EReal.div_le_div_right_of_nonneg hnd0 hlog⟩
    obtain ⟨_, h1, h2⟩ := (hev.and hb).exists; exact h1.trans h2
  refine le_antisymm ?_ hge
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine iSup₂_le fun U hU ↦ Filter.limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ ?_)
    let _ : Fintype (ShiftSpace (Multiplicative (Fin 0 → ℤ)) S) :=
      Fintype.ofEquiv (Multiplicative (Fin 0 → ℤ) → S)
        ⟨ShiftSpace.ofFun, ShiftSpace.toFun, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcard_tot : Fintype.card (ShiftSpace (Multiplicative (Fin 0 → ℤ)) S) = q := by
      rw [Fintype.card_congr ⟨ShiftSpace.toFun, ShiftSpace.ofFun, fun _ ↦ rfl, fun _ ↦ rfl⟩]
      simp [q]
    have hcov : zdCoverMincard 0 (ShiftSpace (Multiplicative (Fin 0 → ℤ)) S) U n ≤ (q : ℕ∞) := by
      rw [← hcard_tot]
      simpa only [Finset.card_univ] using zdCoverMincard_le (F := Finset.univ)
        fun x _ ↦ ⟨x, Finset.mem_univ x, fun _ _ ↦ refl_mem_uniformity hU⟩
    have hlog_le : ENNReal.log
        (zdCoverMincard 0 (ShiftSpace (Multiplicative (Fin 0 → ℤ)) S) U n) ≤
        (Real.log (q : ℝ) : EReal) := by
      refine (ENNReal.log_le_log (ENat.toENNReal_le.mpr hcov)).trans_eq ?_
      have hqcast : (((q : ℕ∞) : ℝ≥0∞)) = (q : ℝ≥0∞) := by norm_cast
      rw [hqcast, ENNReal.log_pos_real (by positivity) (ENNReal.natCast_ne_top _),
        ENNReal.toReal_natCast]
    simpa [pow_zero] using hlog_le
  · refine iSup₂_le fun U hU ↦ ?_
    let G := Multiplicative (Fin d → ℤ)
    let U' : Set ((G → S) × (G → S)) :=
      (fun p : (G → S) × (G → S) ↦ (ShiftSpace.ofFun p.1, ShiftSpace.ofFun p.2)) ⁻¹' U
    have hU' : U' ∈ 𝓤 (G → S) := hU
    rw [Pi.uniformity, Filter.mem_iInf] at hU'
    rcases hU' with ⟨I, hIfin, W, hW, hU'eq⟩
    have : Finite I := hIfin.to_subtype
    let FI : Finset I := Set.Finite.toFinset (Set.finite_univ (α := I))
    let R : ℕ := FI.sup fun i ↦ Finset.univ.sup fun j : Fin d ↦ (Multiplicative.toAdd i.1 j).natAbs
    have hW_eq : ∀ (i : I) (p : (G → S) × (G → S)), p.1 i.1 = p.2 i.1 → p ∈ W i :=
      fun i p hp ↦ by
        rcases Filter.mem_comap.mp (hW i) with ⟨T, hT, hTW⟩
        rw [hu_unif, Filter.mem_principal] at hT
        exact hTW (hT hp)
    have hcov_bound : ∀ n : ℕ,
        zdCoverMincard d (ShiftSpace G S) U n ≤ ((q ^ ((n + 2 * R + 1) ^ d) : ℕ) : ℕ∞) := fun n ↦ by
      let box : Finset (Fin d → ℤ) :=
        Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ) - (R : ℤ)) (R : ℤ)
      have hbox_card : box.card = (n + 2 * R + 1) ^ d := by
        simp only [box, Fintype.card_piFinset, Int.card_Icc]
        have hlen : ((R : ℤ) + 1 - (-(n : ℤ) - (R : ℤ))).toNat = n + 2 * R + 1 := by omega
        simp [hlen]
      let extCfg : (box → S) → ShiftSpace G S := fun ψ ↦
        ShiftSpace.ofFun fun h ↦
          if hh : Multiplicative.toAdd h ∈ box then ψ ⟨Multiplicative.toAdd h, hh⟩ else s₀
      let F : Finset (ShiftSpace G S) := Finset.univ.image extCfg
      have hF_cov : IsZdDynCoverOf d U n Set.univ F := fun x _ ↦ by
        let ψ : box → S := fun b ↦ x (Multiplicative.ofAdd b.1)
        refine ⟨extCfg ψ, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun g hg ↦ ?_⟩
        change (ShiftSpace.toFun (Multiplicative.ofAdd g • x),
          ShiftSpace.toFun (Multiplicative.ofAdd g • extCfg ψ)) ∈ U'
        rw [hU'eq]
        refine Set.mem_iInter.mpr fun i ↦ hW_eq i _ ?_
        change (Multiplicative.ofAdd g • x) i.1 = (Multiplicative.ofAdd g • extCfg ψ) i.1
        rw [ShiftSpace.smul_apply, ShiftSpace.smul_apply]
        have hmem_box : Multiplicative.toAdd ((Multiplicative.ofAdd g)⁻¹ * i.1) ∈ box := by
          simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
          intro j
          have hg_j := (mem_zdCube.mp hg) j
          have hi_j : (Multiplicative.toAdd i.1 j).natAbs ≤ R :=
            (Finset.le_sup (f := fun k : Fin d ↦ (Multiplicative.toAdd i.1 k).natAbs)
              (Finset.mem_univ j)).trans <| Finset.le_sup
              (f := fun a : I ↦ Finset.univ.sup fun k : Fin d ↦
                (Multiplicative.toAdd a.1 k).natAbs) (by simp [FI] : i ∈ FI)
          have hval : Multiplicative.toAdd ((Multiplicative.ofAdd g)⁻¹ * i.1) j =
              Multiplicative.toAdd i.1 j - g j := by
            change (-g + Multiplicative.toAdd i.1) j = _
            simp [sub_eq_add_neg, add_comm]
          rw [hval]
          have habs := Int.abs_eq_natAbs (Multiplicative.toAdd i.1 j)
          constructor <;> omega
        dsimp only [extCfg, ψ]
        rw [ShiftSpace.ofFun_apply]
        simp only [hmem_box, ↓reduceDIte, ofAdd_toAdd]
      refine (zdCoverMincard_le hF_cov).trans ?_
      exact Nat.cast_le.mpr (Finset.card_image_le.trans <| by simp [hbox_card, q])
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    rcases eq_top_or_lt_top c with rfl | hctop
    · exact le_top
    lift c to ℝ using ⟨hctop.ne,
      ((EReal.coe_nonneg.mpr (Real.log_nonneg (by exact_mod_cast hq1))).trans_lt hc).ne_bot⟩
    rw [EReal.coe_lt_coe_iff] at hc
    have htend : Tendsto (fun n : ℕ ↦
        (((n + (2 * R + 1) : ℕ) : ℝ) / (n : ℝ)) ^ d * Real.log (q : ℝ))
        atTop (𝓝 (1 * Real.log (q : ℝ))) :=
      (tendsto_add_div_pow_one (2 * R + 1) d).mul tendsto_const_nhds
    rw [one_mul] at htend
    have hev_lt : ∀ᶠ n : ℕ in atTop,
        (((n + (2 * R + 1) : ℕ) : ℝ) / (n : ℝ)) ^ d * Real.log (q : ℝ) < c :=
      htend.eventually (gt_mem_nhds hc)
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev_lt, eventually_ge_atTop 1] with n hn_lt hn1
    have hnd_pos : (0 : ℝ) < (n ^ d : ℕ) := by positivity
    have hlog_le : ENNReal.log (zdCoverMincard d (ShiftSpace G S) U n) ≤
        ((((n + 2 * R + 1) ^ d : ℕ) : ℝ) * Real.log (q : ℝ) : ℝ) := by
      refine (ENNReal.log_le_log (ENat.toENNReal_le.mpr (hcov_bound n))).trans_eq ?_
      have hcast : (((q ^ ((n + 2 * R + 1) ^ d) : ℕ) : ℕ∞) : ℝ≥0∞) =
          (q : ℝ≥0∞) ^ ((n + 2 * R + 1) ^ d) := by norm_cast
      rw [hcast, ENNReal.log_pow, ENNReal.log_pos_real (by positivity) (ENNReal.natCast_ne_top _),
        ENNReal.toReal_natCast, ← EReal.coe_natCast, ← EReal.coe_mul]
    have hnd0 : (0 : EReal) ≤ ((n ^ d : ℕ) : EReal) := by
      rw [← EReal.coe_natCast]; exact EReal.coe_nonneg.mpr (Nat.cast_nonneg _)
    refine (EReal.div_le_div_right_of_nonneg hnd0 hlog_le).trans ?_
    rw [← EReal.coe_natCast, ← EReal.coe_div, EReal.coe_le_coe_iff]
    refine le_trans ?_ hn_lt.le
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (Real.log_nonneg (by exact_mod_cast hq1))
    rw [Nat.cast_pow, Nat.cast_pow, div_pow, show n + 2 * R + 1 = n + (2 * R + 1) by omega]

/-- **Entropy of nonzero monomial principal subshifts (under standard Lean axioms)**: for every $d
  \in \mathbb{N}$,
nonzero $k \in \mathbb{Z}$, and $m \in \mathbb{Z}^d$,
$h_{\mathrm{top}}(X_{k u^m}, \mathbb{Z}^d) = \log M(k u^m) = \log |k|$. -/
theorem zdTopologicalEntropy_principalSubshift_monomialZ (d : ℕ) {k : ℤ} (hk : k ≠ 0)
    (m : Fin d → ℤ) :
    zdTopologicalEntropy d (PrincipalSubshift d (monomialZ d m k)) =
      (Real.log (mahlerMeasure (monomialZ d m k)) : EReal) := by
  let _ : NeZero k.natAbs := ⟨Int.natAbs_ne_zero.mpr hk⟩
  let _ : UniformSpace (ZMod k.natAbs) := ⊥
  have : DiscreteTopology (ZMod k.natAbs) := DiscreteTopology.mk rfl
  let e := principalMonomialContinuousAddEquivZMod (d := d) hk m
  have heq := zdTopologicalEntropy_eq_of_equivariant_homeomorph (d := d) e.toHomeomorph
    (fun _ _ ↦ rfl)
  rw [heq, zdTopologicalEntropy_shiftSpace_finite, ZMod.card, mahlerMeasure_monomialZ hk m,
    ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- **Entropy of dimension $d = 0$ principal subshifts (under standard Lean axioms)**: for every
  nonzero
$f \in R_0 \cong \mathbb{Z}$, $h_{\mathrm{top}}(X_f, \mathbb{Z}^0) = \log M(f)$. -/
theorem zdTopologicalEntropy_principalSubshift_zero_dim {f : LaurentPolynomialZ 0} (hf : f ≠ 0) :
    zdTopologicalEntropy 0 (PrincipalSubshift 0 f) = (Real.log (mahlerMeasure f) : EReal) := by
  have hf_eq : f = monomialZ 0 0 (f.coeff 0) :=
    AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ by
      rw [Subsingleton.elim m 0, monomialZ_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same])
  have hc : f.coeff 0 ≠ 0 := fun h0 ↦ hf (hf_eq.trans <| by rw [h0]; simp [monomialZ_def])
  rw [hf_eq]
  exact zdTopologicalEntropy_principalSubshift_monomialZ 0 hc 0

/-- **Sharpness of the $f \ne 0$ hypothesis in the Mahler-measure entropy formula**: when $f = 0$
and $1 \le d$, $X_0 = \mathbb{T}^{\mathbb{Z}^d}$ has $h_{\mathrm{top}}(X_0, \mathbb{Z}^d) = \top$,
which strictly disagrees with $\log M(0)$. -/
theorem zdTopologicalEntropy_principalSubshift_zero_poly_ne {d : ℕ} (hd : 1 ≤ d) :
    zdTopologicalEntropy d (PrincipalSubshift d 0) ≠
      (Real.log (mahlerMeasure (0 : LaurentPolynomialZ d)) : EReal) := by
  have : Fact (1 ≤ d) := ⟨hd⟩
  have : CompactSpace UnitAddCircle := by
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩; exact AddCircle.compactSpace 1
  let e : PrincipalSubshift d 0 ≃ₜ ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, fun n ↦ principalEval_zero_left x n⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  rw [zdTopologicalEntropy_eq_of_equivariant_homeomorph (d := d) e (fun _ _ ↦ rfl),
    zdTopologicalEntropy_shiftSpace_unitAddCircle d]
  exact EReal.top_ne_coe _

end MonomialConjugacyAndStandardLeanAxiomsEntropy

end Dynamics
