module

public import PaperLib.RepresentationTheory.Unipotent.Basic
public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.NormInvariants

import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.RepresentationTheory.Invariants

/-!
# Norm Splitting of Coinvariants, Multiplicities, and Quadratic Character Twists

For a commutative ring $k$, a group $G$, and a $k$-linear representation $(\rho, V)$, this module
develops the invariant-to-coinvariant comparison map $c_\rho : V^G \to V_G$, the norm descent
$\overline{N}_G : V_G \to V^G$, the natural $k$-linear isomorphism $V^G \xrightarrow{\sim} V_G$
when $\lvert G \rvert \in k^\times$ with its modular sharpness counterexample on
$\mathbb{F}_2[\mathbb{Z}/2\mathbb{Z}]$, intertwining multiplicities across products and split short
exact sequences, and quadratic characters $\chi : G \to R$ with lattice independence and dimension
bounds for twisted invariant subspaces $V^\chi$.

## Main declarations

* `Representation.invariantsToCoinvariants`, `Representation.coinvariantsDescNorm`:
  comparison $c_\rho : V^G \to V_G$ and norm descent $\overline{N}_G : V_G \to V^G$ via
  `Representation.normInvariants`, with naturality and $\lvert G \rvert$-scalar composites.
* `Representation.invariantsEquivCoinvariants`, `Representation.isCompl_invariants_coinvariantsKer`,
  `Representation.ker_averageMap`, `Representation.coinvariantsLeftRegularEquiv`,
  `Representation.invariantsLeftRegularEquiv`,
  `Representation.invariantsToCoinvariants_leftRegular_zmodTwo`:
  isomorphism $V^G \simeq_k V_G$ when $\lvert G \rvert \in k^\times$, splitting
  $V = V^G \oplus K(V)$, regular identifications, and $\mathbb{F}_2[\mathbb{Z}/2\mathbb{Z}]$
  sharpness.
* `Representation.intertwiningMult`, `Representation.IntertwiningMap.congrLinearEquiv`,
  `Representation.IntertwiningMap.prodRightLinearEquiv`,
  `Representation.IntertwiningMap.prodLeftLinearEquiv`, `Representation.splitExactEquivProd`,
  `Representation.intertwiningMult_eq_add_of_splitExact`:
  multiplicity $m_G(\rho, \sigma)$, split exact decomposition $W_1 \times W_2 \simeq_G U$, and
  guarded finite-dimensional additivity.
* `MonoidHom.IsQuadraticCharacter`, `MonoidHom.IsQuadraticCharacter.toUnits`,
  `Representation.quadraticTwistSubspace`,
  `Representation.quadraticTwistSubspace_eq_invariants_charTwist`,
  `Representation.quadraticTwistSubspaceEquivInvariantsTprod`,
  `Representation.iSupIndep_quadraticTwistSubspace`,
  `Representation.sum_finrank_quadraticTwistSubspace_le`:
  quadratic characters, unit lifts $\chi^\times : G \to R^\times$, bridges to `charTwist` and
  $(V \otimes \chi^\times)^G$, lattice independence, dimension bounds, and nontrivial witnesses.
-/

public section

/-! ### Invariant-to-coinvariant comparison and norm descent -/

namespace Representation

section Comparison

variable {k G V W : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Every $G$-intertwining map carries $G$-invariant vectors to $G$-invariant vectors. -/
theorem IntertwiningMap.apply_mem_invariants {ρ : Representation k G V} {σ : Representation k G W}
    (f : IntertwiningMap ρ σ) {v : V} (hv : v ∈ ρ.invariants) : f v ∈ σ.invariants :=
  fun g ↦ (IntertwiningMap.isIntertwining ρ σ f g v).symm.trans (congrArg f (hv g))

/-- The canonical $k$-linear comparison map $c_\rho : V^G \to V_G$ obtained by restricting the
coinvariant quotient projection $V \twoheadrightarrow V_G$ to $V^G$. -/
noncomputable def invariantsToCoinvariants (ρ : Representation k G V) :
    ρ.invariants →ₗ[k] Coinvariants ρ := Coinvariants.mk ρ ∘ₗ ρ.invariants.subtype

/-- Definitional expansion of `Representation.invariantsToCoinvariants`. -/
theorem invariantsToCoinvariants_def (ρ : Representation k G V) :
    ρ.invariantsToCoinvariants = Coinvariants.mk ρ ∘ₗ ρ.invariants.subtype := (rfl)

/-- Pointwise evaluation of `Representation.invariantsToCoinvariants`. -/
@[simp, grind =] theorem invariantsToCoinvariants_apply (ρ : Representation k G V)
    (v : ρ.invariants) : ρ.invariantsToCoinvariants v = Coinvariants.mk ρ v.1 := (rfl)

/-- Naturality of `Representation.invariantsToCoinvariants` under any intertwining map. -/
theorem coinvariantsMap_comp_invariantsToCoinvariants {ρ : Representation k G V}
    {σ : Representation k G W} (f : IntertwiningMap ρ σ) :
    Coinvariants.map ρ σ f ∘ₗ ρ.invariantsToCoinvariants =
      σ.invariantsToCoinvariants ∘ₗ f.toLinearMap.restrict (fun _ hv ↦ f.apply_mem_invariants hv) :=
  LinearMap.ext fun _ ↦ rfl

end Comparison

section NormDescent

variable {k G V W : Type*} [CommRing k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

section SingleRep

variable (ρ : Representation k G V)

/-- For a finite group $G$, the coinvariant kernel $K(V)$ lies in the kernel of $N_G$. -/
theorem coinvariantsKer_le_ker_norm : Coinvariants.ker ρ ≤ LinearMap.ker ρ.norm := by
  refine Submodule.span_le.mpr ?_; rintro _ ⟨⟨g, v⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, ρ.norm_self_apply g v, sub_self]

/-- Right $G$-invariance of `Representation.normInvariants`. -/
@[simp] theorem normInvariants_comp_self (g : G) :
    ρ.normInvariants ∘ₗ ρ g = ρ.normInvariants := by ext v; simp [ρ.norm_self_apply g v]

/-- The descended $k$-linear norm map $\overline{N}_G : V_G \to V^G$ induced on coinvariants by
`Representation.normInvariants`. -/
noncomputable def coinvariantsDescNorm : Coinvariants ρ →ₗ[k] ρ.invariants :=
  Coinvariants.lift ρ ρ.normInvariants ρ.normInvariants_comp_self

/-- Definitional expansion of `Representation.coinvariantsDescNorm`. -/
theorem coinvariantsDescNorm_def :
    ρ.coinvariantsDescNorm = Coinvariants.lift ρ ρ.normInvariants ρ.normInvariants_comp_self :=
  (rfl)

/-- Composition of `Representation.coinvariantsDescNorm` with `Coinvariants.mk` recovers
`Representation.normInvariants`. -/
@[simp] theorem coinvariantsDescNorm_comp_mk :
    ρ.coinvariantsDescNorm ∘ₗ Coinvariants.mk ρ = ρ.normInvariants := (rfl)

/-- Evaluation of `Representation.coinvariantsDescNorm` on a coinvariant class. -/
@[simp, grind =] theorem coinvariantsDescNorm_mk (v : V) :
    ρ.coinvariantsDescNorm (Coinvariants.mk ρ v) = ρ.normInvariants v := (rfl)

/-- Underlying vector of `ρ.coinvariantsDescNorm (Coinvariants.mk ρ v)` is `ρ.norm v`. -/
theorem coe_coinvariantsDescNorm_mk (v : V) :
    (ρ.coinvariantsDescNorm (Coinvariants.mk ρ v) : V) = ρ.norm v := by
  rw [coinvariantsDescNorm_mk, coe_normInvariants_apply]

private theorem norm_apply_of_mem_invariants_fintypeCard {v : V} (hv : v ∈ ρ.invariants) :
    ρ.norm v = (Fintype.card G : k) • v := by
  rw [Representation.norm, LinearMap.sum_apply, Finset.sum_congr rfl fun g _ ↦ hv g,
    Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- Pointwise identity $\overline{N}_G(c_\rho(v)) = \lvert G \rvert v$ on $G$-invariants. -/
@[grind =] theorem coinvariantsDescNorm_invariantsToCoinvariants_apply (v : ρ.invariants) :
    ρ.coinvariantsDescNorm (ρ.invariantsToCoinvariants v) = (Fintype.card G : k) • v := by
  ext; rw [invariantsToCoinvariants_apply, coe_coinvariantsDescNorm_mk, SetLike.val_smul]
  exact norm_apply_of_mem_invariants_fintypeCard ρ v.2

/-- The composite $\overline{N}_G \circ c_\rho$ is scalar multiplication by $\lvert G \rvert$. -/
theorem coinvariantsDescNorm_comp_invariantsToCoinvariants :
    ρ.coinvariantsDescNorm ∘ₗ ρ.invariantsToCoinvariants = (Fintype.card G : k) • LinearMap.id :=
  LinearMap.ext ρ.coinvariantsDescNorm_invariantsToCoinvariants_apply

/-- Pointwise identity $c_\rho(\overline{N}_G(x)) = \lvert G \rvert x$ on $G$-coinvariants. -/
@[grind =] theorem invariantsToCoinvariants_coinvariantsDescNorm_apply (x : Coinvariants ρ) :
    ρ.invariantsToCoinvariants (ρ.coinvariantsDescNorm x) = (Fintype.card G : k) • x := by
  induction x using Coinvariants.induction_on with | h v =>
  rw [invariantsToCoinvariants_apply, coe_coinvariantsDescNorm_mk, Representation.norm,
    LinearMap.sum_apply, map_sum, Finset.sum_congr rfl fun g _ ↦ Coinvariants.mk_self_apply ρ g v,
    Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- The composite $c_\rho \circ \overline{N}_G$ is scalar multiplication by $\lvert G \rvert$. -/
theorem invariantsToCoinvariants_comp_coinvariantsDescNorm :
    ρ.invariantsToCoinvariants ∘ₗ ρ.coinvariantsDescNorm = (Fintype.card G : k) • LinearMap.id :=
  LinearMap.ext ρ.invariantsToCoinvariants_coinvariantsDescNorm_apply

end SingleRep

/-- Naturality of `Representation.coinvariantsDescNorm` under any intertwining map. -/
theorem restrict_comp_coinvariantsDescNorm {ρ : Representation k G V} {σ : Representation k G W}
    (f : IntertwiningMap ρ σ) :
    f.toLinearMap.restrict (fun _ hv ↦ f.apply_mem_invariants hv) ∘ₗ ρ.coinvariantsDescNorm =
      σ.coinvariantsDescNorm ∘ₗ Coinvariants.map ρ σ f := by
  refine Coinvariants.hom_ext ?_; ext v
  simp only [LinearMap.comp_apply, Coinvariants.map_mk, LinearMap.restrict_apply,
    coinvariantsDescNorm_mk, coe_normInvariants_apply, Representation.norm, LinearMap.sum_apply,
    map_sum, IntertwiningMap.toLinearMap_apply, IntertwiningMap.isIntertwining]

end NormDescent

section UnitOrder

variable {k G V W : Type*} [CommRing k] [Group G] [Fintype G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

section SingleRep

variable (ρ : Representation k G V)

private theorem sub_unit_inv_smul_norm_mem_coinvariantsKer
    (hG : IsUnit (Fintype.card G : k)) (v : V) :
    v - (↑hG.unit⁻¹ : k) • ρ.norm v ∈ Coinvariants.ker ρ := by
  have hv : v - (↑hG.unit⁻¹ : k) • ρ.norm v = (↑hG.unit⁻¹ : k) • ∑ g : G, (v - ρ g v) := by
    rw [Finset.smul_sum]; simp only [smul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, hG.mul_val_inv, one_smul, ← Finset.smul_sum, Representation.norm,
      LinearMap.sum_apply]
  rw [hv]; refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ ↦ ?_)
  rw [← neg_sub]; exact Submodule.neg_mem _ (Coinvariants.sub_mem_ker g v)

/-- When $\lvert G \rvert \in k^\times$, $V$ is the internal direct sum of $V^G$ and
`Coinvariants.ker`. -/
theorem isCompl_invariants_coinvariantsKer (hG : IsUnit (Fintype.card G : k)) :
    IsCompl ρ.invariants (Coinvariants.ker ρ) := by
  refine ⟨disjoint_iff_inf_le.mpr fun v ⟨hv1, hv2⟩ ↦ ?_, codisjoint_iff_le_sup.mpr fun v _ ↦ ?_⟩
  · have hn0 : ρ.norm v = 0 := LinearMap.mem_ker.mp (ρ.coinvariantsKer_le_ker_norm hv2)
    have hvn := norm_apply_of_mem_invariants_fintypeCard ρ hv1; rw [hn0] at hvn
    calc
      v = ((↑hG.unit⁻¹ : k) * (Fintype.card G : k)) • v := by rw [hG.val_inv_mul, one_smul]
      _ = (↑hG.unit⁻¹ : k) • ((Fintype.card G : k) • v) := mul_smul _ _ _
      _ = 0 := by rw [← hvn, smul_zero]
  · rw [← add_sub_cancel ((↑hG.unit⁻¹ : k) • ρ.norm v) v]
    exact Submodule.add_mem_sup (ρ.invariants.smul_mem _ fun g ↦ ρ.self_norm_apply g v)
      (sub_unit_inv_smul_norm_mem_coinvariantsKer ρ hG v)

/-- When $\lvert G \rvert$ is invertible in $k$, `ker ρ.averageMap = Coinvariants.ker ρ`. -/
theorem ker_averageMap [Invertible (Fintype.card G : k)] :
    LinearMap.ker ρ.averageMap = Coinvariants.ker ρ := by
  have hG : IsUnit (Fintype.card G : k) := isUnit_of_invertible _
  refine le_antisymm (fun v hv ↦ ?_) (ρ.coinvariantsKer_le_ker_norm.trans fun v hv ↦ ?_)
  · have h := sub_unit_inv_smul_norm_mem_coinvariantsKer ρ hG v
    have hinv : (↑hG.unit⁻¹ : k) = ⅟(Fintype.card G : k) := calc
      (↑hG.unit⁻¹ : k) = ↑hG.unit⁻¹ * ((Fintype.card G : k) * ⅟(Fintype.card G : k)) := by
        rw [mul_invOf_self, mul_one]
      _ = (↑hG.unit⁻¹ * (Fintype.card G : k)) * ⅟(Fintype.card G : k) := (mul_assoc _ _ _).symm
      _ = ⅟(Fintype.card G : k) := by rw [hG.val_inv_mul, one_mul]
    rwa [hinv, ← LinearMap.smul_apply, ← ρ.averageMap_eq_invOf_card_smul_norm,
      LinearMap.mem_ker.mp hv, sub_zero] at h
  · rw [LinearMap.mem_ker, ρ.averageMap_eq_invOf_card_smul_norm, LinearMap.smul_apply,
      LinearMap.mem_ker.mp hv, smul_zero]

/-- When $\lvert G \rvert \cdot 1_k \in k^\times$ is a unit in $k$, the comparison map
$c_\rho : V^G \to V_G$ is a $k$-linear isomorphism with inverse
$\lvert G \rvert^{-1} \overline{N}_G$. -/
noncomputable def invariantsEquivCoinvariants (hG : IsUnit (Fintype.card G : k)) :
    ρ.invariants ≃ₗ[k] Coinvariants ρ :=
  LinearEquiv.ofLinearMap ρ.invariantsToCoinvariants ((↑hG.unit⁻¹ : k) • ρ.coinvariantsDescNorm)
    (by rw [LinearMap.comp_smul, invariantsToCoinvariants_comp_coinvariantsDescNorm, smul_smul,
          hG.val_inv_mul, one_smul])
    (by rw [LinearMap.smul_comp, coinvariantsDescNorm_comp_invariantsToCoinvariants, smul_smul,
          hG.val_inv_mul, one_smul])

/-- Forward and inverse `LinearMap` formulas for `Representation.invariantsEquivCoinvariants`. -/
theorem invariantsEquivCoinvariants_def (hG : IsUnit (Fintype.card G : k)) :
    (ρ.invariantsEquivCoinvariants hG).toLinearMap = ρ.invariantsToCoinvariants ∧
      (ρ.invariantsEquivCoinvariants hG).symm.toLinearMap =
        (↑hG.unit⁻¹ : k) • ρ.coinvariantsDescNorm := ⟨rfl, rfl⟩

/-- Underlying forward `LinearMap` of `Representation.invariantsEquivCoinvariants`. -/
@[simp] theorem toLinearMap_invariantsEquivCoinvariants (hG : IsUnit (Fintype.card G : k)) :
    (ρ.invariantsEquivCoinvariants hG).toLinearMap = ρ.invariantsToCoinvariants := (rfl)

/-- Underlying inverse `LinearMap` of `Representation.invariantsEquivCoinvariants`. -/
@[simp] theorem toLinearMap_invariantsEquivCoinvariants_symm (hG : IsUnit (Fintype.card G : k)) :
    (ρ.invariantsEquivCoinvariants hG).symm.toLinearMap =
      (↑hG.unit⁻¹ : k) • ρ.coinvariantsDescNorm := (rfl)

/-- Pointwise evaluation of `Representation.invariantsEquivCoinvariants`. -/
@[simp, grind =] theorem invariantsEquivCoinvariants_apply (hG : IsUnit (Fintype.card G : k))
    (v : ρ.invariants) : ρ.invariantsEquivCoinvariants hG v = Coinvariants.mk ρ v.1 := (rfl)

/-- Inverse of `Representation.invariantsEquivCoinvariants` evaluated on a coinvariant class. -/
@[simp, grind =] theorem invariantsEquivCoinvariants_symm_mk (hG : IsUnit (Fintype.card G : k))
    (v : V) :
    (ρ.invariantsEquivCoinvariants hG).symm (Coinvariants.mk ρ v) =
      (↑hG.unit⁻¹ : k) • ρ.normInvariants v := (rfl)

end SingleRep

/-- Naturality of `Representation.invariantsEquivCoinvariants` under any intertwining map. -/
theorem coinvariantsMap_comp_invariantsEquivCoinvariants {ρ : Representation k G V}
    {σ : Representation k G W} (hG : IsUnit (Fintype.card G : k)) (f : IntertwiningMap ρ σ) :
    Coinvariants.map ρ σ f ∘ₗ (ρ.invariantsEquivCoinvariants hG).toLinearMap =
      (σ.invariantsEquivCoinvariants hG).toLinearMap ∘ₗ
        f.toLinearMap.restrict (fun _ hv ↦ f.apply_mem_invariants hv) :=
  coinvariantsMap_comp_invariantsToCoinvariants f

/-- Naturality of `(Representation.invariantsEquivCoinvariants hG).symm` under intertwining maps. -/
theorem restrict_comp_invariantsEquivCoinvariants_symm {ρ : Representation k G V}
    {σ : Representation k G W} (hG : IsUnit (Fintype.card G : k)) (f : IntertwiningMap ρ σ) :
    f.toLinearMap.restrict (fun _ hv ↦ f.apply_mem_invariants hv) ∘ₗ
        (ρ.invariantsEquivCoinvariants hG).symm.toLinearMap =
      (σ.invariantsEquivCoinvariants hG).symm.toLinearMap ∘ₗ Coinvariants.map ρ σ f := by
  rw [toLinearMap_invariantsEquivCoinvariants_symm, toLinearMap_invariantsEquivCoinvariants_symm,
    LinearMap.comp_smul, LinearMap.smul_comp, restrict_comp_coinvariantsDescNorm]

end UnitOrder

section ModularSharpness

section RegularEquiv

variable (k G : Type*) [CommRing k]

/-- Augmentation induces a $k$-linear isomorphism $k[G]_G \simeq_k k$ on regular coinvariants. -/
noncomputable def coinvariantsLeftRegularEquiv [Monoid G] :
    Coinvariants (leftRegular k G) ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap
    (Coinvariants.lift (leftRegular k G) (MonoidAlgebra.augmentationLinearMap k G) fun g ↦
      MonoidAlgebra.lhom_ext' fun h ↦ LinearMap.ext fun r ↦ by simp)
    (Coinvariants.mk (leftRegular k G) ∘ₗ MonoidAlgebra.lsingle 1)
    (LinearMap.ext fun c ↦ by simp)
    (Coinvariants.hom_ext <| MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext fun r ↦ by
      have hs : MonoidAlgebra.single g r = leftRegular k G g (MonoidAlgebra.single 1 r) := by simp
      simp only [LinearMap.comp_apply, Coinvariants.lift_mk,
        MonoidAlgebra.augmentationLinearMap_apply, MonoidAlgebra.augmentation_single,
        MonoidAlgebra.lsingle_apply, LinearMap.id_apply]
      rw [hs, Coinvariants.mk_self_apply])

/-- Evaluation of `Representation.coinvariantsLeftRegularEquiv` on a coinvariant class. -/
@[simp, grind =] theorem coinvariantsLeftRegularEquiv_mk [Monoid G] (x : MonoidAlgebra k G) :
    coinvariantsLeftRegularEquiv k G (Coinvariants.mk (leftRegular k G) x) =
      MonoidAlgebra.augmentation k G x := by
  change MonoidAlgebra.augmentationLinearMap k G x = _
  rw [MonoidAlgebra.augmentationLinearMap_apply]

/-- Evaluation of the inverse of `Representation.coinvariantsLeftRegularEquiv`. -/
@[simp, grind =] theorem coinvariantsLeftRegularEquiv_symm_apply [Monoid G] (c : k) :
    (coinvariantsLeftRegularEquiv k G).symm c =
      Coinvariants.mk (leftRegular k G) (MonoidAlgebra.single 1 c) := (rfl)

/-- Extracting the identity coefficient gives $k[G]^G \simeq_k k$ for any finite group $G$. -/
noncomputable def invariantsLeftRegularEquiv [Group G] [Fintype G] :
    (leftRegular k G).invariants ≃ₗ[k] k where
  toFun v := v.1.coeff 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := (leftRegular k G).normInvariants (MonoidAlgebra.single 1 c)
  left_inv v := by
    ext g; have hg := congrArg (fun z : MonoidAlgebra k G ↦ z.coeff g) (v.2 g)
    simp [Representation.norm, ← (by simpa using hg : v.1.coeff 1 = v.1.coeff g)]
  right_inv c := by simp [Representation.norm]

/-- Evaluation of `Representation.invariantsLeftRegularEquiv` as the coefficient at `1 : G`. -/
@[simp, grind =] theorem invariantsLeftRegularEquiv_apply [Group G] [Fintype G]
    (v : (leftRegular k G).invariants) : invariantsLeftRegularEquiv k G v = v.1.coeff 1 := (rfl)

/-- Evaluation of the inverse of `Representation.invariantsLeftRegularEquiv`. -/
@[simp, grind =] theorem invariantsLeftRegularEquiv_symm_apply [Group G] [Fintype G] (c : k) :
    (invariantsLeftRegularEquiv k G).symm c =
      (leftRegular k G).normInvariants (MonoidAlgebra.single 1 c) := (rfl)

/-- On `leftRegular k G`, `invariantsToCoinvariants` acts under the regular identifications as
multiplication by $\lvert G \rvert$. -/
theorem coinvariantsLeftRegularEquiv_invariantsToCoinvariants [Group G] [Fintype G]
    (v : (leftRegular k G).invariants) :
    coinvariantsLeftRegularEquiv k G ((leftRegular k G).invariantsToCoinvariants v) =
      (Fintype.card G : k) * invariantsLeftRegularEquiv k G v := by
  conv_lhs => rw [← (invariantsLeftRegularEquiv k G).symm_apply_apply v]
  rw [invariantsLeftRegularEquiv_symm_apply, ← coinvariantsDescNorm_mk,
    invariantsToCoinvariants_coinvariantsDescNorm_apply, map_smul,
    coinvariantsLeftRegularEquiv_mk, MonoidAlgebra.augmentation_single, smul_eq_mul]

end RegularEquiv

/-- For `leftRegular (ZMod 2) (Multiplicative (ZMod 2))`, $\dim_{\mathbb{F}_2} V^G = 1$. -/
theorem finrank_invariants_leftRegular_zmodTwo :
    Module.finrank (ZMod 2) (leftRegular (ZMod 2) (Multiplicative (ZMod 2))).invariants = 1 :=
  (invariantsLeftRegularEquiv (ZMod 2) (Multiplicative (ZMod 2))).finrank_eq.trans
    (Module.finrank_self (ZMod 2))

/-- For `leftRegular (ZMod 2) (Multiplicative (ZMod 2))`, $\dim_{\mathbb{F}_2} V_G = 1$. -/
theorem finrank_coinvariants_leftRegular_zmodTwo :
    Module.finrank (ZMod 2)
      (Coinvariants (leftRegular (ZMod 2) (Multiplicative (ZMod 2)))) = 1 :=
  (coinvariantsLeftRegularEquiv (ZMod 2) (Multiplicative (ZMod 2))).finrank_eq.trans
    (Module.finrank_self (ZMod 2))

/-- Modular sharpness of `Representation.invariantsEquivCoinvariants`: on
$\mathbb{F}_2[\mathbb{Z}/2\mathbb{Z}]$, $c_\rho : V^G \to V_G$ is identically zero despite both
spaces having dimension $1$. -/
theorem invariantsToCoinvariants_leftRegular_zmodTwo :
    (leftRegular (ZMod 2) (Multiplicative (ZMod 2))).invariantsToCoinvariants = 0 := by
  ext v; apply (coinvariantsLeftRegularEquiv (ZMod 2) (Multiplicative (ZMod 2))).injective
  rw [LinearMap.zero_apply, map_zero, coinvariantsLeftRegularEquiv_invariantsToCoinvariants,
    Fintype.card_multiplicative, ZMod.card, Nat.cast_two,
    show (2 : ZMod 2) = 0 from CharTwo.two_eq_zero, zero_mul]

/-- On $\mathbb{F}_2[\mathbb{Z}/2\mathbb{Z}]$, `invariantsToCoinvariants` is not bijective. -/
theorem not_bijective_invariantsToCoinvariants_leftRegular_zmodTwo :
    ¬ Function.Bijective
      (leftRegular (ZMod 2) (Multiplicative (ZMod 2))).invariantsToCoinvariants := fun hbij ↦ by
  let e := invariantsLeftRegularEquiv (ZMod 2) (Multiplicative (ZMod 2))
  have hv₁ : e.symm 1 ≠ 0 := fun h0 ↦ one_ne_zero (by simpa using congrArg e h0 : (1 : ZMod 2) = 0)
  refine hv₁ (hbij.1 ?_); rw [invariantsToCoinvariants_leftRegular_zmodTwo]; rfl

end ModularSharpness

/-! ### Intertwining multiplicities and split exact additivity -/

section IntertwiningEquiv

variable {k G V V₁ V₂ W W₁ W₂ U : Type*} [CommSemiring k] [Monoid G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
  [AddCommMonoid W] [Module k W] [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
  [AddCommMonoid U] [Module k U]

section CongrEquiv

variable {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
  {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}

/-- Equivalences $e_1 : \rho_1 \simeq \rho_2$ and $e_2 : \sigma_1 \simeq \sigma_2$ induce a
$k$-linear isomorphism between the spaces of $G$-intertwining maps. -/
def IntertwiningMap.congrLinearEquiv (e₁ : ρ₁.Equiv ρ₂) (e₂ : σ₁.Equiv σ₂) :
    (ρ₁.IntertwiningMap σ₁) ≃ₗ[k] (ρ₂.IntertwiningMap σ₂) where
  toFun f := e₂.toIntertwiningMap.comp (f.comp e₁.symm.toIntertwiningMap)
  invFun g := e₂.symm.toIntertwiningMap.comp (g.comp e₁.toIntertwiningMap)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

/-- Pointwise evaluation of `Representation.IntertwiningMap.congrLinearEquiv`. -/
@[simp, grind =] theorem IntertwiningMap.congrLinearEquiv_apply
    (e₁ : ρ₁.Equiv ρ₂) (e₂ : σ₁.Equiv σ₂) (f : ρ₁.IntertwiningMap σ₁) (v : V₂) :
    IntertwiningMap.congrLinearEquiv e₁ e₂ f v = e₂ (f (e₁.symm v)) := (rfl)

/-- Pointwise evaluation of the inverse of `Representation.IntertwiningMap.congrLinearEquiv`. -/
@[simp, grind =] theorem IntertwiningMap.congrLinearEquiv_symm_apply
    (e₁ : ρ₁.Equiv ρ₂) (e₂ : σ₁.Equiv σ₂) (g : ρ₂.IntertwiningMap σ₂) (v : V₁) :
    (IntertwiningMap.congrLinearEquiv e₁ e₂).symm g v = e₂.symm (g (e₁ v)) := (rfl)

end CongrEquiv

section ProdEquiv

variable (ρ : Representation k G V) (σ₁ : Representation k G W₁) (σ₂ : Representation k G W₂)
  (τ : Representation k G U)

/-- Universal pairing $k$-linear isomorphism into a binary product representation. -/
noncomputable def IntertwiningMap.prodRightLinearEquiv :
    (ρ.IntertwiningMap (σ₁.prod σ₂)) ≃ₗ[k] (ρ.IntertwiningMap σ₁ × ρ.IntertwiningMap σ₂) where
  toFun f := ((IntertwiningMap.fst k σ₁ σ₂).comp f, (IntertwiningMap.snd k σ₁ σ₂).comp f)
  invFun p := p.1.prod p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

/-- First projection of `Representation.IntertwiningMap.prodRightLinearEquiv`. -/
@[simp, grind =] theorem IntertwiningMap.prodRightLinearEquiv_apply_fst
    (f : ρ.IntertwiningMap (σ₁.prod σ₂)) :
    (IntertwiningMap.prodRightLinearEquiv ρ σ₁ σ₂ f).1 = (IntertwiningMap.fst k σ₁ σ₂).comp f :=
  (rfl)

/-- Second projection of `Representation.IntertwiningMap.prodRightLinearEquiv`. -/
@[simp, grind =] theorem IntertwiningMap.prodRightLinearEquiv_apply_snd
    (f : ρ.IntertwiningMap (σ₁.prod σ₂)) :
    (IntertwiningMap.prodRightLinearEquiv ρ σ₁ σ₂ f).2 = (IntertwiningMap.snd k σ₁ σ₂).comp f :=
  (rfl)

/-- Inverse action of `Representation.IntertwiningMap.prodRightLinearEquiv`. -/
@[simp, grind =] theorem IntertwiningMap.prodRightLinearEquiv_symm_apply
    (p : ρ.IntertwiningMap σ₁ × ρ.IntertwiningMap σ₂) :
    (IntertwiningMap.prodRightLinearEquiv ρ σ₁ σ₂).symm p = p.1.prod p.2 := (rfl)

/-- Universal copairing $k$-linear isomorphism out of a binary product representation. -/
noncomputable def IntertwiningMap.prodLeftLinearEquiv :
    ((σ₁.prod σ₂).IntertwiningMap τ) ≃ₗ[k] (σ₁.IntertwiningMap τ × σ₂.IntertwiningMap τ) where
  toFun f := (f.comp (IntertwiningMap.inl k σ₁ σ₂), f.comp (IntertwiningMap.inr k σ₁ σ₂))
  invFun p := p.1.comp (IntertwiningMap.fst k σ₁ σ₂) + p.2.comp (IntertwiningMap.snd k σ₁ σ₂)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by
    ext x <;> simp [IntertwiningMap.inl, IntertwiningMap.inr, IntertwiningMap.prod,
      Prod.mk_zero_zero]
  right_inv _ := by ext <;> simp [IntertwiningMap.inl, IntertwiningMap.inr, IntertwiningMap.prod]

/-- First projection of `Representation.IntertwiningMap.prodLeftLinearEquiv`. -/
@[simp, grind =] theorem IntertwiningMap.prodLeftLinearEquiv_apply_fst
    (f : (σ₁.prod σ₂).IntertwiningMap τ) :
    (IntertwiningMap.prodLeftLinearEquiv σ₁ σ₂ τ f).1 = f.comp (IntertwiningMap.inl k σ₁ σ₂) :=
  (rfl)

/-- Second projection of `Representation.IntertwiningMap.prodLeftLinearEquiv`. -/
@[simp, grind =] theorem IntertwiningMap.prodLeftLinearEquiv_apply_snd
    (f : (σ₁.prod σ₂).IntertwiningMap τ) :
    (IntertwiningMap.prodLeftLinearEquiv σ₁ σ₂ τ f).2 = f.comp (IntertwiningMap.inr k σ₁ σ₂) :=
  (rfl)

/-- Inverse action of `Representation.IntertwiningMap.prodLeftLinearEquiv`. -/
@[simp, grind =] theorem IntertwiningMap.prodLeftLinearEquiv_symm_apply
    (p : σ₁.IntertwiningMap τ × σ₂.IntertwiningMap τ) :
    (IntertwiningMap.prodLeftLinearEquiv σ₁ σ₂ τ).symm p =
      p.1.comp (IntertwiningMap.fst k σ₁ σ₂) + p.2.comp (IntertwiningMap.snd k σ₁ σ₂) := (rfl)

end ProdEquiv

/-- The intertwining multiplicity $m_G(\rho, \sigma) := \mathrm{finrank}_k\,\mathrm{Hom}_G(V, W)$
of $\rho$ in $\sigma$. -/
noncomputable def intertwiningMult (ρ : Representation k G V) (σ : Representation k G W) : ℕ :=
  Module.finrank k (ρ.IntertwiningMap σ)

/-- Definitional expansion of `Representation.intertwiningMult`. -/
theorem intertwiningMult_def (ρ : Representation k G V) (σ : Representation k G W) :
    intertwiningMult ρ σ = Module.finrank k (ρ.IntertwiningMap σ) := (rfl)

end IntertwiningEquiv

section SplitExact

variable {k G W₁ W₂ U : Type*} [Ring k] [Monoid G]
  [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂] [AddCommGroup U] [Module k U]
  {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂} {υ : Representation k G U}
  (i : σ₁.IntertwiningMap υ) (p : υ.IntertwiningMap σ₂) (s : σ₂.IntertwiningMap υ)

private theorem bijective_coprod_of_splitExact (hps : p.comp s = .id σ₂) (hi : Function.Injective i)
    (hexact : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap) :
    Function.Bijective
      (i.comp (IntertwiningMap.fst k σ₁ σ₂) + s.comp (IntertwiningMap.snd k σ₁ σ₂)) := by
  have hps_apply (w : W₂) : p (s w) = w := DFunLike.congr_fun hps w
  refine ⟨fun x y hxy ↦ ?_, fun u ↦ ?_⟩
  · change i x.1 + s x.2 = i y.1 + s y.2 at hxy
    have hsub : i (x.1 - y.1) + s (x.2 - y.2) = 0 := by
      rw [map_sub, map_sub, sub_add_sub_comm, hxy, sub_self]
    have hpi : p (i (x.1 - y.1)) = 0 :=
      LinearMap.mem_ker.mp (hexact ▸ LinearMap.mem_range_self i.toLinearMap (x.1 - y.1))
    have hx2 : x.2 = y.2 := by
      have hp0 := congrArg p hsub
      rw [map_add, map_zero, hpi, zero_add, hps_apply] at hp0; exact sub_eq_zero.mp hp0
    rw [hx2, sub_self, map_zero, add_zero] at hsub
    exact Prod.ext (sub_eq_zero.mp (hi (hsub.trans (map_zero i).symm))) hx2
  · have hker : u - s (p u) ∈ LinearMap.ker p.toLinearMap := by
      rw [LinearMap.mem_ker]; change p (u - s (p u)) = 0; rw [map_sub, hps_apply, sub_self]
    obtain ⟨w₁, hw₁⟩ := hexact.symm ▸ hker; refine ⟨(w₁, p u), ?_⟩
    change i w₁ + s (p u) = u; change i w₁ = u - s (p u) at hw₁; rw [hw₁, sub_add_cancel]

/-- Equivariant direct-sum decomposition $\sigma_1 \times \sigma_2 \simeq_G \upsilon$ associated to
a split short exact sequence $0 \to W_1 \xrightarrow{i} U \xrightarrow{p} W_2 \to 0$ with
equivariant section $s : W_2 \to U$ ($p \circ s = \mathrm{id}_{W_2}$). -/
noncomputable def splitExactEquivProd (hps : p.comp s = .id σ₂) (hi : Function.Injective i)
    (hexact : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap) :
    (σ₁.prod σ₂).Equiv υ :=
  Equiv.mk
    (LinearEquiv.ofBijective
      (i.comp (IntertwiningMap.fst k σ₁ σ₂) + s.comp (IntertwiningMap.snd k σ₁ σ₂)).toLinearMap
      (bijective_coprod_of_splitExact i p s hps hi hexact))
    (i.comp (IntertwiningMap.fst k σ₁ σ₂) + s.comp (IntertwiningMap.snd k σ₁ σ₂)).isIntertwining'

/-- Underlying `LinearMap` of `Representation.splitExactEquivProd`. -/
theorem splitExactEquivProd_def (hps : p.comp s = .id σ₂) (hi : Function.Injective i)
    (hexact : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap) :
    (splitExactEquivProd i p s hps hi hexact).toLinearMap =
      (i.comp (IntertwiningMap.fst k σ₁ σ₂) + s.comp (IntertwiningMap.snd k σ₁ σ₂)).toLinearMap :=
  (rfl)

/-- Pointwise evaluation of `Representation.splitExactEquivProd`. -/
@[simp, grind =] theorem splitExactEquivProd_apply (hps : p.comp s = .id σ₂)
    (hi : Function.Injective i)
    (hexact : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap) (x : W₁ × W₂) :
    splitExactEquivProd i p s hps hi hexact x = i x.1 + s x.2 := (rfl)

/-- Second coordinate of the inverse of `Representation.splitExactEquivProd`. -/
@[simp, grind =] theorem snd_splitExactEquivProd_symm_apply (hps : p.comp s = .id σ₂)
    (hi : Function.Injective i)
    (hexact : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap) (u : U) :
    ((splitExactEquivProd i p s hps hi hexact).symm u).2 = p u := by
  set x := (splitExactEquivProd i p s hps hi hexact).symm u
  have hx : i x.1 + s x.2 = u := (splitExactEquivProd i p s hps hi hexact).apply_symm_apply u
  have hpi : p (i x.1) = 0 :=
    LinearMap.mem_ker.mp (hexact ▸ LinearMap.mem_range_self i.toLinearMap x.1)
  calc
    x.2 = p (s x.2) := (DFunLike.congr_fun hps x.2).symm
    _ = p (i x.1 + s x.2) := by rw [map_add, hpi, zero_add]
    _ = p u := by rw [hx]

/-- Image under `i` of the first coordinate of the inverse of
`Representation.splitExactEquivProd`. -/
@[simp, grind =] theorem map_fst_splitExactEquivProd_symm_apply (hps : p.comp s = .id σ₂)
    (hi : Function.Injective i)
    (hexact : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap) (u : U) :
    i ((splitExactEquivProd i p s hps hi hexact).symm u).1 = u - s (p u) := by
  have hx := (splitExactEquivProd i p s hps hi hexact).apply_symm_apply u
  rw [splitExactEquivProd_apply, snd_splitExactEquivProd_symm_apply] at hx
  exact eq_sub_of_add_eq hx

end SplitExact

section MultiplicityField

variable {k G V V₁ V₂ W₁ W₂ U : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
  [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂] [AddCommGroup U] [Module k U]

/-- Over a field $k$, intertwining multiplicity is invariant under representation equivalences when
the intertwining space is finite-dimensional. -/
theorem intertwiningMult_congr {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (e₁ : ρ₁.Equiv ρ₂) (e₂ : σ₁.Equiv σ₂) [FiniteDimensional k (ρ₁.IntertwiningMap σ₁)] :
    intertwiningMult ρ₁ σ₁ = intertwiningMult ρ₂ σ₂ := by
  let b := Module.Basis.ofVectorSpace k (ρ₁.IntertwiningMap σ₁)
  rw [intertwiningMult_def, intertwiningMult_def, Module.finrank_eq_card_basis b,
    Module.finrank_eq_card_basis (b.map (IntertwiningMap.congrLinearEquiv e₁ e₂))]

/-- Over a field $k$, intertwining multiplicity is additive in finite-Hom product targets. -/
theorem intertwiningMult_prod_right (ρ : Representation k G V)
    (σ₁ : Representation k G W₁) (σ₂ : Representation k G W₂)
    [FiniteDimensional k (ρ.IntertwiningMap σ₁)] [FiniteDimensional k (ρ.IntertwiningMap σ₂)] :
    intertwiningMult ρ (σ₁.prod σ₂) = intertwiningMult ρ σ₁ + intertwiningMult ρ σ₂ := by
  rw [intertwiningMult_def, intertwiningMult_def, intertwiningMult_def,
    (IntertwiningMap.prodRightLinearEquiv ρ σ₁ σ₂).finrank_eq, Module.finrank_prod]

/-- Over a field $k$, intertwining multiplicity is additive in finite-Hom product sources. -/
theorem intertwiningMult_prod_left (σ₁ : Representation k G W₁) (σ₂ : Representation k G W₂)
    (τ : Representation k G U)
    [FiniteDimensional k (σ₁.IntertwiningMap τ)] [FiniteDimensional k (σ₂.IntertwiningMap τ)] :
    intertwiningMult (σ₁.prod σ₂) τ = intertwiningMult σ₁ τ + intertwiningMult σ₂ τ := by
  rw [intertwiningMult_def, intertwiningMult_def, intertwiningMult_def,
    (IntertwiningMap.prodLeftLinearEquiv σ₁ σ₂ τ).finrank_eq, Module.finrank_prod]

/-- Over a field $k$, an equivariantly split short exact sequence
$0 \to W_1 \xrightarrow{i} U \xrightarrow{p} W_2 \to 0$ satisfies
$m_G(\rho, \upsilon) = m_G(\rho, \sigma_1) + m_G(\rho, \sigma_2)$ when the summand intertwining
spaces are finite-dimensional. -/
theorem intertwiningMult_eq_add_of_splitExact (ρ : Representation k G V)
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂} {υ : Representation k G U}
    [FiniteDimensional k (ρ.IntertwiningMap σ₁)] [FiniteDimensional k (ρ.IntertwiningMap σ₂)]
    (i : σ₁.IntertwiningMap υ) (p : υ.IntertwiningMap σ₂) (s : σ₂.IntertwiningMap υ)
    (hps : p.comp s = .id σ₂) (hi : Function.Injective i)
    (hexact : LinearMap.range i.toLinearMap = LinearMap.ker p.toLinearMap) :
    intertwiningMult ρ υ = intertwiningMult ρ σ₁ + intertwiningMult ρ σ₂ := by
  have : FiniteDimensional k (ρ.IntertwiningMap (σ₁.prod σ₂)) :=
    Module.Finite.equiv (IntertwiningMap.prodRightLinearEquiv ρ σ₁ σ₂).symm
  rw [← intertwiningMult_congr (Equiv.refl ρ) (splitExactEquivProd i p s hps hi hexact),
    intertwiningMult_prod_right]

end MultiplicityField

end Representation

/-! ### Quadratic characters and twisted invariant subspaces -/

namespace MonoidHom

section Ring

variable {G H R : Type*} [Monoid G] [Monoid H] [Ring R]

/-- A multiplicative monoid homomorphism $\chi : G \to R$ into a ring $R$ is a *quadratic
character* if $\chi(g) \in \{1, -1\}$ for every $g \in G$. -/
def IsQuadraticCharacter (χ : G →* R) : Prop := ∀ g : G, χ g = 1 ∨ χ g = -1

/-- Definitional expansion of `MonoidHom.IsQuadraticCharacter`. -/
theorem isQuadraticCharacter_def (χ : G →* R) :
    χ.IsQuadraticCharacter = ∀ g : G, χ g = 1 ∨ χ g = -1 := (rfl)

/-- Unfolding equivalence for `MonoidHom.IsQuadraticCharacter`. -/
@[simp, grind =] theorem isQuadraticCharacter_iff {χ : G →* R} :
    χ.IsQuadraticCharacter ↔ ∀ g : G, χ g = 1 ∨ χ g = -1 := Iff.rfl

/-- The trivial character `1 : G →* R` is a quadratic character. -/
theorem isQuadraticCharacter_one : (1 : G →* R).IsQuadraticCharacter := fun _ ↦ Or.inl rfl

/-- The canonical sign character `TauCeti.cyclicTwoSign R` on `Multiplicative (ZMod 2)` is a
quadratic character. -/
theorem isQuadraticCharacter_cyclicTwoSign :
    (TauCeti.cyclicTwoSign R).IsQuadraticCharacter :=
  fun g ↦ by rw [TauCeti.cyclicTwoSign_apply]; exact neg_one_pow_eq_or R _

/-- Every value of a quadratic character satisfies $\chi(g) \cdot \chi(g) = 1$. -/
theorem IsQuadraticCharacter.mul_self {χ : G →* R} (hχ : χ.IsQuadraticCharacter) (g : G) :
    χ g * χ g = 1 := by rcases hχ g with hg | hg <;> simp [hg]

/-- Every value of a quadratic character satisfies $\chi(g)^2 = 1$. -/
theorem IsQuadraticCharacter.sq_eq_one {χ : G →* R} (hχ : χ.IsQuadraticCharacter) (g : G) :
    χ g ^ 2 = 1 := by rw [sq, hχ.mul_self g]

/-- Over a nontrivial ring $R$, a quadratic character never vanishes. -/
theorem IsQuadraticCharacter.ne_zero [Nontrivial R] {χ : G →* R} (hχ : χ.IsQuadraticCharacter)
    (g : G) : χ g ≠ 0 := fun h0 ↦ zero_ne_one (α := R) (by simpa [h0] using hχ.mul_self g)

/-- Canonical unit-group lift $\chi^\times : G \to R^\times$ of a quadratic character. -/
def IsQuadraticCharacter.toUnits {χ : G →* R} (hχ : χ.IsQuadraticCharacter) : G →* Rˣ where
  toFun g := ⟨χ g, χ g, hχ.mul_self g, hχ.mul_self g⟩
  map_one' := Units.ext χ.map_one
  map_mul' g₁ g₂ := Units.ext (χ.map_mul g₁ g₂)

/-- Definitional expansion of `MonoidHom.IsQuadraticCharacter.toUnits`. -/
theorem IsQuadraticCharacter.toUnits_def {χ : G →* R} (hχ : χ.IsQuadraticCharacter) :
    hχ.toUnits =
      { toFun := fun g ↦ ⟨χ g, χ g, hχ.mul_self g, hχ.mul_self g⟩
        map_one' := Units.ext χ.map_one
        map_mul' := fun g₁ g₂ ↦ Units.ext (χ.map_mul g₁ g₂) } := (rfl)

/-- Coercion of `MonoidHom.IsQuadraticCharacter.toUnits` back to `R`. -/
@[simp, grind =] theorem IsQuadraticCharacter.coe_toUnits_apply {χ : G →* R}
    (hχ : χ.IsQuadraticCharacter) (g : G) : ((hχ.toUnits g : Rˣ) : R) = χ g := (rfl)

/-- Coercion of the inverse of `MonoidHom.IsQuadraticCharacter.toUnits` back to `R`. -/
@[simp, grind =] theorem IsQuadraticCharacter.coe_toUnits_inv_apply {χ : G →* R}
    (hχ : χ.IsQuadraticCharacter) (g : G) : (((hχ.toUnits g)⁻¹ : Rˣ) : R) = χ g := (rfl)

/-- Pullback of a quadratic character along any monoid homomorphism is a quadratic character. -/
theorem IsQuadraticCharacter.comp {χ : G →* R} (hχ : χ.IsQuadraticCharacter) (φ : H →* G) :
    (χ.comp φ).IsQuadraticCharacter := fun h ↦ hχ (φ h)

/-- Whenever two quadratic characters disagree at $g \in G$, $\chi_2(g) = -\chi_1(g)$. -/
theorem IsQuadraticCharacter.eq_neg_of_ne {χ₁ χ₂ : G →* R} (h₁ : χ₁.IsQuadraticCharacter)
    (h₂ : χ₂.IsQuadraticCharacter) {g : G} (hne : χ₁ g ≠ χ₂ g) : χ₂ g = -χ₁ g := by
  rcases h₁ g with hg₁ | hg₁ <;> rcases h₂ g with hg₂ | hg₂ <;> simp_all

/-- If a ring $R$ admits two distinct quadratic characters on $G$, then $2 \ne 0$ in $R$. -/
theorem IsQuadraticCharacter.two_ne_zero_of_ne {χ₁ χ₂ : G →* R} (h₁ : χ₁.IsQuadraticCharacter)
    (h₂ : χ₂.IsQuadraticCharacter) (hne : χ₁ ≠ χ₂) : (2 : R) ≠ 0 := by
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp hne; intro h2
  refine hg (sub_eq_zero.mp ?_)
  rw [h₁.eq_neg_of_ne h₂ hg, sub_neg_eq_add, ← two_mul, h2, zero_mul]

end Ring

/-- Over a commutative ring $R$, quadratic characters are closed under pointwise product. -/
theorem IsQuadraticCharacter.mul {G R : Type*} [Monoid G] [CommRing R] {χ₁ χ₂ : G →* R}
    (h₁ : χ₁.IsQuadraticCharacter) (h₂ : χ₂.IsQuadraticCharacter) :
    (χ₁ * χ₂).IsQuadraticCharacter := fun g ↦ by
  rcases h₁ g with hg₁ | hg₁ <;> rcases h₂ g with hg₂ | hg₂ <;> simp [hg₁, hg₂]

end MonoidHom

namespace Representation

section TwistBasic

variable {R G V : Type*} [Ring R] [Monoid G] [AddCommMonoid V] [Module R V]
  (ρ : Representation R G V)

/-- For an $R$-linear representation $\rho$ of a monoid $G$ over any ring $R$ and a quadratic
character $\chi : G \to R$, the $\chi$-twisted invariant subspace
$V^\chi = \{v \in V \mid \forall g \in G,\; \rho(g)(v) = \chi(g) v\} \le V$. -/
def quadraticTwistSubspace {χ : G →* R} (hχ : χ.IsQuadraticCharacter) : Submodule R V where
  carrier := {v : V | ∀ g : G, ρ g v = χ g • v}
  add_mem' {v₁ v₂} hv₁ hv₂ g := by rw [map_add, hv₁ g, hv₂ g, smul_add]
  zero_mem' g := by simp
  smul_mem' c {v} hv g := by
    rw [LinearMap.map_smul, hv g, ← mul_smul, ← mul_smul]
    rcases hχ g with hg | hg <;> simp [hg]

/-- Underlying set characterization of `Representation.quadraticTwistSubspace`. -/
theorem quadraticTwistSubspace_def {χ : G →* R} (hχ : χ.IsQuadraticCharacter) :
    (ρ.quadraticTwistSubspace hχ : Set V) = {v : V | ∀ g : G, ρ g v = χ g • v} := (rfl)

/-- Membership characterization for `Representation.quadraticTwistSubspace`. -/
@[simp, grind =] theorem mem_quadraticTwistSubspace {ρ : Representation R G V} {χ : G →* R}
    (hχ : χ.IsQuadraticCharacter) {v : V} :
    v ∈ ρ.quadraticTwistSubspace hχ ↔ ∀ g : G, ρ g v = χ g • v := Iff.rfl

/-- Every quadratic twisted invariant subspace $V^\chi$ is stable under $\rho(g)$. -/
theorem apply_mem_quadraticTwistSubspace {χ : G →* R} (hχ : χ.IsQuadraticCharacter) (g : G)
    {v : V} (hv : v ∈ ρ.quadraticTwistSubspace hχ) : ρ g v ∈ ρ.quadraticTwistSubspace hχ := by
  rw [hv g]; exact (ρ.quadraticTwistSubspace hχ).smul_mem (χ g) hv

end TwistBasic

section TwistBridge

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V)

/-- For the trivial quadratic character `1`, `Representation.quadraticTwistSubspace` coincides with
`Representation.invariants`. -/
@[simp] theorem quadraticTwistSubspace_one_eq_invariants
    (h1 : (1 : G →* R).IsQuadraticCharacter) : ρ.quadraticTwistSubspace h1 = ρ.invariants := by
  ext; simp

/-- Over a commutative ring $R$ and group $G$, $V^\chi$ coincides with the invariant submodule of
`ρ.charTwist hχ.toUnits`. -/
theorem quadraticTwistSubspace_eq_invariants_charTwist {χ : G →* R} (hχ : χ.IsQuadraticCharacter) :
    ρ.quadraticTwistSubspace hχ = (ρ.charTwist hχ.toUnits).invariants := by
  ext v
  simp only [mem_quadraticTwistSubspace, mem_invariants, charTwist_apply_apply,
    MonoidHom.IsQuadraticCharacter.coe_toUnits_apply]
  refine ⟨fun hv g ↦ by rw [hv g, ← mul_smul, hχ.mul_self g, one_smul], fun hv g ↦ ?_⟩
  calc
    ρ g v = (χ g * χ g) • ρ g v := by rw [hχ.mul_self g, one_smul]
    _ = χ g • (χ g • ρ g v) := mul_smul (χ g) (χ g) (ρ g v)
    _ = χ g • v := by rw [hv g]

/-- Canonical $R$-linear isomorphism $V^\chi \simeq_R (V \otimes \chi^\times)^G$ with the
invariants of `ρ.tprod (ofLinearCharacter hχ.toUnits)`. -/
noncomputable def quadraticTwistSubspaceEquivInvariantsTprod {χ : G →* R}
    (hχ : χ.IsQuadraticCharacter) :
    ρ.quadraticTwistSubspace hχ ≃ₗ[R] (ρ.tprod (ofLinearCharacter hχ.toUnits)).invariants :=
  (LinearEquiv.ofEq _ _ (ρ.quadraticTwistSubspace_eq_invariants_charTwist hχ)).trans
    (tprodOfLinearCharacterEquivCharTwist hχ.toUnits ρ).symm.invariantsLinearEquiv

/-- Underlying tensor formula for `Representation.quadraticTwistSubspaceEquivInvariantsTprod`. -/
@[simp, grind =] theorem coe_quadraticTwistSubspaceEquivInvariantsTprod_apply {χ : G →* R}
    (hχ : χ.IsQuadraticCharacter) (v : ρ.quadraticTwistSubspace hχ) :
    (ρ.quadraticTwistSubspaceEquivInvariantsTprod hχ v : TensorProduct R V R) =
      TensorProduct.tmul R v.1 (1 : R) := by
  simp [quadraticTwistSubspaceEquivInvariantsTprod]

end TwistBridge

section TwistIndependence

variable {K G V ι : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V]

/-- Over a field $K$ with $2 \ne 0$, if $v_1 \in V^{\chi_1}$ and $v_2 \in V^{\chi_2}$ for two
quadratic characters separated at $g_0 \in G$, then
$v_1 = (2^{-1} \chi_1(g_0)) (\rho(g_0)(v_1 + v_2) - \chi_2(g_0)(v_1 + v_2))$. -/
theorem eq_two_inv_smul_of_mem_quadraticTwistSubspace (h2 : (2 : K) ≠ 0)
    {ρ : Representation K G V} {χ₁ χ₂ : G →* K} (h₁ : χ₁.IsQuadraticCharacter)
    (h₂ : χ₂.IsQuadraticCharacter) {v₁ v₂ : V} (hv₁ : v₁ ∈ ρ.quadraticTwistSubspace h₁)
    (hv₂ : v₂ ∈ ρ.quadraticTwistSubspace h₂) {g₀ : G} (hg : χ₁ g₀ ≠ χ₂ g₀) :
    v₁ = ((2 : K)⁻¹ * χ₁ g₀) • (ρ g₀ (v₁ + v₂) - χ₂ g₀ • (v₁ + v₂)) := by
  have hdiff : ρ g₀ (v₁ + v₂) - χ₂ g₀ • (v₁ + v₂) = (2 * χ₁ g₀) • v₁ := by
    rw [map_add, hv₁ g₀, hv₂ g₀, smul_add, add_sub_add_comm, sub_self, add_zero, ← sub_smul,
      h₁.eq_neg_of_ne h₂ hg, sub_neg_eq_add, two_mul]
  have hunit : ((2 : K)⁻¹ * χ₁ g₀) * (2 * χ₁ g₀) = 1 := calc
    ((2 : K)⁻¹ * χ₁ g₀) * (2 * χ₁ g₀) = ((2 : K)⁻¹ * 2) * (χ₁ g₀ * χ₁ g₀) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ h2, h₁.mul_self g₀, mul_one]
  rw [hdiff, ← mul_smul, hunit, one_smul]

private theorem disjoint_quadraticTwistSubspace_sup (ρ : Representation K G V) {χ : ι → G →* K}
    (hχ : ∀ i, (χ i).IsQuadraticCharacter) {a : ι} (s : Finset ι) (hne : ∀ i ∈ s, χ a ≠ χ i) :
    Disjoint (ρ.quadraticTwistSubspace (hχ a))
      (s.sup fun i ↦ ρ.quadraticTwistSubspace (hχ i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b u _ ih =>
    have ih' := ih fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
    rw [Finset.sup_insert, disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hxa, hxs⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hxs
    obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp (hne b (Finset.mem_insert_self b u))
    have hdiff : (χ a g - χ b g) • x = ρ g z - χ b g • z := calc
      (χ a g - χ b g) • x = ρ g x - χ b g • x := by rw [sub_smul, hxa g]
      _ = (ρ g y - χ b g • y) + (ρ g z - χ b g • z) := by
        rw [← hyz, map_add, smul_add, add_sub_add_comm]
      _ = ρ g z - χ b g • z := by rw [hy g, sub_self, zero_add]
    have hle : (u.sup fun i ↦ ρ.quadraticTwistSubspace (hχ i)) ≤
        (u.sup fun i ↦ ρ.quadraticTwistSubspace (hχ i)).comap (ρ g) :=
      Finset.sup_le fun i hi _ hv ↦ Submodule.mem_comap.mpr
        (Finset.le_sup (f := fun j ↦ ρ.quadraticTwistSubspace (hχ j)) hi
          (ρ.apply_mem_quadraticTwistSubspace (hχ i) g hv))
    have hw_a := (ρ.quadraticTwistSubspace (hχ a)).smul_mem (χ a g - χ b g) hxa
    have hw_u : (χ a g - χ b g) • x ∈ u.sup fun i ↦ ρ.quadraticTwistSubspace (hχ i) :=
      hdiff ▸ Submodule.sub_mem _ (Submodule.mem_comap.mp (hle hz)) (Submodule.smul_mem _ _ hz)
    rw [disjoint_iff, Submodule.eq_bot_iff] at ih'
    exact (smul_eq_zero.mp (ih' _ ⟨hw_a, hw_u⟩)).resolve_left (sub_ne_zero.mpr hg)

/-- Complete-lattice independence (`iSupIndep`) of quadratic twisted invariant subspaces
$(V^{\chi_i})_{i \in \iota}$ for any family of pairwise distinct quadratic characters over a field
$K$ (including every field $K$ with $(2 : K) \ne 0$). -/
theorem iSupIndep_quadraticTwistSubspace (ρ : Representation K G V) {χ : ι → G →* K}
    (hχ : ∀ i, (χ i).IsQuadraticCharacter) (hne : Pairwise fun i j ↦ χ i ≠ χ j) :
    iSupIndep fun i ↦ ρ.quadraticTwistSubspace (hχ i) := by
  classical
  refine iSupIndep_iff_supIndep.mpr fun s ↦ Finset.supIndep_iff_disjoint_erase.mpr fun i _ ↦
    disjoint_quadraticTwistSubspace_sup ρ hχ (s.erase i) fun j hj ↦
      hne (Finset.ne_of_mem_erase hj).symm

/-- For a finite family of pairwise distinct quadratic characters and finite-dimensional $V$,
$\sum_{i \in \iota} \dim_K V^{\chi_i} = \dim_K (\bigsqcup_{i \in \iota} V^{\chi_i})$. -/
theorem sum_finrank_quadraticTwistSubspace_eq [Fintype ι] [FiniteDimensional K V]
    (ρ : Representation K G V) {χ : ι → G →* K} (hχ : ∀ i, (χ i).IsQuadraticCharacter)
    (hne : Pairwise fun i j ↦ χ i ≠ χ j) :
    (∑ i : ι, Module.finrank K (ρ.quadraticTwistSubspace (hχ i))) =
      Module.finrank K
        (Finset.univ.sup (fun i ↦ ρ.quadraticTwistSubspace (hχ i)) : Submodule K V) := by
  rw [Finset.sup_univ_eq_iSup,
    (TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep
      (ρ.iSupIndep_quadraticTwistSubspace hχ hne)).symm]

/-- For a finite family of pairwise distinct quadratic characters over a field $K$ and a
finite-dimensional $K$-representation $V$, $\sum_{i \in \iota} \dim_K V^{\chi_i} \le \dim_K V$. -/
theorem sum_finrank_quadraticTwistSubspace_le [Fintype ι] [FiniteDimensional K V]
    (ρ : Representation K G V) {χ : ι → G →* K} (hχ : ∀ i, (χ i).IsQuadraticCharacter)
    (hne : Pairwise fun i j ↦ χ i ≠ χ j) :
    (∑ i : ι, Module.finrank K (ρ.quadraticTwistSubspace (hχ i))) ≤ Module.finrank K V :=
  (ρ.sum_finrank_quadraticTwistSubspace_eq hχ hne).trans_le (Submodule.finrank_le _)

end TwistIndependence

end Representation

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

namespace MonoidHom

private def zmodFourSignChar : Multiplicative (ZMod 4) →* ZMod 5 where
  toFun g := (-1 : ZMod 5) ^ (Multiplicative.toAdd g).val
  map_one' := by decide
  map_mul' g₁ g₂ := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ (by decide : (-1 : ZMod 5) ^ 4 = 1), pow_add]

private def zmodFourOrderFourChar : Multiplicative (ZMod 4) →* ZMod 5 where
  toFun g := (2 : ZMod 5) ^ (Multiplicative.toAdd g).val
  map_one' := by decide
  map_mul' g₁ g₂ := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ (by decide : (2 : ZMod 5) ^ 4 = 1), pow_add]

/-- Positive non-vacuity witness for `MonoidHom.IsQuadraticCharacter` on
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z}) \to \mathbb{F}_5$. -/
theorem exists_isQuadraticCharacter_zmodFour :
    ∃ χ : Multiplicative (ZMod 4) →* ZMod 5, χ ≠ 1 ∧ χ.IsQuadraticCharacter :=
  ⟨zmodFourSignChar,
    fun h ↦ absurd (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 4))) (by decide),
    fun g ↦ neg_one_pow_eq_or (ZMod 5) (Multiplicative.toAdd g).val⟩

/-- Negative non-tautology witness for `MonoidHom.IsQuadraticCharacter` on
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z}) \to \mathbb{F}_5$. -/
theorem exists_not_isQuadraticCharacter_zmodFour :
    ∃ χ : Multiplicative (ZMod 4) →* ZMod 5, ¬ χ.IsQuadraticCharacter :=
  ⟨zmodFourOrderFourChar, by
    rw [isQuadraticCharacter_iff]; push Not
    exact ⟨Multiplicative.ofAdd (1 : ZMod 4), by decide⟩⟩

private theorem cyclicTwoSign_rat_ne_one : TauCeti.cyclicTwoSign ℚ ≠ 1 := fun h ↦ by
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 2))
  rw [TauCeti.cyclicTwoSign_ofAdd_one, MonoidHom.one_apply] at h1; norm_num at h1

end MonoidHom

namespace Representation

private theorem zmodTwoSwapRep_quadraticTwistSubspace_eq {χ : Multiplicative (ZMod 2) →* ℚ}
    (hχ : χ.IsQuadraticCharacter) :
    (zmodTwoSwapRep ℚ).quadraticTwistSubspace hχ =
      Submodule.span ℚ {((1 : ℚ), χ (Multiplicative.ofAdd (1 : ZMod 2)))} := by
  ext ⟨x, y⟩; rw [mem_quadraticTwistSubspace, Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨x, ?_⟩, fun ⟨c, hc⟩ g ↦ ?_⟩
  · have hs := congrArg Prod.fst (h (Multiplicative.ofAdd (1 : ZMod 2)))
    simp only [zmodTwoSwapRep_ofAdd_one_apply, Prod.smul_fst, smul_eq_mul] at hs
    ext <;> simp [hs, mul_comm]
  · rcases Prod.mk.inj hc with ⟨rfl, rfl⟩
    rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
    · simp
    · ext
      · simp [mul_comm]
      · simp only [zmodTwoSwapRep_ofAdd_one_apply, Prod.smul_snd, smul_eq_mul]
        rw [mul_left_comm, hχ.mul_self, mul_one]

/-- Positive non-vacuity witness for `quadraticTwistSubspace` on $\mathbb{Q} \times \mathbb{Q}$. -/
theorem exists_ne_zero_mem_quadraticTwistSubspace_zmodTwoSwapRep :
    ∃ v : ℚ × ℚ, v ≠ 0 ∧
      v ∈ (zmodTwoSwapRep ℚ).quadraticTwistSubspace MonoidHom.isQuadraticCharacter_cyclicTwoSign :=
  ⟨(1, -1), by simp, by
    rw [zmodTwoSwapRep_quadraticTwistSubspace_eq, TauCeti.cyclicTwoSign_ofAdd_one]
    exact Submodule.mem_span_singleton_self _⟩

/-- Negative witness for `quadraticTwistSubspace` on $\mathbb{Q} \times \mathbb{Q}$. -/
theorem exists_not_mem_quadraticTwistSubspace_zmodTwoSwapRep :
    ∃ v : ℚ × ℚ,
      v ∉ (zmodTwoSwapRep ℚ).quadraticTwistSubspace
        MonoidHom.isQuadraticCharacter_cyclicTwoSign := by
  refine ⟨(1, 1), fun h ↦ ?_⟩
  have hs := congrArg Prod.fst (h (Multiplicative.ofAdd (1 : ZMod 2)))
  norm_num [zmodTwoSwapRep_ofAdd_one_apply, TauCeti.cyclicTwoSign_ofAdd_one] at hs

/-- On `trivial ℚ (Multiplicative (ZMod 2)) ℚ`, the sign-twisted subspace vanishes, showing strict
inequality in `Representation.sum_finrank_quadraticTwistSubspace_le`. -/
theorem quadraticTwistSubspace_trivial_cyclicTwoSign_eq_bot :
    (trivial ℚ (Multiplicative (ZMod 2)) ℚ).quadraticTwistSubspace
      MonoidHom.isQuadraticCharacter_cyclicTwoSign = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  have h := hx (Multiplicative.ofAdd (1 : ZMod 2))
  rw [trivial_apply, TauCeti.cyclicTwoSign_ofAdd_one, neg_one_smul] at h; linarith

/-- Packaged $2$-character witness on $\mathbb{Q} \times \mathbb{Q}$ achieving exact equality in
`Representation.sum_finrank_quadraticTwistSubspace_le`. -/
theorem exists_quadraticTwistSubspace_sum_finrank_eq :
    ∃ (χ : Bool → Multiplicative (ZMod 2) →* ℚ) (hχ : ∀ b, (χ b).IsQuadraticCharacter),
      (Pairwise fun b₁ b₂ ↦ χ b₁ ≠ χ b₂) ∧
      (∑ b : Bool, Module.finrank ℚ ((zmodTwoSwapRep ℚ).quadraticTwistSubspace (hχ b))) =
        Module.finrank ℚ (ℚ × ℚ) := by
  refine ⟨fun b ↦ cond b (TauCeti.cyclicTwoSign ℚ) 1,
    fun b ↦ b.rec (motive := fun b ↦ (cond b (TauCeti.cyclicTwoSign ℚ) 1).IsQuadraticCharacter)
      MonoidHom.isQuadraticCharacter_one MonoidHom.isQuadraticCharacter_cyclicTwoSign,
    fun b₁ b₂ hne ↦ ?_, ?_⟩
  · rcases b₁ with _ | _ <;> rcases b₂ with _ | _
    exacts [absurd rfl hne, MonoidHom.cyclicTwoSign_rat_ne_one.symm,
      MonoidHom.cyclicTwoSign_rat_ne_one, absurd rfl hne]
  · rw [Fintype.sum_bool]; dsimp only [Bool.cond_true, Bool.cond_false]
    rw [zmodTwoSwapRep_quadraticTwistSubspace_eq, zmodTwoSwapRep_quadraticTwistSubspace_eq,
      TauCeti.cyclicTwoSign_ofAdd_one, MonoidHom.one_apply,
      finrank_span_singleton (by simp : ((1 : ℚ), (-1 : ℚ)) ≠ 0),
      finrank_span_singleton (by simp : ((1 : ℚ), (1 : ℚ)) ≠ 0),
      Module.finrank_prod, Module.finrank_self]

end Representation

end Witnesses
