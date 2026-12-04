module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Moret-Bailly Split Extensions and Dwork-Pencil Potential Modularity Foundations

Algebraic, Galois-theoretic, symplectic, and $p$-adic Hodge-theoretic foundations underlying
potential modularity arguments via Dwork hypersurface pencils and Moret-Bailly split extensions,
following L. Moret-Bailly (*Ann. Sci. Éc. Norm. Supér.* (4) **22** (1989), 161–179),
M. Harris, N. Shepherd-Barron, and R. Taylor (*Ann. of Math.* (2) **171** (2010), 779–813,
Proposition 1.6 and Theorem 3.1), and T. Barnet-Lamb, T. Gee, D. Geraghty, and R. Taylor
(*Ann. of Math.* (2) **179** (2014), 501–609, Theorem A and Theorem 4.5.1).

## Main declarations

- **Number-field degree, tower multiplicativity, and linear-disjoint avoidance**:
  `numberField_finrank_pos`, `finrank_rat_self`, `numberField_ext_finrank_pos`,
  `finrank_tower_mul`, `avoidance_relative_finrank`, `field_avoidance_finrank`,
  `galois_restrict_surjective`, `galois_avoidance_card_eq`, `ker_inf_normal`,
  `ker_inf_index_le`, `ker_inf_index_le_natCard`.
- **Degree-$n$ Dwork hypersurface pencil, symmetries, Euler identity, and Jacobian smoothness**:
  `dworkPoly`, `dworkPartial`, `dworkPoly_zero_vec`, `dworkPartial_zero_vec`, `dworkPoly_smul`,
  `dworkPartial_smul`, `mul_dworkPartial_eq`, `dworkEuler_identity`, `dworkPoly_perm`,
  `IsDiagonalDworkSymmetry`, `isDiagonalDworkSymmetry_ones`, `dworkPoly_diag_mul`,
  `dworkDiagSubgroup`, `mem_dworkDiagSubgroup_iff`, `dworkPoly_subgroup_action`,
  `negPair_mem_dworkDiagSubgroup`, `dworkCritical_pow_eq`, `dworkCritical_prod_pow_eq`,
  `dwork_jacobian_smooth`, `dworkPoly_one_ones`, `dworkPartial_one_ones`,
  `dwork_singular_fiber_one`, `DworkPencil`, `evalDworkPencil`, `IsSmoothDworkPencil`,
  `evalDworkPencil_eq_dworkPoly`, `smoothDworkPencil_critical_zero`.
- **Symplectic multiplier group and residual Galois matching**:
  `PreservesSimilitude`, `preservesSimilitude_one`, `preservesSimilitude_mul`,
  `preservesSimilitude_inv`, `preservesSimilitude_unique_mult`, `preservesSimilitude_det_sq`,
  `stdSymplecticTwo`, `det_stdSymplecticTwo`, `isUnit_det_stdSymplecticTwo`,
  `preservesSimilitude_stdSymplecticTwo`, `stdSymplecticFour`, `det_stdSymplecticFour`,
  `isUnit_det_stdSymplecticFour`, `SimilitudePair`, `compSimilitudePair`, `IsSimilitudeOf`,
  `isSimilitudeOf_comp`, `ResidualMatchOn`, `residualMatchOn_refl`, `residualMatchOn_symm`,
  `residualMatchOn_trans`, `residualMatchOn_trace`, `residualMatchOn_det`,
  `residualMatchOn_charpoly`, `residualJointKer`, `instNormalResidualJointKer`,
  `mem_residualJointKer_iff`, `residualMatchOn_residualJointKer`,
  `normal_inf_residualJointKer`, `residualJointKer_index_le`, `residualMatchOn_inf_ker_eq`.
- **Fontaine–Laffaille inertial preservation and Moret-Bailly split compatibility**:
  `IsFontaineLaffailleAdmissible`, `strictMono_span_ge_pred`, `admissible_rank_le_prime_sub_one`,
  `InertialHodgeWeights`, `scaleHodgeWeights`, `scaleHodgeWeights_one`, `scaleHodgeWeights_mul`,
  `IsUnramifiedFL`, `unramifiedFL_scale_one`, `GaloisSplitTower`, `IsLinearDisjointDeg`,
  `IsSplitOnPlaces`, `IsMoretBaillyCompatible`, `moretBailly_split_synthesis`.
- **Closed ground witnesses and hypothesis-sharpness boundaries**:
  `dworkCubicFive`, `dworkCubicSeven`, `dworkQuarticSeven`, `dworkQuarticRat`,
  `isSmooth_dworkCubicFive`, `isSmooth_dworkCubicSeven`, `isSmooth_dworkQuarticSeven`,
  `isSmooth_dworkQuarticRat`, `cubeRootSeven_mem_dworkDiagSubgroup`,
  `dworkCubicFive_critical_zero`, `dworkQuarticSeven_critical_zero`,
  `dworkQuarticRat_critical_zero`, `symplecticPairTwoFive`, `symplecticPairFourSeven`,
  `symplecticPairTwoRat`, `isSimilitudeOf_symplecticPairTwoFive`,
  `isSimilitudeOf_symplecticPairFourSeven`, `isSimilitudeOf_symplecticPairTwoRat`,
  `ellipticWeightsFive`, `calabiYauWeightsSeven`, `admissible_ellipticWeightsFive`,
  `admissible_calabiYauWeightsSeven`, `unramifiedFL_ellipticWeightsFive`,
  `unramifiedFL_calabiYauWeightsSeven`, `quadraticSplitTowerFive`, `cubicSplitTowerSeven`,
  `linearDisjoint_quadraticTowerFive`, `linearDisjoint_cubicTowerSeven`,
  `splitOnPlaces_quadraticTowerFive`, `splitOnPlaces_cubicTowerSeven`,
  `moretBailly_quadraticTowerFive`, `moretBailly_cubicTowerSeven`, `dworkCubic_singular_at_one`,
  `dworkPartial_charThree_zero`, `no_strictMono_span_at_prime_two`,
  `not_admissible_prime_two`, `not_admissible_span_prime_sub_one`,
  `ramified_scale_overflows_window`.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.MoretBaillySplit

section NumberFieldTowers

/-- Every number field $F$ has positive $\mathbb{Q}$-degree $[F : \mathbb{Q}] \ge 1$. -/
theorem numberField_finrank_pos (F : Type*) [Field F] [NumberField F] :
    1 ≤ Module.finrank ℚ F := by
  have hfin : FiniteDimensional ℚ F := NumberField.to_finiteDimensional
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  omega

/-- The rational field $\mathbb{Q}$ has degree $[\mathbb{Q} : \mathbb{Q}] = 1$ over itself. -/
@[scoped simp]
theorem finrank_rat_self : Module.finrank ℚ ℚ = 1 := by
  have hself : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  exact hself

/-- Any finite field extension $L / F$ of a number field $F$ has positive absolute degree
$[L : \mathbb{Q}] \ge 1$. -/
theorem numberField_ext_finrank_pos (F L : Type*) [Field F] [NumberField F] [Field L]
    [Algebra ℚ L] [Algebra F L] [IsScalarTower ℚ F L] [Module.Finite F L] :
    1 ≤ Module.finrank ℚ L := by
  have hF : 1 ≤ Module.finrank ℚ F := numberField_finrank_pos F
  have hFL : 1 ≤ Module.finrank F L := Nat.succ_le_of_lt Module.finrank_pos
  have hmul : Module.finrank ℚ F * Module.finrank F L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ F L
  have hprod : 1 ≤ Module.finrank ℚ F * Module.finrank F L := Nat.mul_le_mul hF hFL
  omega

/-- Transitivity of finiteness and multiplicativity of `Module.finrank` in free finite scalar
towers $F \to F' \to L$. -/
theorem finrank_tower_mul (F F' L : Type*) [CommRing F] [StrongRankCondition F]
    [CommRing F'] [StrongRankCondition F'] [AddCommGroup L] [Module F F'] [Module F L]
    [Module F' L] [IsScalarTower F F' L] [Module.Free F F'] [Module.Finite F F']
    [Module.Free F' L] [Module.Finite F' L] :
    Module.Finite F L ∧ Module.finrank F F' * Module.finrank F' L = Module.finrank F L :=
  ⟨Module.Finite.trans F' L, Module.finrank_mul_finrank F F' L⟩

/-- Concrete linear-disjoint avoidance criterion in towers: if $F' / F$ is free and finite over a
nontrivial ring $F'$ and a module $K_0$ with $\mathrm{finrank}_F(K_0) \ge 2$ realizes full product
rank $\mathrm{finrank}_F(L) = \mathrm{finrank}_F(F') \cdot \mathrm{finrank}_F(K_0)$ in a tower
$F \to F' \to L$, then $\mathrm{finrank}_{F'}(L) = \mathrm{finrank}_F(K_0) \ge 2$. -/
theorem avoidance_relative_finrank (F F' K₀ L : Type*) [Ring F] [StrongRankCondition F]
    [IsDomain F] [Ring F'] [StrongRankCondition F'] [Nontrivial F'] [Module F F']
    [Module.IsTorsionFree F F'] [AddCommGroup K₀] [Module F K₀]
    [AddCommGroup L] [Module F L] [Module F' L] [IsScalarTower F F' L]
    [Module.Free F F'] [Module.Finite F F'] [Module.Free F' L]
    (hK₀ : 2 ≤ Module.finrank F K₀)
    (hcomp : Module.finrank F L = Module.finrank F F' * Module.finrank F K₀) :
    Module.finrank F' L = Module.finrank F K₀ ∧ 2 ≤ Module.finrank F' L := by
  have hpos : 0 < Module.finrank F F' := Module.finrank_pos
  have hmul : Module.finrank F F' * Module.finrank F' L = Module.finrank F L :=
    Module.finrank_mul_finrank F F' L
  have heq_prod :
      Module.finrank F F' * Module.finrank F' L =
        Module.finrank F F' * Module.finrank F K₀ := by
    rw [hmul, hcomp]
  have hrel : Module.finrank F' L = Module.finrank F K₀ :=
    Nat.eq_of_mul_eq_mul_left hpos heq_prod
  refine ⟨hrel, ?_⟩
  omega

/-- Field-tower linear-disjoint avoidance: if $[K_0 : F] \ge 2$ and the composite extension $L$
over $F \subseteq F' \subseteq L$ satisfies $[L : F] = [F' : F] [K_0 : F]$, then
$[L : F'] = [K_0 : F] \ge 2$, so base change to $F'$ avoids collapsing $K_0$. -/
theorem field_avoidance_finrank (F F' K₀ L : Type*) [Field F] [Field F'] [Field K₀] [Field L]
    [Algebra F F'] [Algebra F K₀] [Algebra F L] [Algebra F' L] [IsScalarTower F F' L]
    [Module.Finite F F']
    (hK₀ : 2 ≤ Module.finrank F K₀)
    (hcomp : Module.finrank F L = Module.finrank F F' * Module.finrank F K₀) :
    Module.finrank F' L = Module.finrank F K₀ ∧ 2 ≤ Module.finrank F' L :=
  avoidance_relative_finrank F F' K₀ L hK₀ hcomp

/-- Surjectivity of Galois restriction $\mathrm{Gal}(L / F) \to \mathrm{Gal}(K_0 / F)$ for nested
normal field extensions $F \subseteq K_0 \subseteq L$. -/
theorem galois_restrict_surjective (F K₀ L : Type*) [Field F] [Field K₀] [Field L]
    [Algebra F K₀] [Algebra F L] [Algebra K₀ L] [IsScalarTower F K₀ L]
    [Normal F K₀] [Normal F L] :
    Function.Surjective (AlgEquiv.restrictNormalHom K₀ : (L ≃ₐ[F] L) →* (K₀ ≃ₐ[F] K₀)) := by
  intro σ
  exact AlgEquiv.restrictNormalHom_surjective L σ

/-- Galois cardinality preservation under linear-disjoint base change: when $K_0 / F$ and $L / F'$
are finite Galois extensions in a tower $F \subseteq F' \subseteq L$ with
$[L : F] = [F' : F] [K_0 : F]$ and $[K_0 : F] \ge 2$, the Galois group $\mathrm{Gal}(L / F')$ has
the same cardinality as $\mathrm{Gal}(K_0 / F)$ and satisfies $|\mathrm{Gal}(L / F')| \ge 2$. -/
theorem galois_avoidance_card_eq (F F' K₀ L : Type*) [Field F] [Field F'] [Field K₀] [Field L]
    [Algebra F F'] [Algebra F K₀] [Algebra F L] [Algebra F' L] [IsScalarTower F F' L]
    [FiniteDimensional F F'] [FiniteDimensional F K₀] [FiniteDimensional F' L]
    [IsGalois F K₀] [IsGalois F' L]
    (hK₀ : 2 ≤ Module.finrank F K₀)
    (hcomp : Module.finrank F L = Module.finrank F F' * Module.finrank F K₀) :
    Nat.card (L ≃ₐ[F'] L) = Nat.card (K₀ ≃ₐ[F] K₀) ∧ 2 ≤ Nat.card (L ≃ₐ[F'] L) := by
  have havoid : Module.finrank F' L = Module.finrank F K₀ ∧ 2 ≤ Module.finrank F' L :=
    field_avoidance_finrank F F' K₀ L hK₀ hcomp
  have hcardL : Nat.card (L ≃ₐ[F'] L) = Module.finrank F' L :=
    IsGalois.card_aut_eq_finrank F' L
  have hcardK : Nat.card (K₀ ≃ₐ[F] K₀) = Module.finrank F K₀ :=
    IsGalois.card_aut_eq_finrank F K₀
  refine ⟨?_, ?_⟩
  · rw [hcardL, hcardK, havoid.1]
  · rw [hcardL]
    exact havoid.2

/-- The intersection $\ker r_1 \cap \ker r_2$ of two group homomorphism kernels is normal. -/
theorem ker_inf_normal {G Q₁ Q₂ : Type*} [Group G] [Group Q₁] [Group Q₂]
    (r₁ : G →* Q₁) (r₂ : G →* Q₂) :
    (r₁.ker ⊓ r₂.ker).Normal := by
  have h1 : r₁.ker.Normal := MonoidHom.normal_ker r₁
  have h2 : r₂.ker.Normal := MonoidHom.normal_ker r₂
  exact Subgroup.normal_inf_normal r₁.ker r₂.ker

/-- Subgroup index bound $[G : \ker r_1 \cap \ker r_2] \le [G : \ker r_1] \cdot [G : \ker r_2]$. -/
theorem ker_inf_index_le {G Q₁ Q₂ : Type*} [Group G] [Group Q₁] [Group Q₂]
    (r₁ : G →* Q₁) (r₂ : G →* Q₂) :
    (r₁.ker ⊓ r₂.ker).index ≤ r₁.ker.index * r₂.ker.index :=
  Subgroup.index_inf_le

/-- Finite-target index bound $[G : \ker r_1 \cap \ker r_2] \le |Q_1| \cdot |Q_2|$ for group
homomorphisms into finite groups $Q_1$ and $Q_2$. -/
theorem ker_inf_index_le_natCard {G Q₁ Q₂ : Type*} [Group G] [Group Q₁] [Group Q₂]
    [Finite Q₁] [Finite Q₂] (r₁ : G →* Q₁) (r₂ : G →* Q₂) :
    (r₁.ker ⊓ r₂.ker).index ≤ Nat.card Q₁ * Nat.card Q₂ := by
  have hle : (r₁.ker ⊓ r₂.ker).index ≤ r₁.ker.index * r₂.ker.index :=
    Subgroup.index_inf_le
  have h1 : r₁.ker.index ≤ Nat.card Q₁ := by
    rw [Subgroup.index_ker]
    exact Subgroup.card_le_card_group r₁.range
  have h2 : r₂.ker.index ≤ Nat.card Q₂ := by
    rw [Subgroup.index_ker]
    exact Subgroup.card_le_card_group r₂.range
  exact le_trans hle (Nat.mul_le_mul h1 h2)

end NumberFieldTowers

section DworkHypersurfacePencil

/-- Concrete homogeneous degree-$n$ Dwork polynomial
$F_t(x_0, \dots, x_{n-1}) = \sum_{i=0}^{n-1} x_i^n - n t \prod_{i=0}^{n-1} x_i$. -/
def dworkPoly {R : Type*} [CommRing R] (n : ℕ) (t : R) (x : Fin n → R) : R :=
  (∑ i : Fin n, x i ^ n) - (n : R) * t * ∏ i : Fin n, x i

/-- Concrete formal $j$-th partial derivative of the Dwork polynomial:
$\partial_j F_t(x) = n x_j^{n-1} - n t \prod_{i \neq j} x_i$. -/
def dworkPartial {R : Type*} [CommRing R] (n : ℕ) (t : R) (j : Fin n) (x : Fin n → R) : R :=
  (n : R) * x j ^ (n - 1) - (n : R) * t * ∏ i ∈ Finset.univ.erase j, x i

/-- At the zero coordinate vector, `dworkPoly n t 0 = 0` for every $n \ge 1$. -/
@[scoped simp]
theorem dworkPoly_zero_vec {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (t : R) :
    dworkPoly n t (0 : Fin n → R) = 0 := by
  have hne : n ≠ 0 := by omega
  simp [dworkPoly, zero_pow hne]

/-- At the zero coordinate vector, `dworkPartial n t j 0 = 0` for every $n \ge 2$. -/
@[scoped simp]
theorem dworkPartial_zero_vec {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (t : R)
    (j : Fin n) :
    dworkPartial n t j (0 : Fin n → R) = 0 := by
  have hsub_ne : n - 1 ≠ 0 := by omega
  have hcard : 0 < (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    omega
  rcases Finset.card_pos.mp hcard with ⟨k, hk⟩
  have hprod : (∏ i ∈ Finset.univ.erase j, (0 : Fin n → R) i) = 0 :=
    Finset.prod_eq_zero hk rfl
  unfold dworkPartial
  rw [hprod]
  simp [zero_pow hsub_ne]

/-- Homogeneous degree-$n$ scaling of the Dwork polynomial:
$F_t(c \cdot x) = c^n F_t(x)$. -/
theorem dworkPoly_smul {R : Type*} [CommRing R] (n : ℕ) (t c : R) (x : Fin n → R) :
    dworkPoly n t (c • x) = c ^ n * dworkPoly n t x := by
  unfold dworkPoly
  have hsum : (∑ i : Fin n, (c * x i) ^ n) = c ^ n * ∑ i : Fin n, x i ^ n := by
    calc
      (∑ i : Fin n, (c * x i) ^ n) = ∑ i : Fin n, c ^ n * x i ^ n := by
        refine Finset.sum_congr rfl ?_
        intro i _
        exact mul_pow c (x i) n
      _ = c ^ n * ∑ i : Fin n, x i ^ n := (Finset.mul_sum Finset.univ _ (c ^ n)).symm
  have hprod : (∏ i : Fin n, (c * x i)) = c ^ n * ∏ i : Fin n, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsum, hprod]
  ring

/-- Homogeneous degree-$(n - 1)$ scaling of the Dwork formal partial derivatives for $1 \le n$:
$\partial_j F_t(c \cdot x) = c^{n-1} \partial_j F_t(x)$. -/
theorem dworkPartial_smul {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (t c : R)
    (j : Fin n) (x : Fin n → R) :
    dworkPartial n t j (c • x) = c ^ (n - 1) * dworkPartial n t j x := by
  unfold dworkPartial
  have hcard_add : (Finset.univ.erase j).card + 1 = n := by
    rw [Finset.card_erase_add_one (Finset.mem_univ j), Finset.card_fin]
  have hn_restore : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hcard : (Finset.univ.erase j).card = n - 1 := by omega
  have hprod :
      (∏ i ∈ Finset.univ.erase j, (c * x i)) =
        c ^ (n - 1) * ∏ i ∈ Finset.univ.erase j, x i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_pow, hprod]
  ring

/-- Coordinate-weighted partial derivative identity: for $1 \le n$,
$x_j \partial_j F_t(x) = n (x_j^n - t \prod_{i=0}^{n-1} x_i)$. -/
theorem mul_dworkPartial_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (t : R)
    (j : Fin n) (x : Fin n → R) :
    x j * dworkPartial n t j x = (n : R) * (x j ^ n - t * ∏ i : Fin n, x i) := by
  unfold dworkPartial
  have hpow : x j * x j ^ (n - 1) = x j ^ n := by
    calc
      x j * x j ^ (n - 1) = x j ^ 1 * x j ^ (n - 1) := by rw [pow_one]
      _ = x j ^ (1 + (n - 1)) := (pow_add (x j) 1 (n - 1)).symm
      _ = x j ^ n := by rw [Nat.add_sub_of_le hn]
  have hprod : x j * (∏ i ∈ Finset.univ.erase j, x i) = ∏ i : Fin n, x i :=
    Finset.mul_prod_erase Finset.univ x (Finset.mem_univ j)
  calc
    x j * ((n : R) * x j ^ (n - 1) - (n : R) * t * ∏ i ∈ Finset.univ.erase j, x i)
        = (n : R) * (x j * x j ^ (n - 1)) -
            (n : R) * t * (x j * ∏ i ∈ Finset.univ.erase j, x i) := by ring
    _ = (n : R) * x j ^ n - (n : R) * t * ∏ i : Fin n, x i := by rw [hpow, hprod]
    _ = (n : R) * (x j ^ n - t * ∏ i : Fin n, x i) := by ring

/-- Euler's homogeneous polynomial identity for the Dwork pencil ($1 \le n$):
$\sum_{j=0}^{n-1} x_j \partial_j F_t(x) = n F_t(x)$. -/
theorem dworkEuler_identity {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (t : R)
    (x : Fin n → R) :
    (∑ j : Fin n, x j * dworkPartial n t j x) = (n : R) * dworkPoly n t x := by
  have hterm :
      (∑ j : Fin n, x j * dworkPartial n t j x) =
        ∑ j : Fin n, (n : R) * (x j ^ n - t * ∏ i : Fin n, x i) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    exact mul_dworkPartial_eq hn t j x
  rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  unfold dworkPoly
  ring

/-- Full coordinate-permutation symmetry $S_n$ of the Dwork polynomial:
$F_t(x \circ \sigma) = F_t(x)$ for every $\sigma \in \mathrm{Perm}(\mathrm{Fin}\,n)$. -/
theorem dworkPoly_perm {R : Type*} [CommRing R] (n : ℕ) (t : R) (σ : Equiv.Perm (Fin n))
    (x : Fin n → R) :
    dworkPoly n t (x ∘ σ) = dworkPoly n t x := by
  unfold dworkPoly
  have hsum : (∑ i : Fin n, (x (σ i)) ^ n) = ∑ i : Fin n, x i ^ n :=
    Equiv.sum_comp σ (fun i ↦ x i ^ n)
  have hprod : (∏ i : Fin n, x (σ i)) = ∏ i : Fin n, x i :=
    Equiv.prod_comp σ x
  simp only [Function.comp_apply]
  rw [hsum, hprod]

/-- Predicate characterizing diagonal $n$-th-root-of-unity Dwork symmetries
$\zeta = (\zeta_0, \dots, \zeta_{n-1})$ with $\zeta_i^n = 1$ for all $i$ and
$\prod_{i=0}^{n-1} \zeta_i = 1$. -/
def IsDiagonalDworkSymmetry {n : ℕ} {R : Type*} [CommRing R] (ζ : Fin n → R) : Prop :=
  (∀ i : Fin n, ζ i ^ n = 1) ∧ (∏ i : Fin n, ζ i) = 1

/-- The trivial all-ones tuple satisfies `IsDiagonalDworkSymmetry` in every commutative ring. -/
theorem isDiagonalDworkSymmetry_ones (n : ℕ) (R : Type*) [CommRing R] :
    IsDiagonalDworkSymmetry (fun _ : Fin n ↦ (1 : R)) := by
  refine ⟨?_, Finset.prod_const_one⟩
  intro _
  exact one_pow n

/-- Diagonal root-of-unity invariance of the Dwork polynomial: whenever $\zeta_i^n = 1$ for all $i$
and $\prod_i \zeta_i = 1$, scaling $x_i \mapsto \zeta_i x_i$ preserves $F_t$. -/
theorem dworkPoly_diag_mul {R : Type*} [CommRing R] {n : ℕ} (t : R) {ζ : Fin n → R}
    (hζ_pow : ∀ i : Fin n, ζ i ^ n = 1) (hζ_prod : (∏ i : Fin n, ζ i) = 1) (x : Fin n → R) :
    dworkPoly n t (fun i ↦ ζ i * x i) = dworkPoly n t x := by
  unfold dworkPoly
  have hsum : (∑ i : Fin n, (ζ i * x i) ^ n) = ∑ i : Fin n, x i ^ n := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [mul_pow, hζ_pow i, one_mul]
  have hprod : (∏ i : Fin n, (ζ i * x i)) = ∏ i : Fin n, x i := by
    rw [Finset.prod_mul_distrib, hζ_prod, one_mul]
  rw [hsum, hprod]

/-- Concrete subgroup $\{\zeta \in (R^\times)^n \mid (\forall i,\, \zeta_i^n = 1) \land
\prod_i \zeta_i = 1\} \le (\mathrm{Fin}\,n \to R^\times)$ of diagonal Dwork symmetries. -/
def dworkDiagSubgroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (Fin n → Rˣ) where
  carrier := {ζ : Fin n → Rˣ | (∀ i : Fin n, (ζ i : R) ^ n = 1) ∧ (∏ i : Fin n, (ζ i : R)) = 1}
  one_mem' := by
    refine ⟨?_, ?_⟩
    · intro _
      simp
    · simp
  mul_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · intro i
      change ((a i : R) * (b i : R)) ^ n = 1
      rw [mul_pow, ha.1 i, hb.1 i, mul_one]
    · change (∏ i : Fin n, ((a i : R) * (b i : R))) = 1
      rw [Finset.prod_mul_distrib, ha.2, hb.2, mul_one]
  inv_mem' := by
    intro a ha
    refine ⟨?_, ?_⟩
    · intro i
      have hmul : (a i : R) * (((a i)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv (a i)
      have hpow : ((a i : R) * (((a i)⁻¹ : Rˣ) : R)) ^ n = 1 := by
        rw [hmul, one_pow]
      rw [mul_pow, ha.1 i, one_mul] at hpow
      exact hpow
    · have hprod_one : (∏ i : Fin n, ((a i : R) * (((a i)⁻¹ : Rˣ) : R))) = 1 := by
        refine Finset.prod_eq_one ?_
        intro i _
        exact Units.mul_inv (a i)
      rw [Finset.prod_mul_distrib, ha.2, one_mul] at hprod_one
      exact hprod_one

/-- Simp characterization of membership in `dworkDiagSubgroup n R`. -/
@[scoped simp]
theorem mem_dworkDiagSubgroup_iff {n : ℕ} {R : Type*} [CommRing R] {ζ : Fin n → Rˣ} :
    ζ ∈ dworkDiagSubgroup n R ↔
      (∀ i : Fin n, (ζ i : R) ^ n = 1) ∧ (∏ i : Fin n, (ζ i : R)) = 1 :=
  Iff.rfl

/-- Every element of `dworkDiagSubgroup n R` preserves `dworkPoly n t` by coordinatewise action. -/
theorem dworkPoly_subgroup_action {R : Type*} [CommRing R] {n : ℕ} (t : R)
    {ζ : Fin n → Rˣ} (hζ : ζ ∈ dworkDiagSubgroup n R) (x : Fin n → R) :
    dworkPoly n t (fun i ↦ (ζ i : R) * x i) = dworkPoly n t x :=
  dworkPoly_diag_mul t hζ.1 hζ.2 x

/-- Universal double sign-flip element $(-1, -1, 1, 1) \in \mathrm{dworkDiagSubgroup}\,4\,R$. -/
theorem negPair_mem_dworkDiagSubgroup (R : Type*) [CommRing R] :
    ![(-1 : Rˣ), -1, 1, 1] ∈ dworkDiagSubgroup 4 R := by
  rw [mem_dworkDiagSubgroup_iff]
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · rw [Fin.prod_univ_four]
    norm_num

/-- Critical-point monomial balance: if $1 \le n$, $n \in R^\times$, and $\partial_j F_t(x) = 0$
for all $j$, then $x_j^n = t \prod_{i=0}^{n-1} x_i$ for every coordinate $j$. -/
theorem dworkCritical_pow_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (hn_unit : IsUnit (n : R)) {t : R} {x : Fin n → R}
    (hcrit : ∀ j : Fin n, dworkPartial n t j x = 0) (j : Fin n) :
    x j ^ n = t * ∏ i : Fin n, x i := by
  have hmul : x j * dworkPartial n t j x = (n : R) * (x j ^ n - t * ∏ i : Fin n, x i) :=
    mul_dworkPartial_eq hn t j x
  rw [hcrit j, mul_zero] at hmul
  have hsub : x j ^ n - t * ∏ i : Fin n, x i = 0 :=
    hn_unit.mul_right_eq_zero.mp hmul.symm
  exact sub_eq_zero.mp hsub

/-- Critical-point product fixed-point equation: if $1 \le n$, $n \in R^\times$, and
$\partial_j F_t(x) = 0$ for all $j$, then $(\prod_i x_i)^n = t^n (\prod_i x_i)^n$. -/
theorem dworkCritical_prod_pow_eq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (hn_unit : IsUnit (n : R)) {t : R} {x : Fin n → R}
    (hcrit : ∀ j : Fin n, dworkPartial n t j x = 0) :
    (∏ i : Fin n, x i) ^ n = t ^ n * (∏ i : Fin n, x i) ^ n := by
  calc
    (∏ i : Fin n, x i) ^ n = ∏ j : Fin n, x j ^ n := (Finset.prod_pow Finset.univ n x).symm
    _ = ∏ _j : Fin n, (t * ∏ i : Fin n, x i) := by
      refine Finset.prod_congr rfl ?_
      intro j _
      exact dworkCritical_pow_eq hn hn_unit hcrit j
    _ = (t * ∏ i : Fin n, x i) ^ n := by
      rw [Finset.prod_const, Finset.card_fin]
    _ = t ^ n * (∏ i : Fin n, x i) ^ n := mul_pow t (∏ i : Fin n, x i) n

/-- Jacobian smoothness criterion for the degree-$n$ Dwork hypersurface away from $n = 0$ and
$t^n = 1$: over an integral domain $R$, if $1 \le n$, $n \in R^\times$, and $1 - t^n \in R^\times$,
any solution $x \in R^n$ to $\forall j,\, \partial_j F_t(x) = 0$ satisfies $\prod_i x_i = 0$ and
$x = 0$ (no non-zero projective singular points). -/
theorem dwork_jacobian_smooth {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 1 ≤ n)
    (hn_unit : IsUnit (n : R)) {t : R} (ht_unit : IsUnit (1 - t ^ n)) {x : Fin n → R}
    (hcrit : ∀ j : Fin n, dworkPartial n t j x = 0) :
    (∏ i : Fin n, x i) = 0 ∧ x = 0 := by
  have hprod_pow : (∏ i : Fin n, x i) ^ n = t ^ n * (∏ i : Fin n, x i) ^ n :=
    dworkCritical_prod_pow_eq hn hn_unit hcrit
  have hfactor : (1 - t ^ n) * (∏ i : Fin n, x i) ^ n = 0 := by
    calc
      (1 - t ^ n) * (∏ i : Fin n, x i) ^ n
          = (∏ i : Fin n, x i) ^ n - t ^ n * (∏ i : Fin n, x i) ^ n := by ring
      _ = 0 := sub_eq_zero.mpr hprod_pow
  have hpow_zero : (∏ i : Fin n, x i) ^ n = 0 :=
    ht_unit.mul_right_eq_zero.mp hfactor
  have hprod_zero : (∏ i : Fin n, x i) = 0 := eq_zero_of_pow_eq_zero hpow_zero
  refine ⟨hprod_zero, ?_⟩
  funext j
  have hxj_pow : x j ^ n = 0 := by
    rw [dworkCritical_pow_eq hn hn_unit hcrit j, hprod_zero, mul_zero]
  exact eq_zero_of_pow_eq_zero hxj_pow

/-- At $t = 1$, the all-ones vector $(1, \dots, 1)$ lies on the Dwork hypersurface $F_1(x) = 0$. -/
@[scoped simp]
theorem dworkPoly_one_ones {R : Type*} [CommRing R] (n : ℕ) :
    dworkPoly n (1 : R) (fun _ ↦ (1 : R)) = 0 := by
  unfold dworkPoly
  simp

/-- At $t = 1$, every formal partial derivative $\partial_j F_1$ vanishes at $(1, \dots, 1)$. -/
@[scoped simp]
theorem dworkPartial_one_ones {R : Type*} [CommRing R] (n : ℕ) (j : Fin n) :
    dworkPartial n (1 : R) j (fun _ ↦ (1 : R)) = 0 := by
  unfold dworkPartial
  simp

/-- Singular fiber at $t = 1$: over any nontrivial commutative ring $R$ with $1 \le n$, the
diagonal point $(1, \dots, 1)$ is non-zero and simultaneously annihilates $F_1$ and all formal
partial derivatives $\partial_j F_1$. -/
theorem dwork_singular_fiber_one {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    (fun _ : Fin n ↦ (1 : R)) ≠ 0 ∧
      dworkPoly n (1 : R) (fun _ ↦ (1 : R)) = 0 ∧
      ∀ j : Fin n, dworkPartial n (1 : R) j (fun _ ↦ (1 : R)) = 0 := by
  refine ⟨?_, dworkPoly_one_ones n, dworkPartial_one_ones n⟩
  intro hzero
  have hone_eq : (1 : R) = 0 := congr_fun hzero ⟨0, hn⟩
  exact one_ne_zero hone_eq

/-- Pure-data degree-$n$ Dwork pencil member equipped with deformation parameter `param` and
diagonal coordinate twist `twist`. -/
structure DworkPencil (n : ℕ) (R : Type*) where
  /-- Deformation parameter $t \in R$ of the Dwork fiber. -/
  param : R
  /-- Coordinatewise diagonal twist vector $\zeta \in R^n$. -/
  twist : Fin n → R

/-- Evaluates a twisted `DworkPencil` member at homogeneous coordinates $x \in R^n$. -/
def evalDworkPencil {n : ℕ} {R : Type*} [CommRing R] (P : DworkPencil n R)
    (x : Fin n → R) : R :=
  dworkPoly n P.param (fun i ↦ P.twist i * x i)

/-- Companion smoothness and diagonal-symmetry admissibility predicate for `DworkPencil n R`. -/
def IsSmoothDworkPencil {n : ℕ} {R : Type*} [CommRing R] (P : DworkPencil n R) : Prop :=
  IsUnit (n : R) ∧ IsUnit (1 - P.param ^ n) ∧ IsDiagonalDworkSymmetry P.twist

/-- For any `IsSmoothDworkPencil` member, the diagonal twist preserves `dworkPoly` identically. -/
theorem evalDworkPencil_eq_dworkPoly {n : ℕ} {R : Type*} [CommRing R]
    {P : DworkPencil n R} (hP : IsSmoothDworkPencil P) (x : Fin n → R) :
    evalDworkPencil P x = dworkPoly n P.param x :=
  dworkPoly_diag_mul P.param hP.2.2.1 hP.2.2.2 x

/-- Every smooth `DworkPencil` over an integral domain ($1 \le n$) has no non-zero critical points
for its underlying Dwork polynomial. -/
theorem smoothDworkPencil_critical_zero {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (hn : 1 ≤ n) {P : DworkPencil n R} (hP : IsSmoothDworkPencil P) {x : Fin n → R}
    (hcrit : ∀ j : Fin n, dworkPartial n P.param j x = 0) :
    x = 0 :=
  (dwork_jacobian_smooth hn hP.1 hP.2.1 hcrit).2

end DworkHypersurfacePencil

section SymplecticMultiplierAndResidual

/-- Concrete matrix similitude relation $g^{\mathsf T} J g = \mu J$ with multiplier $\mu \in R$
with respect to a bilinear pairing matrix $J \in M_n(R)$. -/
def PreservesSimilitude {n : ℕ} {R : Type*} [CommRing R]
    (J g : Matrix (Fin n) (Fin n) R) (μ : R) : Prop :=
  g.transpose * J * g = μ • J

/-- The identity matrix preserves any pairing matrix $J$ with similitude multiplier $\mu = 1$. -/
theorem preservesSimilitude_one {n : ℕ} {R : Type*} [CommRing R]
    (J : Matrix (Fin n) (Fin n) R) :
    PreservesSimilitude J 1 1 := by
  unfold PreservesSimilitude
  rw [Matrix.transpose_one, one_mul, mul_one, one_smul]

/-- Multiplicativity of matrix similitudes: if $g_1$ has multiplier $\mu_1$ and $g_2$ has
multiplier $\mu_2$, then $g_1 g_2$ has multiplier $\mu_1 \mu_2$. -/
theorem preservesSimilitude_mul {n : ℕ} {R : Type*} [CommRing R]
    {J g₁ g₂ : Matrix (Fin n) (Fin n) R} {μ₁ μ₂ : R}
    (h₁ : PreservesSimilitude J g₁ μ₁) (h₂ : PreservesSimilitude J g₂ μ₂) :
    PreservesSimilitude J (g₁ * g₂) (μ₁ * μ₂) := by
  unfold PreservesSimilitude at h₁ h₂ ⊢
  calc
    (g₁ * g₂).transpose * J * (g₁ * g₂)
        = g₂.transpose * g₁.transpose * J * (g₁ * g₂) := by rw [Matrix.transpose_mul]
    _ = g₂.transpose * (g₁.transpose * J * g₁) * g₂ := by simp [Matrix.mul_assoc]
    _ = g₂.transpose * (μ₁ • J) * g₂ := by rw [h₁]
    _ = μ₁ • (g₂.transpose * J * g₂) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = μ₁ • (μ₂ • J) := by rw [h₂]
    _ = (μ₁ * μ₂) • J := smul_smul μ₁ μ₂ J

/-- Inversion law for invertible matrix similitudes: if $g \in M_n(R)^\times$ preserves $J$ with
unit multiplier $\mu \in R^\times$, then $g^{-1}$ preserves $J$ with multiplier $\mu^{-1}$. -/
theorem preservesSimilitude_inv {n : ℕ} {R : Type*} [CommRing R]
    {J : Matrix (Fin n) (Fin n) R} (g : (Matrix (Fin n) (Fin n) R)ˣ) (μ : Rˣ)
    (hg : PreservesSimilitude J (g : Matrix (Fin n) (Fin n) R) (μ : R)) :
    PreservesSimilitude J (↑g⁻¹ : Matrix (Fin n) (Fin n) R) (↑μ⁻¹ : R) := by
  unfold PreservesSimilitude at hg ⊢
  let A : Matrix (Fin n) (Fin n) R := g
  let B : Matrix (Fin n) (Fin n) R := ↑g⁻¹
  have hAB : A * B = 1 := Units.mul_inv g
  have hBA_tr : B.transpose * A.transpose = 1 := by
    rw [← Matrix.transpose_mul, hAB, Matrix.transpose_one]
  have hJ_eq : J = (μ : R) • (B.transpose * J * B) := by
    calc
      J = 1 * J * 1 := by rw [one_mul, mul_one]
      _ = (B.transpose * A.transpose) * J * (A * B) := by rw [hBA_tr, hAB]
      _ = B.transpose * (A.transpose * J * A) * B := by simp [Matrix.mul_assoc]
      _ = B.transpose * ((μ : R) • J) * B := by rw [hg]
      _ = (μ : R) • (B.transpose * J * B) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
  calc
    B.transpose * J * B = (1 : R) • (B.transpose * J * B) := (one_smul R _).symm
    _ = ((↑μ⁻¹ : R) * (μ : R)) • (B.transpose * J * B) := by rw [Units.inv_mul]
    _ = (↑μ⁻¹ : R) • ((μ : R) • (B.transpose * J * B)) := (smul_smul _ _ _).symm
    _ = (↑μ⁻¹ : R) • J := by rw [← hJ_eq]

/-- Uniqueness of the similitude multiplier for a nondegenerate pairing $J$ ($\det J \in R^\times$)
in positive dimension $n \ge 1$. -/
theorem preservesSimilitude_unique_mult {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    {J g : Matrix (Fin n) (Fin n) R} (hJ : IsUnit J.det) {μ₁ μ₂ : R}
    (h₁ : PreservesSimilitude J g μ₁) (h₂ : PreservesSimilitude J g μ₂) :
    μ₁ = μ₂ := by
  have hsmul : μ₁ • J = μ₂ • J := by
    rw [← h₁, ← h₂]
  have hmul : (μ₁ • J) * J⁻¹ = (μ₂ • J) * J⁻¹ := congr_arg (· * J⁻¹) hsmul
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_nonsing_inv J hJ] at hmul
  let i₀ : Fin n := ⟨0, hn⟩
  have hentry : (μ₁ • (1 : Matrix (Fin n) (Fin n) R)) i₀ i₀ =
      (μ₂ • (1 : Matrix (Fin n) (Fin n) R)) i₀ i₀ :=
    congr_fun (congr_fun hmul i₀) i₀
  simpa using hentry

/-- Determinant square law for similitudes of a nondegenerate bilinear form over an integral
domain: $(\det g)^2 = \mu^n$. -/
theorem preservesSimilitude_det_sq {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {J g : Matrix (Fin n) (Fin n) R} {μ : R} (hJ : IsUnit J.det)
    (hg : PreservesSimilitude J g μ) :
    g.det ^ 2 = μ ^ n := by
  have hdet : (g.transpose * J * g).det = (μ • J).det := congr_arg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  rw [Matrix.det_smul, Fintype.card_fin] at hdet
  have hmul : g.det ^ 2 * J.det = μ ^ n * J.det := by
    calc
      g.det ^ 2 * J.det = g.det * J.det * g.det := by ring
      _ = μ ^ n * J.det := hdet
  exact mul_right_cancel₀ hJ.ne_zero hmul

/-- Standard $2 \times 2$ alternating symplectic pairing matrix
$J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def stdSymplecticTwo (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Determinant of the standard $2 \times 2$ symplectic matrix `stdSymplecticTwo R` equals $1$. -/
@[scoped simp]
theorem det_stdSymplecticTwo (R : Type*) [CommRing R] :
    (stdSymplecticTwo R).det = 1 := by
  unfold stdSymplecticTwo
  rw [Matrix.det_fin_two_of]
  ring

/-- The standard $2 \times 2$ symplectic matrix is nondegenerate (`IsUnit det`). -/
theorem isUnit_det_stdSymplecticTwo (R : Type*) [CommRing R] :
    IsUnit (stdSymplecticTwo R).det := by
  rw [det_stdSymplecticTwo]
  exact isUnit_one

/-- Every $2 \times 2$ matrix $g \in M_2(R)$ preserves `stdSymplecticTwo R` with multiplier
$\mu = \det g$ ($\mathrm{GL}_2 = \mathrm{GSp}_2$). -/
theorem preservesSimilitude_stdSymplecticTwo {R : Type*} [CommRing R]
    (g : Matrix (Fin 2) (Fin 2) R) :
    PreservesSimilitude (stdSymplecticTwo R) g g.det := by
  unfold PreservesSimilitude stdSymplecticTwo
  ext i j
  fin_cases i
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
      ring
  · fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
      ring

/-- Standard $4 \times 4$ Darboux block-symplectic matrix $J_4 = J_2 \oplus J_2$. -/
def stdSymplecticFour (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]

/-- Determinant of the standard $4 \times 4$ symplectic matrix `stdSymplecticFour R` equals $1$. -/
@[scoped simp]
theorem det_stdSymplecticFour (R : Type*) [CommRing R] :
    (stdSymplecticFour R).det = 1 := by
  unfold stdSymplecticFour
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]

/-- The standard $4 \times 4$ symplectic matrix is nondegenerate (`IsUnit det`). -/
theorem isUnit_det_stdSymplecticFour (R : Type*) [CommRing R] :
    IsUnit (stdSymplecticFour R).det := by
  rw [det_stdSymplecticFour]
  exact isUnit_one

/-- Pure-data matrix-and-multiplier pair $(g, \mu) \in M_n(R) \times R$. -/
structure SimilitudePair (n : ℕ) (R : Type*) where
  /-- Underlying $n \times n$ linear operator matrix. -/
  mat : Matrix (Fin n) (Fin n) R
  /-- Associated scalar similitude multiplier. -/
  mult : R

/-- Multiplicative composition of two `SimilitudePair`s. -/
def compSimilitudePair {n : ℕ} {R : Type*} [CommRing R]
    (P Q : SimilitudePair n R) : SimilitudePair n R where
  mat := P.mat * Q.mat
  mult := P.mult * Q.mult

/-- Admissibility predicate asserting that `P : SimilitudePair n R` is a similitude of a
nondegenerate pairing matrix $J$. -/
def IsSimilitudeOf {n : ℕ} {R : Type*} [CommRing R]
    (J : Matrix (Fin n) (Fin n) R) (P : SimilitudePair n R) : Prop :=
  IsUnit J.det ∧ PreservesSimilitude J P.mat P.mult

/-- `compSimilitudePair` preserves `IsSimilitudeOf J`. -/
theorem isSimilitudeOf_comp {n : ℕ} {R : Type*} [CommRing R]
    {J : Matrix (Fin n) (Fin n) R} {P Q : SimilitudePair n R}
    (hP : IsSimilitudeOf J P) (hQ : IsSimilitudeOf J Q) :
    IsSimilitudeOf J (compSimilitudePair P Q) :=
  ⟨hP.1, preservesSimilitude_mul hP.2 hQ.2⟩

/-- Pointwise agreement of two mod-$\ell$ residual representations on a subgroup $H \le G$. -/
def ResidualMatchOn {G : Type*} [Group G] (H : Subgroup G) {n l : ℕ}
    (r₁ r₂ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)) : Prop :=
  ∀ h : G, h ∈ H → r₁ h = r₂ h

/-- Reflexivity of `ResidualMatchOn`. -/
theorem residualMatchOn_refl {G : Type*} [Group G] (H : Subgroup G) {n l : ℕ}
    (r : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)) : ResidualMatchOn H r r :=
  fun _ _ ↦ rfl

/-- Symmetry of `ResidualMatchOn`. -/
theorem residualMatchOn_symm {G : Type*} [Group G] {H : Subgroup G} {n l : ℕ}
    {r₁ r₂ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)}
    (hmatch : ResidualMatchOn H r₁ r₂) : ResidualMatchOn H r₂ r₁ :=
  fun h hh ↦ (hmatch h hh).symm

/-- Transitivity of `ResidualMatchOn`. -/
theorem residualMatchOn_trans {G : Type*} [Group G] {H : Subgroup G} {n l : ℕ}
    {r₁ r₂ r₃ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)}
    (h₁₂ : ResidualMatchOn H r₁ r₂) (h₂₃ : ResidualMatchOn H r₂ r₃) :
    ResidualMatchOn H r₁ r₃ := by
  intro h hh
  rw [h₁₂ h hh, h₂₃ h hh]

/-- Residual matching on $H$ implies equality of matrix traces on $H$. -/
theorem residualMatchOn_trace {G : Type*} [Group G] {H : Subgroup G} {n l : ℕ}
    {r₁ r₂ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)}
    (hmatch : ResidualMatchOn H r₁ r₂) {h : G} (hh : h ∈ H) :
    Matrix.trace (r₁ h : Matrix (Fin n) (Fin n) (ZMod l)) =
      Matrix.trace (r₂ h : Matrix (Fin n) (Fin n) (ZMod l)) := by
  rw [hmatch h hh]

/-- Residual matching on $H$ implies equality of matrix determinants on $H$. -/
theorem residualMatchOn_det {G : Type*} [Group G] {H : Subgroup G} {n l : ℕ}
    {r₁ r₂ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)}
    (hmatch : ResidualMatchOn H r₁ r₂) {h : G} (hh : h ∈ H) :
    Matrix.det (r₁ h : Matrix (Fin n) (Fin n) (ZMod l)) =
      Matrix.det (r₂ h : Matrix (Fin n) (Fin n) (ZMod l)) := by
  rw [hmatch h hh]

/-- Residual matching on $H$ implies equality of characteristic polynomials on $H$. -/
theorem residualMatchOn_charpoly {G : Type*} [Group G] {H : Subgroup G} {n l : ℕ}
    {r₁ r₂ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)}
    (hmatch : ResidualMatchOn H r₁ r₂) {h : G} (hh : h ∈ H) :
    Matrix.charpoly (r₁ h : Matrix (Fin n) (Fin n) (ZMod l)) =
      Matrix.charpoly (r₂ h : Matrix (Fin n) (Fin n) (ZMod l)) := by
  rw [hmatch h hh]

/-- Simultaneous trivializing subgroup $\ker r_1 \cap \ker r_2 \le G$ of $r_1$ and $r_2$. -/
def residualJointKer {G : Type*} [Group G] {n l : ℕ}
    (r₁ r₂ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)) : Subgroup G :=
  r₁.ker ⊓ r₂.ker

/-- The joint residual kernel `residualJointKer r₁ r₂` is a normal subgroup of $G$. -/
scoped instance instNormalResidualJointKer {G : Type*} [Group G] {n l : ℕ}
    (r₁ r₂ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)) :
    (residualJointKer r₁ r₂).Normal :=
  ker_inf_normal r₁ r₂

/-- Simp characterization of membership in `residualJointKer r₁ r₂`. -/
@[scoped simp]
theorem mem_residualJointKer_iff {G : Type*} [Group G] {n l : ℕ}
    {r₁ r₂ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)} {g : G} :
    g ∈ residualJointKer r₁ r₂ ↔ r₁ g = 1 ∧ r₂ g = 1 :=
  Iff.rfl

/-- Any two mod-$\ell$ representations $r_1, r_2$ agree identically on `residualJointKer r₁ r₂`. -/
theorem residualMatchOn_residualJointKer {G : Type*} [Group G] {n l : ℕ}
    (r₁ r₂ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)) :
    ResidualMatchOn (residualJointKer r₁ r₂) r₁ r₂ := by
  intro g hg
  rw [mem_residualJointKer_iff] at hg
  rw [hg.1, hg.2]

/-- Intersecting $H \trianglelefteq G$ with `residualJointKer r₁ r₂` yields a normal subgroup. -/
theorem normal_inf_residualJointKer {G : Type*} [Group G] (H : Subgroup G) [H.Normal] {n l : ℕ}
    (r₁ r₂ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)) :
    (H ⊓ residualJointKer r₁ r₂).Normal :=
  Subgroup.normal_inf_normal H (residualJointKer r₁ r₂)

/-- Finite index bound $[G : \ker r_1 \cap \ker r_2] \le |\mathrm{GL}_n(\mathbb{F}_\ell)|^2$. -/
theorem residualJointKer_index_le {G : Type*} [Group G] {n l : ℕ} [Fact l.Prime]
    (r₁ r₂ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)) :
    (residualJointKer r₁ r₂).index ≤
      Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod l)) ^ 2 := by
  unfold residualJointKer
  simpa [sq] using ker_inf_index_le_natCard r₁ r₂

/-- When $r_1$ and $r_2$ match on $H \le G$, $H \cap (\ker r_1 \cap \ker r_2) = H \cap \ker r_1$. -/
theorem residualMatchOn_inf_ker_eq {G : Type*} [Group G] {H : Subgroup G} {n l : ℕ}
    {r₁ r₂ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod l)}
    (hmatch : ResidualMatchOn H r₁ r₂) :
    H ⊓ residualJointKer r₁ r₂ = H ⊓ r₁.ker := by
  ext g
  simp only [Subgroup.mem_inf, mem_residualJointKer_iff, MonoidHom.mem_ker]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, ?_⟩⟩
  rw [← hmatch g h.1]
  exact h.2

end SymplecticMultiplierAndResidual

section FontaineLaffailleSplit

/-- Fontaine–Laffaille admissibility predicate for an $n$-tuple of integer Hodge–Tate weights
$w : \mathrm{Fin}\,n \to \mathbb{Z}$ ($1 \le n$) at a rational prime $\ell$: $\ell \ge 3$, $w$ is
strictly increasing, and the total weight span satisfies $w_{n-1} - w_0 \le \ell - 2$. -/
def IsFontaineLaffailleAdmissible {n : ℕ} (hn : 1 ≤ n) (l : ℕ) (w : Fin n → ℤ) : Prop :=
  3 ≤ l ∧ StrictMono w ∧ w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ - w ⟨0, hn⟩ ≤ (l : ℤ) - 2

private theorem strictMono_step_lower {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℤ}
    (hw : StrictMono w) :
    ∀ k : ℕ, (hk : k < n) → (k : ℤ) ≤ w ⟨k, hk⟩ - w ⟨0, hn⟩
  | 0, _ => by simp
  | k + 1, hk => by
    have hk_prev : k < n := Nat.lt_of_succ_lt hk
    have ih : (k : ℤ) ≤ w ⟨k, hk_prev⟩ - w ⟨0, hn⟩ := strictMono_step_lower hn hw k hk_prev
    have hlt : w ⟨k, hk_prev⟩ < w ⟨k + 1, hk⟩ := hw (Nat.lt_succ_self k)
    omega

/-- Any strictly increasing integer weight tuple $w : \mathrm{Fin}\,n \to \mathbb{Z}$ ($1 \le n$)
has span $w_{n-1} - w_0 \ge n - 1$. -/
theorem strictMono_span_ge_pred {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℤ} (hw : StrictMono w) :
    (n : ℤ) - 1 ≤ w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ - w ⟨0, hn⟩ := by
  have hstep : ((n - 1 : ℕ) : ℤ) ≤ w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ - w ⟨0, hn⟩ :=
    strictMono_step_lower hn hw (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)
  omega

/-- Automatic rank bound $n + 1 \le \ell$ (equivalently $n \le \ell - 1$) for any
Fontaine–Laffaille admissible $n$-dimensional weight tuple at $\ell$. -/
theorem admissible_rank_le_prime_sub_one {n : ℕ} (hn : 1 ≤ n) {l : ℕ} {w : Fin n → ℤ}
    (hadm : IsFontaineLaffailleAdmissible hn l w) :
    n + 1 ≤ l := by
  have hlow : (n : ℤ) - 1 ≤ w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ - w ⟨0, hn⟩ :=
    strictMono_span_ge_pred hn hadm.2.1
  have hhigh : w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ - w ⟨0, hn⟩ ≤ (l : ℤ) - 2 := hadm.2.2
  omega

/-- Pure-data local inertial Hodge–Tate configuration above a rational prime `prime` with local
ramification index `ramIdx` and integer weight vector `weights`. -/
structure InertialHodgeWeights (n : ℕ) where
  /-- Underlying residue characteristic $\ell$. -/
  prime : ℕ
  /-- Local inertial ramification index $e(w \mid v)$. -/
  ramIdx : ℕ
  /-- Ordered integer Hodge–Tate weights. -/
  weights : Fin n → ℤ

/-- Base-change scaling of local inertial Hodge–Tate data under an extension of relative
ramification index $e$. -/
def scaleHodgeWeights {n : ℕ} (e : ℕ) (W : InertialHodgeWeights n) : InertialHodgeWeights n where
  prime := W.prime
  ramIdx := e * W.ramIdx
  weights := fun i ↦ (e : ℤ) * W.weights i

/-- Unramified ($e = 1$) base change acts as the identity on `InertialHodgeWeights`. -/
@[scoped simp]
theorem scaleHodgeWeights_one {n : ℕ} (W : InertialHodgeWeights n) :
    scaleHodgeWeights 1 W = W := by
  cases W
  simp [scaleHodgeWeights]

/-- Associativity of inertial base-change scaling in towers of ramification indices $e_1, e_2$. -/
theorem scaleHodgeWeights_mul {n : ℕ} (e₁ e₂ : ℕ) (W : InertialHodgeWeights n) :
    scaleHodgeWeights (e₁ * e₂) W = scaleHodgeWeights e₁ (scaleHodgeWeights e₂ W) := by
  cases W
  simp [scaleHodgeWeights, mul_assoc]

/-- Companion predicate asserting that `W : InertialHodgeWeights n` is unramified (`ramIdx = 1`)
and Fontaine–Laffaille admissible at `W.prime`. -/
def IsUnramifiedFL {n : ℕ} (hn : 1 ≤ n) (W : InertialHodgeWeights n) : Prop :=
  W.ramIdx = 1 ∧ IsFontaineLaffailleAdmissible hn W.prime W.weights

/-- Split/unramified base change ($e = 1$) preserves `IsUnramifiedFL` identically. -/
theorem unramifiedFL_scale_one {n : ℕ} (hn : 1 ≤ n) {W : InertialHodgeWeights n}
    (hW : IsUnramifiedFL hn W) :
    IsUnramifiedFL hn (scaleHodgeWeights 1 W) := by
  rwa [scaleHodgeWeights_one]

/-- Pure-data global-to-local Moret-Bailly split extension tower over a place index type `S`. -/
structure GaloisSplitTower (S : Type*) (n : ℕ) where
  /-- Degree $[F' : F]$ of the auxiliary base-change extension. -/
  baseDeg : ℕ
  /-- Degree $[K_0 : F]$ of the finite extension to be avoided. -/
  avoidDeg : ℕ
  /-- Composite degree $[F' K_0 : F]$. -/
  compDeg : ℕ
  /-- Local ramification index $e(w \mid v)$ at each tracked place $v \in S$. -/
  ramAt : S → ℕ
  /-- Local Hodge–Tate inertial configuration at primes above $\ell$. -/
  localWeights : InertialHodgeWeights n

/-- Linear-disjointness degree condition $[F' K_0 : F] = [F' : F] [K_0 : F]$ with $[F' : F] \ge 1$
and $[K_0 : F] \ge 2$. -/
def IsLinearDisjointDeg {S : Type*} {n : ℕ} (T : GaloisSplitTower S n) : Prop :=
  1 ≤ T.baseDeg ∧ 2 ≤ T.avoidDeg ∧ T.compDeg = T.baseDeg * T.avoidDeg

/-- Complete-splitting / unramified condition $e(w \mid v) = 1$ across a finite set of places
`places : Finset S`. -/
def IsSplitOnPlaces {S : Type*} {n : ℕ} (places : Finset S) (T : GaloisSplitTower S n) : Prop :=
  ∀ v ∈ places, T.ramAt v = 1

/-- Full Moret-Bailly split-extension admissibility combining linear-disjoint avoidance, splitness
on `places`, and unramified Fontaine–Laffaille admissibility above $\ell \ge 3$. -/
def IsMoretBaillyCompatible {S : Type*} {n : ℕ} (hn : 1 ≤ n) (places : Finset S)
    (T : GaloisSplitTower S n) : Prop :=
  IsLinearDisjointDeg T ∧ IsSplitOnPlaces places T ∧ IsUnramifiedFL hn T.localWeights

/-- Moret-Bailly potential-modularity base-change synthesis: when a field tower
$F \subseteq F' \subseteq L$ realizes a `GaloisSplitTower` compatible with `places` at a prime
$\ell = T.\mathrm{localWeights}.\mathrm{prime}$ and two mod-$\ell$ Galois representations
$r_1, r_2$ match on $H \le G$, $L / F'$ retains degree $\ge 2$, $r_1$ and $r_2$ share
characteristic polynomials on $H$, local Fontaine–Laffaille admissibility holds across `places`,
and the joint trivializing kernel has index at most $|\mathrm{GL}_n(\mathbb{F}_\ell)|^2$. -/
theorem moretBailly_split_synthesis (F F' K₀ L : Type*) [Field F] [Field F'] [Field K₀] [Field L]
    [Algebra F F'] [Algebra F K₀] [Algebra F L] [Algebra F' L] [IsScalarTower F F' L]
    [Module.Finite F F']
    {G S : Type*} [Group G] (H : Subgroup G) {n : ℕ} (hn : 1 ≤ n)
    (places : Finset S) (T : GaloisSplitTower S n) [Fact T.localWeights.prime.Prime]
    (r₁ r₂ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod T.localWeights.prime))
    (hbase : T.baseDeg = Module.finrank F F') (havoid : T.avoidDeg = Module.finrank F K₀)
    (hcomp : T.compDeg = Module.finrank F L) (hMB : IsMoretBaillyCompatible hn places T)
    (hmatch : ResidualMatchOn H r₁ r₂) :
    2 ≤ Module.finrank F' L ∧
      (∀ h ∈ H,
        Matrix.charpoly (r₁ h : Matrix (Fin n) (Fin n) (ZMod T.localWeights.prime)) =
          Matrix.charpoly (r₂ h : Matrix (Fin n) (Fin n) (ZMod T.localWeights.prime))) ∧
      (∀ v ∈ places, IsUnramifiedFL hn (scaleHodgeWeights (T.ramAt v) T.localWeights)) ∧
      (residualJointKer r₁ r₂).index ≤
        Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod T.localWeights.prime)) ^ 2 := by
  have hK₀_ge : 2 ≤ Module.finrank F K₀ := havoid ▸ hMB.1.2.1
  have hdeg_mul : Module.finrank F L = Module.finrank F F' * Module.finrank F K₀ := by
    rw [← hcomp, ← hbase, ← havoid]
    exact hMB.1.2.2
  have hrel := field_avoidance_finrank F F' K₀ L hK₀_ge hdeg_mul
  refine ⟨hrel.2, fun _ hh ↦ residualMatchOn_charpoly hmatch hh, ?_,
    residualJointKer_index_le r₁ r₂⟩
  intro v hv
  rw [hMB.2.1 v hv]
  exact unramifiedFL_scale_one hn hMB.2.2

end FontaineLaffailleSplit

section ClosedGroundWitnesses

private theorem mono_pair {a b : ℤ} (hab : a < b) : StrictMono ![a, b] := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact False.elim (lt_irrefl 0 hij)
    · simpa using hab
  · fin_cases j
    · exact False.elim (Nat.not_lt_zero 1 hij)
    · exact False.elim (lt_irrefl 1 hij)

/-- Closed smooth cubic Dwork pencil over $\mathbb{Z}/5\mathbb{Z}$ at $t = 2$. -/
def dworkCubicFive : DworkPencil 3 (ZMod 5) := ⟨2, ![1, 1, 1]⟩

/-- Closed smooth cubic Dwork pencil over $\mathbb{Z}/7\mathbb{Z}$ at $t = 3$ with cube-root twist
$(1, 2, 4)$. -/
def dworkCubicSeven : DworkPencil 3 (ZMod 7) := ⟨3, ![1, 2, 4]⟩

/-- Closed smooth quartic Dwork pencil over $\mathbb{Z}/7\mathbb{Z}$ at $t = 2$ with sign twist
$(1, 6, 1, 6)$. -/
def dworkQuarticSeven : DworkPencil 4 (ZMod 7) := ⟨2, ![1, 6, 1, 6]⟩

/-- Closed smooth rational quartic Dwork pencil over $\mathbb{Q}$ at $t = 2$ with sign twist
$(-1, -1, 1, 1)$. -/
def dworkQuarticRat : DworkPencil 4 ℚ := ⟨2, ![-1, -1, 1, 1]⟩

/-- `dworkCubicFive` satisfies `IsSmoothDworkPencil`. -/
theorem isSmooth_dworkCubicFive : IsSmoothDworkPencil dworkCubicFive := by
  refine ⟨⟨⟨3, 2, rfl, rfl⟩, rfl⟩, ⟨⟨3, 2, rfl, rfl⟩, rfl⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
  · rw [Fin.prod_univ_three]
    rfl

/-- `dworkCubicSeven` satisfies `IsSmoothDworkPencil` with non-constant twist $(1, 2, 4)$. -/
theorem isSmooth_dworkCubicSeven : IsSmoothDworkPencil dworkCubicSeven := by
  refine ⟨⟨⟨3, 5, rfl, rfl⟩, rfl⟩, ⟨⟨2, 4, rfl, rfl⟩, rfl⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
  · rw [Fin.prod_univ_three]
    rfl

/-- `dworkQuarticSeven` satisfies `IsSmoothDworkPencil`. -/
theorem isSmooth_dworkQuarticSeven : IsSmoothDworkPencil dworkQuarticSeven := by
  refine ⟨⟨⟨4, 2, rfl, rfl⟩, rfl⟩, ⟨⟨6, 6, rfl, rfl⟩, rfl⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
  · rw [Fin.prod_univ_four]
    rfl

/-- `dworkQuarticRat` satisfies `IsSmoothDworkPencil` over $\mathbb{Q}$. -/
theorem isSmooth_dworkQuarticRat : IsSmoothDworkPencil dworkQuarticRat := by
  refine ⟨isUnit_iff_ne_zero.mpr (by norm_num), ?_, ?_, ?_⟩
  · change IsUnit (1 - (2 : ℚ) ^ 4)
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · intro i
    fin_cases i
    · norm_num [dworkQuarticRat]
    · norm_num [dworkQuarticRat]
    · norm_num [dworkQuarticRat]
    · norm_num [dworkQuarticRat]
  · rw [Fin.prod_univ_four]
    norm_num [dworkQuarticRat]

/-- Concrete cube-root-of-unity tuple $(1, 2, 4)$ in `dworkDiagSubgroup 3 (ZMod 7)`. -/
theorem cubeRootSeven_mem_dworkDiagSubgroup :
    ![(1 : (ZMod 7)ˣ), ⟨2, 4, rfl, rfl⟩, ⟨4, 2, rfl, rfl⟩] ∈ dworkDiagSubgroup 3 (ZMod 7) := by
  rw [mem_dworkDiagSubgroup_iff]
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
  · rw [Fin.prod_univ_three]
    rfl

/-- Every critical point of `dworkCubicFive` over $\mathbb{Z}/5\mathbb{Z}$ vanishes. -/
theorem dworkCubicFive_critical_zero {x : Fin 3 → ZMod 5}
    (hcrit : ∀ j : Fin 3, dworkPartial 3 dworkCubicFive.param j x = 0) : x = 0 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact smoothDworkPencil_critical_zero (by omega) isSmooth_dworkCubicFive hcrit

/-- Every critical point of `dworkQuarticSeven` over $\mathbb{Z}/7\mathbb{Z}$ vanishes. -/
theorem dworkQuarticSeven_critical_zero {x : Fin 4 → ZMod 7}
    (hcrit : ∀ j : Fin 4, dworkPartial 4 dworkQuarticSeven.param j x = 0) : x = 0 := by
  have hp7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact smoothDworkPencil_critical_zero (by omega) isSmooth_dworkQuarticSeven hcrit

/-- Every rational critical point of `dworkQuarticRat` vanishes. -/
theorem dworkQuarticRat_critical_zero {x : Fin 4 → ℚ}
    (hcrit : ∀ j : Fin 4, dworkPartial 4 dworkQuarticRat.param j x = 0) : x = 0 :=
  smoothDworkPencil_critical_zero (by omega) isSmooth_dworkQuarticRat hcrit

/-- Closed non-diagonal $2 \times 2$ symplectic similitude over $\mathbb{Z}/5\mathbb{Z}$ with
multiplier $\mu = 3$. -/
def symplecticPairTwoFive : SimilitudePair 2 (ZMod 5) :=
  ⟨Matrix.of ![![2, 1], ![1, 2]], 3⟩

/-- Closed block-exchanging $4 \times 4$ symplectic similitude over $\mathbb{Z}/7\mathbb{Z}$ with
multiplier $\mu = 3$. -/
def symplecticPairFourSeven : SimilitudePair 4 (ZMod 7) :=
  ⟨Matrix.of ![![0, 0, 2, 1], ![0, 0, 1, 2], ![2, 1, 0, 0], ![1, 2, 0, 0]], 3⟩

/-- Closed non-diagonal rational $2 \times 2$ symplectic similitude over $\mathbb{Q}$ with
multiplier $\mu = 5$. -/
def symplecticPairTwoRat : SimilitudePair 2 ℚ :=
  ⟨Matrix.of ![![3, 1], ![1, 2]], 5⟩

/-- `symplecticPairTwoFive` is a genuine similitude of `stdSymplecticTwo (ZMod 5)`. -/
theorem isSimilitudeOf_symplecticPairTwoFive :
    IsSimilitudeOf (stdSymplecticTwo (ZMod 5)) symplecticPairTwoFive := by
  refine ⟨isUnit_det_stdSymplecticTwo (ZMod 5), ?_⟩
  have hdet : symplecticPairTwoFive.mat.det = symplecticPairTwoFive.mult := by
    simp [symplecticPairTwoFive, Matrix.det_fin_two]
    rfl
  rw [← hdet]
  exact preservesSimilitude_stdSymplecticTwo symplecticPairTwoFive.mat

/-- `symplecticPairFourSeven` is a genuine similitude of `stdSymplecticFour (ZMod 7)`. -/
theorem isSimilitudeOf_symplecticPairFourSeven :
    IsSimilitudeOf (stdSymplecticFour (ZMod 7)) symplecticPairFourSeven := by
  refine ⟨isUnit_det_stdSymplecticFour (ZMod 7), ?_⟩
  unfold PreservesSimilitude stdSymplecticFour symplecticPairFourSeven
  ext i j
  fin_cases i
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl

/-- `symplecticPairTwoRat` is a genuine similitude of `stdSymplecticTwo ℚ`. -/
theorem isSimilitudeOf_symplecticPairTwoRat :
    IsSimilitudeOf (stdSymplecticTwo ℚ) symplecticPairTwoRat := by
  refine ⟨isUnit_det_stdSymplecticTwo ℚ, ?_⟩
  have hdet : symplecticPairTwoRat.mat.det = symplecticPairTwoRat.mult := by
    simp [symplecticPairTwoRat, Matrix.det_fin_two]
    norm_num
  rw [← hdet]
  exact preservesSimilitude_stdSymplecticTwo symplecticPairTwoRat.mat

/-- Closed $2$-dimensional elliptic-curve Hodge–Tate weights $(0, 1)$ at $\ell = 5$, $e = 1$. -/
def ellipticWeightsFive : InertialHodgeWeights 2 := ⟨5, 1, ![0, 1]⟩

/-- Closed $3$-dimensional Calabi–Yau Hodge–Tate weights $(0, 2, 4)$ at $\ell = 7$, $e = 1$. -/
def calabiYauWeightsSeven : InertialHodgeWeights 3 := ⟨7, 1, ![0, 2, 4]⟩

/-- `ellipticWeightsFive` satisfies `IsFontaineLaffailleAdmissible`. -/
theorem admissible_ellipticWeightsFive :
    IsFontaineLaffailleAdmissible (Nat.one_le_of_lt Nat.one_lt_two)
      ellipticWeightsFive.prime ellipticWeightsFive.weights :=
  ⟨by norm_num [ellipticWeightsFive], mono_pair (by omega), by simp [ellipticWeightsFive]⟩

/-- `calabiYauWeightsSeven` satisfies `IsFontaineLaffailleAdmissible`. -/
theorem admissible_calabiYauWeightsSeven :
    IsFontaineLaffailleAdmissible (by omega)
      calabiYauWeightsSeven.prime calabiYauWeightsSeven.weights := by
  refine ⟨by norm_num [calabiYauWeightsSeven], ?_, by simp [calabiYauWeightsSeven]⟩
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact False.elim (lt_irrefl 0 hij)
    · simp [calabiYauWeightsSeven]
    · simp [calabiYauWeightsSeven]
  · fin_cases j
    · exact False.elim (Nat.not_lt_zero 1 hij)
    · exact False.elim (lt_irrefl 1 hij)
    · simp [calabiYauWeightsSeven]
  · fin_cases j
    · exact False.elim (Nat.not_lt_zero 2 hij)
    · exact absurd (Fin.lt_def.mp hij) (by norm_num)
    · exact False.elim (lt_irrefl 2 hij)

/-- `ellipticWeightsFive` satisfies `IsUnramifiedFL`. -/
theorem unramifiedFL_ellipticWeightsFive :
    IsUnramifiedFL (Nat.one_le_of_lt Nat.one_lt_two) ellipticWeightsFive :=
  ⟨rfl, admissible_ellipticWeightsFive⟩

/-- `calabiYauWeightsSeven` satisfies `IsUnramifiedFL`. -/
theorem unramifiedFL_calabiYauWeightsSeven :
    IsUnramifiedFL (by omega) calabiYauWeightsSeven :=
  ⟨rfl, admissible_calabiYauWeightsSeven⟩

/-- Closed `GaloisSplitTower` of base degree $3$, avoided degree $2$, composite degree $6$. -/
def quadraticSplitTowerFive : GaloisSplitTower (Fin 2) 2 :=
  ⟨3, 2, 6, ![1, 1], ellipticWeightsFive⟩

/-- Closed `GaloisSplitTower` of base degree $4$, avoided degree $3$, composite degree $12$. -/
def cubicSplitTowerSeven : GaloisSplitTower (Fin 3) 3 :=
  ⟨4, 3, 12, ![1, 1, 1], calabiYauWeightsSeven⟩

/-- `quadraticSplitTowerFive` satisfies `IsLinearDisjointDeg`. -/
theorem linearDisjoint_quadraticTowerFive : IsLinearDisjointDeg quadraticSplitTowerFive := by
  unfold IsLinearDisjointDeg quadraticSplitTowerFive
  norm_num

/-- `cubicSplitTowerSeven` satisfies `IsLinearDisjointDeg`. -/
theorem linearDisjoint_cubicTowerSeven : IsLinearDisjointDeg cubicSplitTowerSeven := by
  unfold IsLinearDisjointDeg cubicSplitTowerSeven
  norm_num

/-- `quadraticSplitTowerFive` is completely split across `Finset.univ`. -/
theorem splitOnPlaces_quadraticTowerFive :
    IsSplitOnPlaces Finset.univ quadraticSplitTowerFive := by
  intro v _
  fin_cases v
  · rfl
  · rfl

/-- `cubicSplitTowerSeven` is completely split across `Finset.univ`. -/
theorem splitOnPlaces_cubicTowerSeven :
    IsSplitOnPlaces Finset.univ cubicSplitTowerSeven := by
  intro v _
  fin_cases v
  · rfl
  · rfl
  · rfl

/-- `quadraticSplitTowerFive` satisfies full `IsMoretBaillyCompatible`. -/
theorem moretBailly_quadraticTowerFive :
    IsMoretBaillyCompatible (Nat.one_le_of_lt Nat.one_lt_two) Finset.univ
      quadraticSplitTowerFive :=
  ⟨linearDisjoint_quadraticTowerFive, splitOnPlaces_quadraticTowerFive,
    unramifiedFL_ellipticWeightsFive⟩

/-- `cubicSplitTowerSeven` satisfies full `IsMoretBaillyCompatible`. -/
theorem moretBailly_cubicTowerSeven :
    IsMoretBaillyCompatible (by omega) Finset.univ cubicSplitTowerSeven :=
  ⟨linearDisjoint_cubicTowerSeven, splitOnPlaces_cubicTowerSeven,
    unramifiedFL_calabiYauWeightsSeven⟩

end ClosedGroundWitnesses

section SharpnessBoundaries

/-- Hypothesis sharpness for `IsUnit (1 - t ^ n)`: at $t = 1$ over $\mathbb{Z}/5\mathbb{Z}$ for
$n = 3$, $1 - 1^3 = 0$ is not a unit, and $(1, 1, 1) \neq 0$ is a singular point of
`dworkPoly 3 1`. -/
theorem dworkCubic_singular_at_one :
    ¬ IsUnit (1 - (1 : ZMod 5) ^ 3) ∧
      (fun _ : Fin 3 ↦ (1 : ZMod 5)) ≠ 0 ∧
      dworkPoly 3 (1 : ZMod 5) (fun _ ↦ 1) = 0 ∧
      ∀ j : Fin 3, dworkPartial 3 (1 : ZMod 5) j (fun _ ↦ 1) = 0 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hsing := dwork_singular_fiber_one (R := ZMod 5) (n := 3) (by omega)
  refine ⟨?_, hsing.1, hsing.2.1, hsing.2.2⟩
  rw [one_pow, sub_self]
  exact not_isUnit_zero

/-- Hypothesis sharpness for `IsUnit (n : R)`: in characteristic $p = 3$ dividing $n = 3$,
$1 - 2^3 = 2$ is a unit in $\mathbb{Z}/3\mathbb{Z}$, yet `dworkPartial 3 t j x = 0` holds
identically for every $t$, $j$, and $x$ (including non-zero $x = (1, 0, 0)$). -/
theorem dworkPartial_charThree_zero :
    IsUnit (1 - (2 : ZMod 3) ^ 3) ∧
      (![(1 : ZMod 3), 0, 0] ≠ 0) ∧
      ∀ (t : ZMod 3) (j : Fin 3) (x : Fin 3 → ZMod 3), dworkPartial 3 t j x = 0 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine ⟨⟨⟨2, 2, rfl, rfl⟩, rfl⟩, ?_, ?_⟩
  · intro hzero
    exact one_ne_zero (congr_fun hzero 0)
  · intro t j x
    unfold dworkPartial
    have hthree : ((3 : ℕ) : ZMod 3) = 0 := rfl
    rw [hthree]
    ring

/-- Intrinsic Fontaine–Laffaille impossibility at $\ell = 2$: for $n \ge 2$, no strictly increasing
integer tuple $w : \mathrm{Fin}\,n \to \mathbb{Z}$ satisfies $w_{n-1} - w_0 \le 2 - 2 = 0$. -/
theorem no_strictMono_span_at_prime_two {n : ℕ} (hn2 : 2 ≤ n) (hn : 1 ≤ n) (w : Fin n → ℤ) :
    ¬ (StrictMono w ∧
        w ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ - w ⟨0, hn⟩ ≤ (2 : ℤ) - 2) := by
  rintro ⟨hw, hspan⟩
  have hlow := strictMono_span_ge_pred hn hw
  omega

/-- Corollary at $\ell = 2$: for $n \ge 2$, `IsFontaineLaffailleAdmissible hn 2 w` fails for every
integer tuple $w : \mathrm{Fin}\,n \to \mathbb{Z}$. -/
theorem not_admissible_prime_two {n : ℕ} (hn2 : 2 ≤ n) (hn : 1 ≤ n) (w : Fin n → ℤ) :
    ¬ IsFontaineLaffailleAdmissible hn 2 w :=
  fun hadm ↦ no_strictMono_span_at_prime_two hn2 hn w ⟨hadm.2.1, hadm.2.2⟩

/-- Fontaine–Laffaille span boundary at $\ell - 1$: for $\ell \ge 3$, $(0, \ell - 1)$ is strictly
increasing yet fails `IsFontaineLaffailleAdmissible` since its span is $\ell - 1 > \ell - 2$. -/
theorem not_admissible_span_prime_sub_one {l : ℕ} (hl : 3 ≤ l) :
    StrictMono ![(0 : ℤ), (l : ℤ) - 1] ∧
      ¬ IsFontaineLaffailleAdmissible (Nat.one_le_of_lt Nat.one_lt_two) l
          ![(0 : ℤ), (l : ℤ) - 1] := by
  refine ⟨mono_pair (by omega), fun hadm ↦ ?_⟩
  have hbound : ![(0 : ℤ), (l : ℤ) - 1] ⟨1, by omega⟩ -
      ![(0 : ℤ), (l : ℤ) - 1] ⟨0, by omega⟩ ≤ (l : ℤ) - 2 := hadm.2.2
  simp at hbound
  omega

/-- Ramification sharpness for Moret-Bailly splitness above $\ell$: if `W : InertialHodgeWeights n`
($\ell = W.\mathrm{prime} \ge 3$) attains maximal span $\ell - 2$, any ramified index $e \ge 2$
pushes `scaleHodgeWeights e W` outside the Fontaine–Laffaille window. -/
theorem ramified_scale_overflows_window {n : ℕ} (hn : 1 ≤ n) {e : ℕ} (he : 2 ≤ e)
    {W : InertialHodgeWeights n} (hl : 3 ≤ W.prime)
    (hmax : W.weights ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ - W.weights ⟨0, hn⟩ =
        (W.prime : ℤ) - 2) :
    ¬ IsFontaineLaffailleAdmissible hn W.prime (scaleHodgeWeights e W).weights := by
  intro hadm
  have hspan :
      (scaleHodgeWeights e W).weights ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ -
        (scaleHodgeWeights e W).weights ⟨0, hn⟩ = (e : ℤ) * ((W.prime : ℤ) - 2) := by
    simp only [scaleHodgeWeights]
    rw [← mul_sub, hmax]
  have hle : (e : ℤ) * ((W.prime : ℤ) - 2) ≤ (W.prime : ℤ) - 2 := hspan ▸ hadm.2.2
  have he_int : (2 : ℤ) ≤ (e : ℤ) := by exact_mod_cast he
  have htwo_le := mul_le_mul_of_nonneg_right he_int (a := ((W.prime : ℤ) - 2)) (by omega)
  omega

end SharpnessBoundaries

end NumberTheory.GaloisRepresentations.MoretBaillySplit

end
