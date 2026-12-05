module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryWeylIntegration
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# The Gan–Gross–Prasad Bessel Subgroup, Generic Characters, and the Root-Modulus Deficit Law

This module develops the algebraic, topological, and root-theoretic foundations of the local
Gan–Gross–Prasad (GGP) Bessel subgroup $R = H \ltimes N \subset G_1 \times G_2$, its generic
unipotent character $\psi_R$, concrete unitary block embeddings, non-abelian Heisenberg Bessel
models, and the universal root-modulus deficit law governing Cartan-shell convergence of local
Bessel matrix-coefficient integrals:

1. **GGP Bessel semidirect subgroup $R = H \ltimes N$**: concrete group and topological-group model
   `BesselSemidirect H N act`, split exactness of $1 \to N \to R \to H \to 1$, equivalence with
   `N ⋊[act] H`, and injective diagonal embedding `BesselSemidirect.toProductSubgroup` into
   $H \times G_2$.
2. **Generic unipotent characters $\psi_N$ and Bessel extension $\psi_R$**:
   `GenericUnipotentChar act`, canonical unitary extension `besselChar`, uniqueness and
   $H$-invariance characterization, and co-rank-$1$ (`N = Unit`) recovery of the diagonal
   Gross–Prasad subgroup $H \hookrightarrow H \times G_2$.
3. **Unitary root-half-sum identities and universal GGP deficit law**: derivations of
   $2\rho_{\mathrm{U}_n, i} = n - 1 - 2i$ from relative $BC_r$ root multiplicities and
   Type-$A_{n-1}$ roots, cancellation of $m$ and $2k + 1$ against the unipotent Bessel
   half-modulus, and strict positivity $\Delta_{\mathrm{GGP}}(m, k; \lambda) =
   \frac{1}{2}\sum_{i=0}^{r-1} \lambda_i \ge \frac{1}{2} > 0$ on every nonzero dominant shell.
4. **Tempered and $\theta$-tempered Ramanujan margins and Cartan-shell summability**: net shell
   exponent $(\theta_1 + \theta_2 - \frac{1}{2})\sum_i \lambda_i$, $\Xi^{1 - 2\sigma}$ scaling,
   Kim–Sarnak bound $\theta_j = 7/64$, and polynomial-weighted Cartan-shell summability for
   $\theta_1 + \theta_2 < 1/2$.
5. **Block-unitary embeddings, Heisenberg Bessel model, and sharpness**: `embedUnitaryCorankOne`
   ($U \mapsto \mathrm{diag}(U, 1)$), a non-abelian co-rank-$3$ Heisenberg Bessel witness
   $\mathrm{U}_1 \ltimes N_{\mathrm{Heis}}$, equal-rank ($\mathrm{U}_m \times \mathrm{U}_m$)
   divergence, and the exact convergence threshold equivalence $\theta_1 + \theta_2 < 1/2$.

## Main declarations

* **GGP Bessel semidirect subgroup**: `BesselSemidirect`, `BesselSemidirect.instOne`,
  `BesselSemidirect.instMul`, `BesselSemidirect.instInv`, `BesselSemidirect.instDiv`,
  `BesselSemidirect.instGroup`, `BesselSemidirect.one_levi`, `BesselSemidirect.one_unip`,
  `BesselSemidirect.mul_levi`, `BesselSemidirect.mul_unip`, `BesselSemidirect.inv_levi`,
  `BesselSemidirect.inv_unip`, `BesselSemidirect.mk_eq_one_iff`, `BesselSemidirect.inl`,
  `BesselSemidirect.inr`, `BesselSemidirect.projLevi`, `BesselSemidirect.inl_apply`,
  `BesselSemidirect.inr_apply`, `BesselSemidirect.projLevi_apply`, `BesselSemidirect.inl_injective`,
  `BesselSemidirect.inr_injective`, `BesselSemidirect.projLevi_comp_inl`,
  `BesselSemidirect.projLevi_surjective`, `BesselSemidirect.inr_mul_inl`,
  `BesselSemidirect.inl_mul_inr`, `BesselSemidirect.inl_conj_inr`,
  `BesselSemidirect.range_inr_eq_ker_projLevi`, `BesselSemidirect.equivSemidirectProduct`,
  `BesselSemidirect.toProductSubgroup`, `BesselSemidirect.toProductSubgroup_apply`,
  `BesselSemidirect.toProductSubgroup_injective`, `BesselSemidirect.instTopologicalSpace`,
  `BesselSemidirect.homeomorphProd`, `BesselSemidirect.continuous_levi`,
  `BesselSemidirect.continuous_unip`, `BesselSemidirect.isTopologicalGroup_of_continuous_act`.
* **Generic unipotent character and Bessel extension**: `GenericUnipotentChar`,
  `GenericUnipotentChar.instFunLike`, `GenericUnipotentChar.instMonoidHomClass`,
  `GenericUnipotentChar.toHom_apply`, `GenericUnipotentChar.map_act`,
  `GenericUnipotentChar.norm_coe`, `GenericUnipotentChar.star_coe`, `GenericUnipotentChar.instOne`,
  `GenericUnipotentChar.one_apply`, `GenericUnipotentChar.instInv`,
  `GenericUnipotentChar.inv_apply`, `besselChar`, `besselChar_apply`, `besselChar_mk`,
  `besselChar_one`, `besselChar_mul`, `besselChar_inv`, `besselChar_inl`, `besselChar_inr`,
  `norm_coe_besselChar`, `continuous_besselChar`, `besselChar_unique`,
  `exists_besselExtension_iff_map_act`, `corankOneAct`, `corankOneUnipChar`,
  `corankOne_besselChar_eq_one`, `corankOneEquiv`, `corankOne_toProductSubgroup_apply`.
* **Unitary root-half-sum deficit law**: `unitaryTwoRho`, `unitaryRho`, `unitaryRelRootMultSum`,
  `unitaryTwoRho_def`, `unitaryRho_def`, `two_mul_unitaryRho`,
  `unitaryRelRootMultSum_eq_two_mul_unitaryTwoRho`, `typeAPositiveRootDiff_eq_unitaryTwoRho`,
  `unitaryTwoRho_reflect`, `corankOne_unitaryRho_add`, `corankOdd_unitaryRho_add_sub`,
  `cartanHaarExponent`, `xiDecayExponent`, `besselUnipotentHalfModulus`, `ggpNetDecayExponent`,
  `besselUnipotentHalfModulus_zero`, `ggpNetDecayExponent_zero_corank`,
  `ggpNetDecayExponent_eq_half_sum`, `ggpNetDecayExponent_indep_of_dims`,
  `ggpNetDecayExponent_zero`, `ggpNetDecayExponent_add`, `IsDominantCoweight`,
  `isDominantCoweight_zero`, `isDominantCoweight_const`, `cartanHaarExponent_nonneg_of_dominant`,
  `xiDecayExponent_nonneg_of_dominant`, `ggpNetDecayExponent_nonneg`,
  `half_le_ggpNetDecayExponent_of_ne_zero`, `ggpNetDecayExponent_pos_of_dominant`,
  `ggpNetDecayExponent_bounds_of_dominant`, `q_rpow_ggpShellProduct`.
* **Tempered and $\theta$-tempered shell summability**: `satakeShellGrowthExponent`,
  `satakeShellGrowthExponent_eq`, `satakeShellGrowthExponent_tempered`,
  `satakeShellGrowthExponent_le_of_lt_half`, `satakeShellGrowthExponent_neg_of_lt_half`,
  `satakeShellGrowthExponent_kimSarnak`, `xiPowerShellGrowthExponent`,
  `xiPowerShellGrowthExponent_eq`, `xiPowerShellGrowthExponent_corankOne_le`,
  `summable_poly_mul_satakeShell_of_lt_half`, `summable_poly_mul_temperedGgpShell`.
* **Block-unitary embedding, Heisenberg Bessel model, and sharpness**: `embedUnitaryCorankOne`,
  `coe_embedUnitaryCorankOne`, `embedUnitaryCorankOne_apply_castSucc_castSucc`,
  `embedUnitaryCorankOne_apply_castSucc_last`, `embedUnitaryCorankOne_apply_last_castSucc`,
  `embedUnitaryCorankOne_apply_last_last`, `embedUnitaryCorankOne_injective`,
  `continuous_embedUnitaryCorankOne`, `det_embedUnitaryCorankOne`, `trace_embedUnitaryCorankOne`,
  `mem_range_embedUnitaryCorankOne_iff`, `embedUnitaryCorankOne_unitaryTorusDiag`,
  `norm_toLinearIsometryEquiv_embedUnitaryCorankOne`, `embedEuclideanCorankOne`,
  `norm_embedEuclideanCorankOne`, `toLinearIsometryEquiv_embedUnitaryCorankOne_embedEuclidean`,
  `grossPrasadDiagCorankOne`, `grossPrasadDiagCorankOne_injective`, `BesselHeisenbergRad`,
  `BesselHeisenbergRad.instOne`, `BesselHeisenbergRad.instMul`, `BesselHeisenbergRad.instInv`,
  `BesselHeisenbergRad.instDiv`, `BesselHeisenbergRad.instGroup`,
  `BesselHeisenbergRad.exists_mul_comm_ne`, `heisenbergCircleAct`,
  `heisenbergCircleAct_nontrivial`, `heisenbergGenericChar`, `heisenbergGenericChar_apply`,
  `coe_heisenbergGenericChar_half`, `heisenbergGenericChar_ne_one`,
  `heisenbergBesselChar_ne_one`, `equalRankNetDecayExponent`, `equalRankNetDecayExponent_eq_zero`,
  `equalRank_shellFactor_eq_one`, `not_summable_equalRankShell`,
  `satakeShellGrowthExponent_quarter_quarter_eq_zero`,
  `satakeShellGrowthExponent_nonneg_of_half_le`, `not_summable_satakeShell_of_half_le`,
  `summable_satakeShell_iff_lt_half`.

## References

* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical values of
  symmetric square $L$-functions, and representations of metaplectic groups*, Astérisque 346
  (2012), 1–109, §12.
* R. N. Harris, *The refined Gross–Prasad conjecture for unitary groups*, Int. Math. Res. Not.
  2014 (2014), no. 2, 303–389, §2.2.
* Y. Liu, *Refined global Gan–Gross–Prasad conjecture for Bessel periods*, J. Reine Angew. Math.
  717 (2016), 133–194, §2.1, Lemma 2.2.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators InnerProductSpace Real Topology

namespace ClassicalGroups.TemperedBesselConvergence.BesselSubgroupModulus

universe u v w

/-! ### 1. The GGP Bessel Semidirect Subgroup $R = H \ltimes N$ -/

/-- Concrete semidirect group model $R = H \ltimes N$ of the Gan–Gross–Prasad Bessel subgroup,
with reductive factor `levi : H` normalizing unipotent radical `unip : N` via `act : H →* MulAut N`
under multiplication `(h₁, u₁) * (h₂, u₂) = (h₁ * h₂, u₁ * act h₁ u₂)`. -/
@[ext]
structure BesselSemidirect (H : Type u) (N : Type v) [Group H] [Group N]
    (act : H →* MulAut N) where
  /-- The reductive Levi / Gross–Prasad diagonal component in `H`. -/
  levi : H
  /-- The unipotent radical component in `N`. -/
  unip : N

namespace BesselSemidirect

section AlgebraicStructure

variable {H : Type u} {N : Type v} [Group H] [Group N] {act : H →* MulAut N}

/-- Identity element `(1, 1)` of `BesselSemidirect H N act`. -/
instance instOne : One (BesselSemidirect H N act) := ⟨⟨1, 1⟩⟩

/-- Semidirect multiplication `(h₁, u₁) * (h₂, u₂) = (h₁ * h₂, u₁ * act h₁ u₂)`. -/
instance instMul : Mul (BesselSemidirect H N act) :=
  ⟨fun r₁ r₂ ↦ ⟨r₁.levi * r₂.levi, r₁.unip * act r₁.levi r₂.unip⟩⟩

/-- Semidirect inversion `(h, u)⁻¹ = (h⁻¹, act h⁻¹ u⁻¹)`. -/
instance instInv : Inv (BesselSemidirect H N act) :=
  ⟨fun r ↦ ⟨r.levi⁻¹, act r.levi⁻¹ r.unip⁻¹⟩⟩

/-- Semidirect division `r₁ / r₂ = r₁ * r₂⁻¹`. -/
instance instDiv : Div (BesselSemidirect H N act) :=
  ⟨fun r₁ r₂ ↦ ⟨r₁.levi * r₂.levi⁻¹, r₁.unip * act r₁.levi (act r₂.levi⁻¹ r₂.unip⁻¹)⟩⟩

/-- The Levi coordinate of `1` is `1`. -/
@[simp, grind =] theorem one_levi : (1 : BesselSemidirect H N act).levi = 1 := rfl

/-- The unipotent coordinate of `1` is `1`. -/
@[simp, grind =] theorem one_unip : (1 : BesselSemidirect H N act).unip = 1 := rfl

/-- The Levi coordinate of a product is the product of Levi coordinates. -/
@[simp, grind =]
theorem mul_levi (r₁ r₂ : BesselSemidirect H N act) : (r₁ * r₂).levi = r₁.levi * r₂.levi := rfl

/-- The unipotent coordinate of `(h₁, u₁) * (h₂, u₂)` is `u₁ * act h₁ u₂`. -/
@[simp, grind =]
theorem mul_unip (r₁ r₂ : BesselSemidirect H N act) :
    (r₁ * r₂).unip = r₁.unip * act r₁.levi r₂.unip := rfl

/-- The Levi coordinate of `r⁻¹` is `r.levi⁻¹`. -/
@[simp, grind =] theorem inv_levi (r : BesselSemidirect H N act) : r⁻¹.levi = r.levi⁻¹ := rfl

/-- The unipotent coordinate of `r⁻¹` is `act r.levi⁻¹ r.unip⁻¹`. -/
@[simp, grind =]
theorem inv_unip (r : BesselSemidirect H N act) : r⁻¹.unip = act r.levi⁻¹ r.unip⁻¹ := rfl

/-- Full `Group` structure on `BesselSemidirect H N act`. -/
instance instGroup : Group (BesselSemidirect H N act) where
  mul_assoc r₁ r₂ r₃ := BesselSemidirect.ext (mul_assoc r₁.levi r₂.levi r₃.levi) (by
    simp only [mul_unip, mul_levi, map_mul, MulAut.mul_apply, mul_assoc])
  one_mul r := BesselSemidirect.ext (one_mul r.levi) (by
    simp only [mul_unip, one_unip, one_levi, map_one, MulAut.one_apply, one_mul])
  mul_one r := BesselSemidirect.ext (mul_one r.levi) (by
    simp only [mul_unip, one_unip, map_one, mul_one])
  inv_mul_cancel r := BesselSemidirect.ext (inv_mul_cancel r.levi) (by
    simp only [mul_unip, inv_unip, inv_levi, ← map_mul, inv_mul_cancel, map_one, one_unip])
  div_eq_mul_inv _ _ := rfl

/-- A pair `⟨h, u⟩` equals `1` in `BesselSemidirect H N act` iff `h = 1` and `u = 1`. -/
@[simp]
theorem mk_eq_one_iff (h : H) (u : N) :
    (⟨h, u⟩ : BesselSemidirect H N act) = 1 ↔ h = 1 ∧ u = 1 :=
  BesselSemidirect.ext_iff

variable (act)

/-- Canonical section `h ↦ ⟨h, 1⟩` embedding `H` into `BesselSemidirect H N act`. -/
def inl : H →* BesselSemidirect H N act where
  toFun h := ⟨h, 1⟩
  map_one' := rfl
  map_mul' _ _ := BesselSemidirect.ext rfl (by simp)

/-- Canonical normal inclusion `u ↦ ⟨1, u⟩` of `N` into `BesselSemidirect H N act`. -/
def inr : N →* BesselSemidirect H N act where
  toFun u := ⟨1, u⟩
  map_one' := rfl
  map_mul' _ _ := BesselSemidirect.ext (mul_one 1).symm (by simp)

/-- Canonical Levi projection `⟨h, u⟩ ↦ h` onto `H`. -/
def projLevi : BesselSemidirect H N act →* H where
  toFun r := r.levi
  map_one' := rfl
  map_mul' _ _ := rfl

variable {act}

/-- Evaluating `inl` gives `⟨h, 1⟩`. -/
@[simp] theorem inl_apply (h : H) : inl act h = ⟨h, 1⟩ := rfl

/-- Evaluating `inr` gives `⟨1, u⟩`. -/
@[simp] theorem inr_apply (u : N) : inr act u = ⟨1, u⟩ := rfl

/-- Evaluating `projLevi` extracts `r.levi`. -/
@[simp] theorem projLevi_apply (r : BesselSemidirect H N act) : projLevi act r = r.levi := rfl

/-- The reductive section `inl` is injective. -/
theorem inl_injective : Function.Injective (inl act) := fun _ _ h ↦
  congrArg BesselSemidirect.levi h

/-- The unipotent radical inclusion `inr` is injective. -/
theorem inr_injective : Function.Injective (inr act) := fun _ _ h ↦
  congrArg BesselSemidirect.unip h

/-- The Levi projection `projLevi` splits `inl`: `projLevi ∘ inl = id`. -/
@[simp] theorem projLevi_comp_inl : (projLevi act).comp (inl act) = MonoidHom.id H :=
  MonoidHom.ext fun _ ↦ rfl

/-- The Levi projection `projLevi` is surjective. -/
theorem projLevi_surjective : Function.Surjective (projLevi act) := fun h ↦ ⟨inl act h, rfl⟩

/-- Factorization of every Bessel element as `inr u * inl h = ⟨h, u⟩`. -/
theorem inr_mul_inl (h : H) (u : N) :
    inr act u * inl act h = (⟨h, u⟩ : BesselSemidirect H N act) :=
  BesselSemidirect.ext (one_mul h) (by simp)

/-- Reverse factorization `inl h * inr u = ⟨h, act h u⟩`. -/
theorem inl_mul_inr (h : H) (u : N) :
    inl act h * inr act u = (⟨h, act h u⟩ : BesselSemidirect H N act) :=
  BesselSemidirect.ext (mul_one h) (by simp)

/-- Conjugation of `inr u` by `inl h` inside `BesselSemidirect H N act` realizes `act h u`. -/
theorem inl_conj_inr (h : H) (u : N) :
    inl act h * inr act u * (inl act h)⁻¹ = inr act (act h u) :=
  BesselSemidirect.ext (by simp) (by simp)

/-- Split exactness of `1 → N → BesselSemidirect H N act → H → 1`: `range inr = ker projLevi`. -/
theorem range_inr_eq_ker_projLevi : (inr act).range = (projLevi act).ker := by
  ext r
  simp only [MonoidHom.mem_range, MonoidHom.mem_ker, projLevi_apply]
  exact ⟨fun ⟨_, hu⟩ ↦ by rw [← hu, inr_apply], fun hr ↦ ⟨r.unip, BesselSemidirect.ext hr.symm rfl⟩⟩

/-- Canonical multiplicative equivalence `BesselSemidirect H N act ≃* (N ⋊[act] H)`. -/
def equivSemidirectProduct (act : H →* MulAut N) :
    BesselSemidirect H N act ≃* (N ⋊[act] H) where
  toFun r := ⟨r.unip, r.levi⟩
  invFun s := ⟨s.right, s.left⟩
  left_inv r := by
    cases r
    rfl
  right_inv s := by
    cases s
    rfl
  map_mul' _ _ := SemidirectProduct.ext rfl rfl

/-- Diagonal GGP Bessel homomorphism `BesselSemidirect H N act →* H × G₂` sending `⟨h, u⟩` to
`(h, ιN u * ιH h)` whenever `ιH : H →* G₂` normalizes `ιN : N →* G₂` compatibly with `act`. -/
def toProductSubgroup {G₂ : Type w} [Group G₂] (ιH : H →* G₂) (ιN : N →* G₂)
    (hconj : ∀ (h : H) (u : N), ιH h * ιN u * (ιH h)⁻¹ = ιN (act h u)) :
    BesselSemidirect H N act →* H × G₂ where
  toFun r := (r.levi, ιN r.unip * ιH r.levi)
  map_one' := by simp
  map_mul' r₁ r₂ := Prod.ext rfl (by
    simp only [Prod.snd_mul, mul_unip, mul_levi, map_mul, ← hconj r₁.levi r₂.unip]
    group)

/-- Evaluating `toProductSubgroup` at `r` gives `(r.levi, ιN r.unip * ιH r.levi)`. -/
@[simp]
theorem toProductSubgroup_apply {G₂ : Type w} [Group G₂] (ιH : H →* G₂) (ιN : N →* G₂)
    (hconj : ∀ (h : H) (u : N), ιH h * ιN u * (ιH h)⁻¹ = ιN (act h u))
    (r : BesselSemidirect H N act) :
    toProductSubgroup ιH ιN hconj r = (r.levi, ιN r.unip * ιH r.levi) := rfl

/-- Injectivity of `toProductSubgroup` whenever `ιN : N →* G₂` is injective. -/
theorem toProductSubgroup_injective {G₂ : Type w} [Group G₂] (ιH : H →* G₂)
    {ιN : N →* G₂} (hconj : ∀ (h : H) (u : N), ιH h * ιN u * (ιH h)⁻¹ = ιN (act h u))
    (hN : Function.Injective ιN) :
    Function.Injective (toProductSubgroup ιH ιN hconj) := by
  intro r₁ r₂ h
  have hlevi : r₁.levi = r₂.levi := congrArg Prod.fst h
  have hsnd : ιN r₁.unip * ιH r₁.levi = ιN r₂.unip * ιH r₂.levi := congrArg Prod.snd h
  rw [hlevi] at hsnd
  exact BesselSemidirect.ext hlevi (hN (mul_right_cancel hsnd))

end AlgebraicStructure

section TopologicalStructure

variable {H : Type u} {N : Type v} [Group H] [Group N]
  [TopologicalSpace H] [TopologicalSpace N] {act : H →* MulAut N}

/-- Product topology on `BesselSemidirect H N act` induced from `H × N`. -/
instance instTopologicalSpace : TopologicalSpace (BesselSemidirect H N act) :=
  TopologicalSpace.induced (fun r ↦ (r.levi, r.unip)) instTopologicalSpaceProd

/-- Homeomorphism between `BesselSemidirect H N act` and `H × N`. -/
def homeomorphProd (act : H →* MulAut N) : BesselSemidirect H N act ≃ₜ H × N where
  toFun r := (r.levi, r.unip)
  invFun p := ⟨p.1, p.2⟩
  left_inv r := by
    cases r
    rfl
  right_inv p := by
    cases p
    rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Continuity of `r ↦ r.levi`. -/
@[fun_prop]
theorem continuous_levi : Continuous (fun r : BesselSemidirect H N act ↦ r.levi) :=
  continuous_fst.comp (homeomorphProd act).continuous

/-- Continuity of `r ↦ r.unip`. -/
@[fun_prop]
theorem continuous_unip : Continuous (fun r : BesselSemidirect H N act ↦ r.unip) :=
  continuous_snd.comp (homeomorphProd act).continuous

/-- Joint continuity of `act` makes `BesselSemidirect H N act` a topological group. -/
theorem isTopologicalGroup_of_continuous_act [IsTopologicalGroup H] [IsTopologicalGroup N]
    (hact : Continuous fun p : H × N ↦ act p.1 p.2) :
    IsTopologicalGroup (BesselSemidirect H N act) where
  continuous_mul := continuous_induced_rng.mpr (Continuous.prodMk
    ((continuous_levi.comp continuous_fst).mul (continuous_levi.comp continuous_snd))
    ((continuous_unip.comp continuous_fst).mul
      (hact.comp ((continuous_levi.comp continuous_fst).prodMk
        (continuous_unip.comp continuous_snd)))))
  continuous_inv := continuous_induced_rng.mpr (Continuous.prodMk continuous_levi.inv
    (hact.comp (continuous_levi.inv.prodMk continuous_unip.inv)))

end TopologicalStructure

end BesselSemidirect

/-! ### 2. Generic Unipotent Characters $\psi_N$ and Bessel Extension $\psi_R$ -/

/-- An `H`-invariant unitary character `ψ : N →* Circle` on the unipotent radical `N` for
`act : H →* MulAut N`. -/
@[ext]
structure GenericUnipotentChar {H : Type u} {N : Type v} [Group H] [Group N]
    (act : H →* MulAut N) where
  /-- Underlying unitary character `N →* Circle`. -/
  toHom : N →* Circle
  /-- `H`-conjugation invariance `ψ(h · u) = ψ(u)`. -/
  map_act' : ∀ (h : H) (u : N), toHom (act h u) = toHom u

namespace GenericUnipotentChar

variable {H : Type u} {N : Type v} [Group H] [Group N] {act : H →* MulAut N}

/-- `FunLike` coercion from `GenericUnipotentChar act` to `N → Circle`. -/
instance instFunLike : FunLike (GenericUnipotentChar act) N Circle where
  coe ψ := ψ.toHom
  coe_injective ψ₁ ψ₂ h := by
    cases ψ₁
    cases ψ₂
    congr
    exact DFunLike.coe_injective h

/-- `MonoidHomClass` instance making every `GenericUnipotentChar act` a homomorphism `N →* Circle`.
-/
instance instMonoidHomClass : MonoidHomClass (GenericUnipotentChar act) N Circle where
  map_mul ψ := ψ.toHom.map_mul'
  map_one ψ := ψ.toHom.map_one'

/-- Coercing `ψ.toHom` agrees with applying `ψ`. -/
@[simp]
theorem toHom_apply (ψ : GenericUnipotentChar act) (u : N) : ψ.toHom u = ψ u := rfl

/-- `H`-invariance `ψ (act h u) = ψ u`. -/
@[simp, grind =]
theorem map_act (ψ : GenericUnipotentChar act) (h : H) (u : N) : ψ (act h u) = ψ u :=
  ψ.map_act' h u

/-- Every value `ψ u` has complex norm `1`. -/
theorem norm_coe (ψ : GenericUnipotentChar act) (u : N) : ‖(ψ u : ℂ)‖ = 1 :=
  Circle.norm_coe (ψ u)

/-- Complex conjugation of `(ψ u : ℂ)` equals `(ψ u⁻¹ : ℂ)`. -/
@[simp]
theorem star_coe (ψ : GenericUnipotentChar act) (u : N) : star (ψ u : ℂ) = (ψ u⁻¹ : ℂ) := by
  rw [map_inv, Circle.coe_inv_eq_conj, Complex.star_def]

/-- Trivial `H`-invariant unipotent character `1`. -/
noncomputable instance instOne : One (GenericUnipotentChar act) := ⟨⟨1, fun _ _ ↦ rfl⟩⟩

/-- Applying `1 : GenericUnipotentChar act` gives `1`. -/
@[simp]
theorem one_apply (u : N) : (1 : GenericUnipotentChar act) u = 1 := rfl

/-- Pointwise inverse generic unipotent character `u ↦ (ψ u)⁻¹`. -/
noncomputable instance instInv : Inv (GenericUnipotentChar act) where
  inv ψ :=
    { toHom :=
        { toFun := fun u ↦ (ψ u)⁻¹
          map_one' := by simp
          map_mul' := fun _ _ ↦ by rw [map_mul, mul_inv] }
      map_act' := fun h u ↦ congrArg Inv.inv (ψ.map_act h u) }

/-- Applying `ψ⁻¹` evaluates `(ψ u)⁻¹`. -/
@[simp]
theorem inv_apply (ψ : GenericUnipotentChar act) (u : N) : (ψ⁻¹) u = (ψ u)⁻¹ := rfl

end GenericUnipotentChar

section BesselCharacterExtension

variable {H : Type u} {N : Type v} [Group H] [Group N] {act : H →* MulAut N}

/-- Canonical unitary extension `besselChar ψ : BesselSemidirect H N act →* Circle` sending
`⟨h, u⟩ ↦ ψ u`. -/
def besselChar (ψ : GenericUnipotentChar act) : BesselSemidirect H N act →* Circle where
  toFun r := ψ r.unip
  map_one' := by simp
  map_mul' _ _ := by simp only [BesselSemidirect.mul_unip, map_mul, GenericUnipotentChar.map_act]

/-- `besselChar ψ` evaluates `ψ` on `r.unip`. -/
@[simp, grind =]
theorem besselChar_apply (ψ : GenericUnipotentChar act) (r : BesselSemidirect H N act) :
    besselChar ψ r = ψ r.unip := rfl

/-- Evaluating `besselChar ψ` on `⟨h, u⟩` gives `ψ u`. -/
@[simp]
theorem besselChar_mk (ψ : GenericUnipotentChar act) (h : H) (u : N) :
    besselChar ψ ⟨h, u⟩ = ψ u := rfl

/-- Identity law `besselChar ψ 1 = 1`. -/
theorem besselChar_one (ψ : GenericUnipotentChar act) : besselChar ψ 1 = 1 :=
  map_one (besselChar ψ)

/-- Multiplicativity law `besselChar ψ (r₁ * r₂) = besselChar ψ r₁ * besselChar ψ r₂`. -/
theorem besselChar_mul (ψ : GenericUnipotentChar act) (r₁ r₂ : BesselSemidirect H N act) :
    besselChar ψ (r₁ * r₂) = besselChar ψ r₁ * besselChar ψ r₂ :=
  map_mul (besselChar ψ) r₁ r₂

/-- Inversion law `besselChar ψ r⁻¹ = (besselChar ψ r)⁻¹`. -/
theorem besselChar_inv (ψ : GenericUnipotentChar act) (r : BesselSemidirect H N act) :
    besselChar ψ r⁻¹ = (besselChar ψ r)⁻¹ :=
  map_inv (besselChar ψ) r

/-- `besselChar ψ` is trivial on `inl H`. -/
theorem besselChar_inl (ψ : GenericUnipotentChar act) (h : H) :
    besselChar ψ (BesselSemidirect.inl act h) = 1 := by simp

/-- `besselChar ψ` restricts to `ψ` on `inr N`. -/
theorem besselChar_inr (ψ : GenericUnipotentChar act) (u : N) :
    besselChar ψ (BesselSemidirect.inr act u) = ψ u := by simp

/-- Unit complex norm `‖(besselChar ψ r : ℂ)‖ = 1`. -/
theorem norm_coe_besselChar (ψ : GenericUnipotentChar act) (r : BesselSemidirect H N act) :
    ‖(besselChar ψ r : ℂ)‖ = 1 :=
  Circle.norm_coe (besselChar ψ r)

/-- Continuity of `besselChar ψ` whenever `ψ` is continuous. -/
theorem continuous_besselChar [TopologicalSpace H] [TopologicalSpace N]
    (ψ : GenericUnipotentChar act) (hψ : Continuous ψ) : Continuous (besselChar ψ) :=
  hψ.comp BesselSemidirect.continuous_unip

/-- Uniqueness of the Bessel character extension trivial on `inl H` and extending `ψ` on `inr N`. -/
theorem besselChar_unique (ψ : GenericUnipotentChar act)
    (χ : BesselSemidirect H N act →* Circle)
    (hH : ∀ h : H, χ (BesselSemidirect.inl act h) = 1)
    (hN : ∀ u : N, χ (BesselSemidirect.inr act u) = ψ u) :
    χ = besselChar ψ := by
  refine DFunLike.ext χ (besselChar ψ) fun ⟨h, u⟩ ↦ ?_
  rw [← BesselSemidirect.inr_mul_inl h u, map_mul, hN u, hH h, mul_one]
  simp

/-- A character `ψ₀ : N →* Circle` extends to `BesselSemidirect H N act` trivially on `inl H` iff
`ψ₀` is `H`-invariant. -/
theorem exists_besselExtension_iff_map_act (ψ₀ : N →* Circle) :
    (∃ χ : BesselSemidirect H N act →* Circle,
      (∀ h : H, χ (BesselSemidirect.inl act h) = 1) ∧
        ∀ u : N, χ (BesselSemidirect.inr act u) = ψ₀ u) ↔
      ∀ (h : H) (u : N), ψ₀ (act h u) = ψ₀ u := by
  refine ⟨fun ⟨χ, hH, hN⟩ h u ↦ ?_, fun hinv ↦ ⟨besselChar ⟨ψ₀, hinv⟩,
    besselChar_inl ⟨ψ₀, hinv⟩, besselChar_inr ⟨ψ₀, hinv⟩⟩⟩
  rw [← hN (act h u), ← BesselSemidirect.inl_conj_inr h u, map_mul, map_mul, map_inv, hH h,
    one_mul, inv_one, mul_one, hN u]

end BesselCharacterExtension

/-- Trivial conjugation action `H →* MulAut Unit` in co-rank `1`. -/
def corankOneAct (H : Type u) [Group H] : H →* MulAut Unit := 1

/-- Canonical (trivial) unipotent character on `N = Unit` in co-rank `1`. -/
noncomputable def corankOneUnipChar (H : Type u) [Group H] :
    GenericUnipotentChar (corankOneAct H) := 1

/-- In co-rank `1` (`N = Unit`), `besselChar` is identically `1`. -/
@[simp] theorem corankOne_besselChar_eq_one (H : Type u) [Group H] :
    besselChar (corankOneUnipChar H) = 1 :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- In co-rank `1` (`N = Unit`), `BesselSemidirect H Unit (corankOneAct H) ≃* H`. -/
def corankOneEquiv (H : Type u) [Group H] :
    BesselSemidirect H Unit (corankOneAct H) ≃* H where
  toFun r := r.levi
  invFun h := ⟨h, ()⟩
  left_inv r := by
    cases r
    rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- In co-rank `1` (`N = Unit`), `toProductSubgroup` recovers `h ↦ (h, ιH h) ∈ H × G₂`. -/
theorem corankOne_toProductSubgroup_apply {H : Type u} {G₂ : Type w} [Group H] [Group G₂]
    (ιH : H →* G₂) (h : H) :
    BesselSemidirect.toProductSubgroup (act := corankOneAct H) ιH 1
      (fun _ _ ↦ by simp) ((corankOneEquiv H).symm h) = (h, ιH h) := by
  simp [corankOneEquiv]

/-! ### 3. Unitary Root-Half-Sum Identities and the Universal GGP Deficit Law -/

section RootModulusDeficit

/-- Positive-root sum coordinate `2ρ_{U_n, i} = n - 1 - 2i` along a split torus of `U_n`. -/
def unitaryTwoRho (n i : ℕ) : ℝ := (n : ℝ) - 1 - 2 * (i : ℝ)

/-- Weyl half-sum coordinate `ρ_{U_n, i} = (n - 1 - 2i) / 2` along a split torus of `U_n`. -/
noncomputable def unitaryRho (n i : ℕ) : ℝ := unitaryTwoRho n i / 2

/-- Relative `BC_r`-root multiplicity sum `4(r - 1 - i) + 2(n - 2r) + 2` on the `i`-th fundamental
coweight of a Hermitian unitary group `U_n(E/F)` of Witt rank `r` (`2r ≤ n`, `i < r`). -/
def unitaryRelRootMultSum (n r i : ℕ) : ℕ := 4 * (r - 1 - i) + 2 * (n - 2 * r) + 2

/-- Definitional expansion of `unitaryTwoRho`. -/
theorem unitaryTwoRho_def (n i : ℕ) : unitaryTwoRho n i = (n : ℝ) - 1 - 2 * (i : ℝ) := rfl

/-- Definitional expansion of `unitaryRho`. -/
theorem unitaryRho_def (n i : ℕ) : unitaryRho n i = ((n : ℝ) - 1 - 2 * (i : ℝ)) / 2 := rfl

/-- Doubling `unitaryRho n i` recovers `unitaryTwoRho n i`. -/
@[simp] theorem two_mul_unitaryRho (n i : ℕ) : 2 * unitaryRho n i = unitaryTwoRho n i := by
  rw [unitaryRho]
  ring

/-- Relative `BC_r`-root-multiplicity derivation of `2ρ_{U_n, i}` for `2r ≤ n` and `i < r`. -/
theorem unitaryRelRootMultSum_eq_two_mul_unitaryTwoRho {n r i : ℕ} (hr : 2 * r ≤ n)
    (hi : i < r) : (unitaryRelRootMultSum n r i : ℝ) = 2 * unitaryTwoRho n i := by
  have hri : i ≤ r - 1 := Nat.le_sub_one_of_lt hi
  have hr1 : 1 ≤ r := Nat.one_le_of_lt hi
  unfold unitaryRelRootMultSum unitaryTwoRho
  push_cast [hr, hri, hr1]
  ring

/-- Absolute Type-`A_{n-1}` derivation of `2ρ_{U_n, i} = |{j > i}| - |{j < i}|`. -/
theorem typeAPositiveRootDiff_eq_unitaryTwoRho {n : ℕ} (i : Fin n) :
    ((Finset.univ.filter fun j : Fin n ↦ i < j).card : ℝ) -
      ((Finset.univ.filter fun j : Fin n ↦ j < i).card : ℝ) = unitaryTwoRho n i.1 := by
  have hgt : (Finset.univ.filter fun j : Fin n ↦ i < j) = Finset.Ioi i := by
    ext j
    simp
  have hlt : (Finset.univ.filter fun j : Fin n ↦ j < i) = Finset.Iio i := by
    ext j
    simp
  rw [hgt, hlt, Fin.card_Ioi, Fin.card_Iio, unitaryTwoRho]
  have hn1 : 1 ≤ n := Nat.one_le_of_lt i.2
  have hi' : i.1 ≤ n - 1 := Nat.le_sub_one_of_lt i.2
  push_cast [hi', hn1]
  ring

/-- Weyl reflection antisymmetry `2ρ_{U_n, n - 1 - i} = -2ρ_{U_n, i}` for `i < n`. -/
theorem unitaryTwoRho_reflect {n i : ℕ} (hi : i < n) :
    unitaryTwoRho n (n - 1 - i) = -unitaryTwoRho n i := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hi
  have hi' : i ≤ n - 1 := Nat.le_sub_one_of_lt hi
  unfold unitaryTwoRho
  push_cast [hi', hn1]
  ring

/-- Co-rank-`1` GGP root-half-sum shift law: `ρ_{U_m, i} + ρ_{U_{m+1}, i} = 2ρ_{U_m, i} + 1/2`. -/
theorem corankOne_unitaryRho_add (m i : ℕ) :
    unitaryRho m i + unitaryRho (m + 1) i = unitaryTwoRho m i + 1 / 2 := by
  unfold unitaryRho unitaryTwoRho
  push_cast
  ring

/-- Odd co-rank-`(2k + 1)` GGP root-half-sum shift law:
`ρ_{U_m, i} + ρ_{U_{m+2k+1}, i} - k = 2ρ_{U_m, i} + 1/2`. -/
theorem corankOdd_unitaryRho_add_sub (m k i : ℕ) :
    unitaryRho m i + unitaryRho (m + 2 * k + 1) i - (k : ℝ) = unitaryTwoRho m i + 1 / 2 := by
  unfold unitaryRho unitaryTwoRho
  push_cast
  ring

/-- Cartan-shell Haar volume exponent `⟨2ρ_{U_m}, λ⟩ = ∑_{i=0}^{r-1} (m - 1 - 2i) λ_i`. -/
def cartanHaarExponent (m : ℕ) {r : ℕ} (lam : Fin r → ℤ) : ℝ :=
  ∑ i : Fin r, unitaryTwoRho m i.1 * (lam i : ℝ)

/-- Harish-Chandra `Ξ`-decay exponent `⟨ρ_{U_n}, λ⟩ = ∑_{i=0}^{r-1} ((n - 1 - 2i)/2) λ_i`. -/
noncomputable def xiDecayExponent (n : ℕ) {r : ℕ} (lam : Fin r → ℤ) : ℝ :=
  ∑ i : Fin r, unitaryRho n i.1 * (lam i : ℝ)

/-- Parabolic unipotent Bessel half-modulus pairing `k ∑_{i=0}^{r-1} λ_i` for `P_{2k+1}`. -/
def besselUnipotentHalfModulus (k : ℕ) {r : ℕ} (lam : Fin r → ℤ) : ℝ :=
  ∑ i : Fin r, (k : ℝ) * (lam i : ℝ)

/-- Net GGP exponential decay exponent
`Δ_{GGP}(m, k; λ) = ⟨ρ_{U_m} + ρ_{U_{m+2k+1}} - k·1 - 2ρ_{U_m}, λ⟩`. -/
noncomputable def ggpNetDecayExponent (m k : ℕ) {r : ℕ} (lam : Fin r → ℤ) : ℝ :=
  xiDecayExponent m lam + xiDecayExponent (m + 2 * k + 1) lam -
    besselUnipotentHalfModulus k lam - cartanHaarExponent m lam

/-- In co-rank `1` (`k = 0`), the unipotent Bessel half-modulus vanishes. -/
@[simp]
theorem besselUnipotentHalfModulus_zero {r : ℕ} (lam : Fin r → ℤ) :
    besselUnipotentHalfModulus 0 lam = 0 := by simp [besselUnipotentHalfModulus]

/-- Co-rank-`1` specialization of `ggpNetDecayExponent`. -/
theorem ggpNetDecayExponent_zero_corank (m : ℕ) {r : ℕ} (lam : Fin r → ℤ) :
    ggpNetDecayExponent m 0 lam =
      xiDecayExponent m lam + xiDecayExponent (m + 1) lam - cartanHaarExponent m lam := by
  simp [ggpNetDecayExponent]

/-- **Universal GGP Root-Modulus Deficit Law** (Gan–Gross–Prasad, Harris, Liu):
`ggpNetDecayExponent m k λ = (1 / 2) ∑_{i=0}^{r-1} λ_i`. -/
theorem ggpNetDecayExponent_eq_half_sum (m k : ℕ) {r : ℕ} (lam : Fin r → ℤ) :
    ggpNetDecayExponent m k lam = (1 / 2 : ℝ) * ∑ i : Fin r, (lam i : ℝ) := by
  unfold ggpNetDecayExponent xiDecayExponent besselUnipotentHalfModulus cartanHaarExponent
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hshift := corankOdd_unitaryRho_add_sub m k i.1
  linear_combination (lam i : ℝ) * hshift

/-- Independence of `ggpNetDecayExponent` from `m` and `k`. -/
theorem ggpNetDecayExponent_indep_of_dims (m₁ k₁ m₂ k₂ : ℕ) {r : ℕ} (lam : Fin r → ℤ) :
    ggpNetDecayExponent m₁ k₁ lam = ggpNetDecayExponent m₂ k₂ lam := by
  rw [ggpNetDecayExponent_eq_half_sum, ggpNetDecayExponent_eq_half_sum]

/-- `ggpNetDecayExponent` vanishes at `λ = 0`. -/
@[simp]
theorem ggpNetDecayExponent_zero (m k r : ℕ) : ggpNetDecayExponent m k (0 : Fin r → ℤ) = 0 := by
  simp [ggpNetDecayExponent_eq_half_sum]

/-- Additivity of `ggpNetDecayExponent` in `λ`. -/
theorem ggpNetDecayExponent_add (m k : ℕ) {r : ℕ} (lam₁ lam₂ : Fin r → ℤ) :
    ggpNetDecayExponent m k (lam₁ + lam₂) =
      ggpNetDecayExponent m k lam₁ + ggpNetDecayExponent m k lam₂ := by
  simp only [ggpNetDecayExponent_eq_half_sum, Pi.add_apply, Int.cast_add, Finset.sum_add_distrib,
    mul_add]

/-- Dominant coweight predicate `λ_0 ≥ λ_1 ≥ … ≥ λ_{r-1} ≥ 0`. -/
def IsDominantCoweight {r : ℕ} (lam : Fin r → ℤ) : Prop :=
  Antitone lam ∧ ∀ i : Fin r, 0 ≤ lam i

/-- The zero coweight is dominant. -/
theorem isDominantCoweight_zero (r : ℕ) : IsDominantCoweight (0 : Fin r → ℤ) :=
  ⟨antitone_const, fun _ ↦ le_rfl⟩

/-- Any constant nonnegative coweight is dominant. -/
theorem isDominantCoweight_const (r : ℕ) {c : ℤ} (hc : 0 ≤ c) :
    IsDominantCoweight (fun _ : Fin r ↦ c) :=
  ⟨antitone_const, fun _ ↦ hc⟩

/-- Nonnegativity of `cartanHaarExponent` on dominant coweights when `2r ≤ m`. -/
theorem cartanHaarExponent_nonneg_of_dominant {m r : ℕ} (hm : 2 * r ≤ m) {lam : Fin r → ℤ}
    (hdom : IsDominantCoweight lam) : 0 ≤ cartanHaarExponent m lam := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (by exact_mod_cast hdom.2 i)
  unfold unitaryTwoRho
  have hi : (i.1 : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast i.2
  have hm' : 2 * (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

/-- Nonnegativity of `xiDecayExponent` on dominant coweights when `2r ≤ n`. -/
theorem xiDecayExponent_nonneg_of_dominant {n r : ℕ} (hn : 2 * r ≤ n) {lam : Fin r → ℤ}
    (hdom : IsDominantCoweight lam) : 0 ≤ xiDecayExponent n lam := by
  have h2 := cartanHaarExponent_nonneg_of_dominant hn hdom
  have hrel : cartanHaarExponent n lam = 2 * xiDecayExponent n lam := by
    unfold cartanHaarExponent xiDecayExponent
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [unitaryRho]
    ring
  linarith

/-- Nonnegativity `0 ≤ ggpNetDecayExponent m k λ` on nonnegative coweights. -/
theorem ggpNetDecayExponent_nonneg (m k : ℕ) {r : ℕ} {lam : Fin r → ℤ}
    (hnn : ∀ i : Fin r, 0 ≤ lam i) : 0 ≤ ggpNetDecayExponent m k lam := by
  rw [ggpNetDecayExponent_eq_half_sum]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ by exact_mod_cast hnn i)

/-- **Uniform Integrality Gap**: every nonzero nonnegative integral coweight satisfies
`1 / 2 ≤ ggpNetDecayExponent m k λ`. -/
theorem half_le_ggpNetDecayExponent_of_ne_zero (m k : ℕ) {r : ℕ} {lam : Fin r → ℤ}
    (hnn : ∀ i : Fin r, 0 ≤ lam i) (hne : lam ≠ 0) :
    (1 / 2 : ℝ) ≤ ggpNetDecayExponent m k lam := by
  rcases Function.ne_iff.mp hne with ⟨i₀, hi₀⟩
  have h0 : 0 < lam i₀ := lt_of_le_of_ne (hnn i₀) (Ne.symm hi₀)
  have hsum_int : (1 : ℤ) ≤ ∑ i : Fin r, lam i :=
    le_trans (by omega : (1 : ℤ) ≤ lam i₀)
      (Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ i₀))
  have hsum_real : (1 : ℝ) ≤ ∑ i : Fin r, (lam i : ℝ) := by exact_mod_cast hsum_int
  rw [ggpNetDecayExponent_eq_half_sum]
  linarith

/-- **Strict Positivity of `ggpNetDecayExponent`** (Liu Lemma 2.2) on nonzero dominant shells. -/
theorem ggpNetDecayExponent_pos_of_dominant (m k : ℕ) {r : ℕ} {lam : Fin r → ℤ}
    (hdom : IsDominantCoweight lam) (hne : lam ≠ 0) :
    0 < ggpNetDecayExponent m k lam := by
  have hgap := half_le_ggpNetDecayExponent_of_ne_zero m k hdom.2 hne
  linarith

/-- Two-sided equivalence between `ggpNetDecayExponent` and the top coordinate `λ_0` (`r > 0`). -/
theorem ggpNetDecayExponent_bounds_of_dominant (m k : ℕ) {r : ℕ} (hr : 0 < r)
    {lam : Fin r → ℤ} (hdom : IsDominantCoweight lam) :
    (1 / 2 : ℝ) * (lam ⟨0, hr⟩ : ℝ) ≤ ggpNetDecayExponent m k lam ∧
      ggpNetDecayExponent m k lam ≤ ((r : ℝ) / 2) * (lam ⟨0, hr⟩ : ℝ) := by
  rw [ggpNetDecayExponent_eq_half_sum]
  let i0 : Fin r := ⟨0, hr⟩
  constructor
  · have hle : (lam i0 : ℝ) ≤ ∑ i : Fin r, (lam i : ℝ) :=
      Finset.single_le_sum (f := fun i : Fin r ↦ (lam i : ℝ))
        (fun i _ ↦ by exact_mod_cast hdom.2 i) (Finset.mem_univ i0)
    linarith
  · have hle : ∑ i : Fin r, (lam i : ℝ) ≤ ∑ _i : Fin r, (lam i0 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ by exact_mod_cast hdom.1 (Fin.le_def.mpr (Nat.zero_le i.1))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    linarith

/-- Exact `q`-power Cartan-shell product identity (`q > 0`). -/
theorem q_rpow_ggpShellProduct (m k : ℕ) {r : ℕ} (lam : Fin r → ℤ) {q : ℝ} (hq : 0 < q) :
    q ^ cartanHaarExponent m lam * q ^ (-xiDecayExponent m lam) *
        (q ^ besselUnipotentHalfModulus k lam * q ^ (-xiDecayExponent (m + 2 * k + 1) lam)) =
      q ^ (-ggpNetDecayExponent m k lam) := by
  rw [← Real.rpow_add hq, ← Real.rpow_add hq, ← Real.rpow_add hq]
  congr 1
  unfold ggpNetDecayExponent
  ring

end RootModulusDeficit

/-! ### 4. Tempered Margin $\theta_1 + \theta_2 < 1/2$ and Cartan-Shell Summability -/

section ThetaTemperedMargin

/-- Net Cartan-shell growth-minus-decay `q`-exponent under Satake bounds `|α_i| ≤ q^{θ₁}` on `U_m`
and `|β_j| ≤ q^{θ₂}` on `U_{m+2k+1}`. -/
noncomputable def satakeShellGrowthExponent (m k : ℕ) (θ₁ θ₂ : ℝ) {r : ℕ}
    (lam : Fin r → ℤ) : ℝ :=
  cartanHaarExponent m lam + (-xiDecayExponent m lam + θ₁ * ∑ i : Fin r, (lam i : ℝ)) +
    (besselUnipotentHalfModulus k lam - xiDecayExponent (m + 2 * k + 1) lam +
      θ₂ * ∑ i : Fin r, (lam i : ℝ))

/-- **Universal `θ`-Tempered Shell Balance**:
`satakeShellGrowthExponent m k θ₁ θ₂ λ = (θ₁ + θ₂ - 1 / 2) ∑_{i=0}^{r-1} λ_i`. -/
theorem satakeShellGrowthExponent_eq (m k : ℕ) (θ₁ θ₂ : ℝ) {r : ℕ} (lam : Fin r → ℤ) :
    satakeShellGrowthExponent m k θ₁ θ₂ lam =
      (θ₁ + θ₂ - 1 / 2) * ∑ i : Fin r, (lam i : ℝ) := by
  have hggp := ggpNetDecayExponent_eq_half_sum m k lam
  unfold satakeShellGrowthExponent
  unfold ggpNetDecayExponent at hggp
  linear_combination -hggp

/-- Tempered specialization (`θ₁ = θ₂ = 0`): equals `-ggpNetDecayExponent m k λ`. -/
@[simp]
theorem satakeShellGrowthExponent_tempered (m k : ℕ) {r : ℕ} (lam : Fin r → ℤ) :
    satakeShellGrowthExponent m k 0 0 lam = -ggpNetDecayExponent m k lam := by
  rw [satakeShellGrowthExponent_eq, ggpNetDecayExponent_eq_half_sum]
  ring

/-- Uniform negative gap `satakeShellGrowthExponent ≤ θ₁ + θ₂ - 1 / 2` on nonzero nonnegative
integral coweights whenever `θ₁ + θ₂ < 1 / 2`. -/
theorem satakeShellGrowthExponent_le_of_lt_half (m k : ℕ) {θ₁ θ₂ : ℝ} (hθ : θ₁ + θ₂ < 1 / 2)
    {r : ℕ} {lam : Fin r → ℤ} (hnn : ∀ i : Fin r, 0 ≤ lam i) (hne : lam ≠ 0) :
    satakeShellGrowthExponent m k θ₁ θ₂ lam ≤ θ₁ + θ₂ - 1 / 2 := by
  have hgap := half_le_ggpNetDecayExponent_of_ne_zero m k hnn hne
  rw [ggpNetDecayExponent_eq_half_sum] at hgap
  have hsum : (1 : ℝ) ≤ ∑ i : Fin r, (lam i : ℝ) := by linarith
  rw [satakeShellGrowthExponent_eq]
  nlinarith

/-- Strict exponential decay (`satakeShellGrowthExponent < 0`) on nonzero dominant shells whenever
`θ₁ + θ₂ < 1 / 2`. -/
theorem satakeShellGrowthExponent_neg_of_lt_half (m k : ℕ) {θ₁ θ₂ : ℝ} (hθ : θ₁ + θ₂ < 1 / 2)
    {r : ℕ} {lam : Fin r → ℤ} (hdom : IsDominantCoweight lam) (hne : lam ≠ 0) :
    satakeShellGrowthExponent m k θ₁ θ₂ lam < 0 := by
  have hle := satakeShellGrowthExponent_le_of_lt_half m k hθ hdom.2 hne
  linarith

/-- Specialization to the Kim–Sarnak bound `θ₁ = θ₂ = 7 / 64 < 1 / 4`, giving `-(9 / 32) ∑_i λ_i`.
-/
theorem satakeShellGrowthExponent_kimSarnak (m k : ℕ) {r : ℕ} (lam : Fin r → ℤ) :
    satakeShellGrowthExponent m k (7 / 64) (7 / 64) lam =
      -(9 / 32 : ℝ) * ∑ i : Fin r, (lam i : ℝ) := by
  rw [satakeShellGrowthExponent_eq]
  ring

/-- Harish-Chandra `Ξ^{1 - 2σ}`-scaled shell exponent (Harris §2.2, Liu Lemma 2.2). -/
noncomputable def xiPowerShellGrowthExponent (m k : ℕ) (σ₁ σ₂ : ℝ) {r : ℕ}
    (lam : Fin r → ℤ) : ℝ :=
  cartanHaarExponent m lam - (1 - 2 * σ₁) * xiDecayExponent m lam +
    besselUnipotentHalfModulus k lam - (1 - 2 * σ₂) * xiDecayExponent (m + 2 * k + 1) lam

/-- Decomposition of `xiPowerShellGrowthExponent` into `-ggpNetDecayExponent` plus `2σ_j` shifts. -/
theorem xiPowerShellGrowthExponent_eq (m k : ℕ) (σ₁ σ₂ : ℝ) {r : ℕ} (lam : Fin r → ℤ) :
    xiPowerShellGrowthExponent m k σ₁ σ₂ lam =
      -ggpNetDecayExponent m k lam + 2 * σ₁ * xiDecayExponent m lam +
        2 * σ₂ * xiDecayExponent (m + 2 * k + 1) lam := by
  unfold xiPowerShellGrowthExponent ggpNetDecayExponent
  ring

/-- Upper bound for `xiPowerShellGrowthExponent` in co-rank `1` (`k = 0`, `m ≥ 1`). -/
theorem xiPowerShellGrowthExponent_corankOne_le {m : ℕ} (_hm : 1 ≤ m) {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) {r : ℕ} {lam : Fin r → ℤ}
    (hnn : ∀ i : Fin r, 0 ≤ lam i) :
    xiPowerShellGrowthExponent m 0 σ₁ σ₂ lam ≤
      (((m : ℝ) - 1) * σ₁ + (m : ℝ) * σ₂ - 1 / 2) * ∑ i : Fin r, (lam i : ℝ) := by
  rw [xiPowerShellGrowthExponent_eq, ggpNetDecayExponent_eq_half_sum]
  simp only [Nat.mul_zero, Nat.add_zero]
  have h1 : 2 * σ₁ * xiDecayExponent m lam ≤ ((m : ℝ) - 1) * σ₁ * ∑ i : Fin r, (lam i : ℝ) := by
    unfold xiDecayExponent
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlam : (0 : ℝ) ≤ (lam i : ℝ) := by exact_mod_cast hnn i
    have hrho : 2 * unitaryRho m i.1 ≤ (m : ℝ) - 1 := by
      rw [two_mul_unitaryRho, unitaryTwoRho]
      have hi : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
      linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho hσ₁) hlam
    linarith
  have h2 : 2 * σ₂ * xiDecayExponent (m + 1) lam ≤ (m : ℝ) * σ₂ * ∑ i : Fin r, (lam i : ℝ) := by
    unfold xiDecayExponent
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlam : (0 : ℝ) ≤ (lam i : ℝ) := by exact_mod_cast hnn i
    have hrho : 2 * unitaryRho (m + 1) i.1 ≤ (m : ℝ) := by
      rw [two_mul_unitaryRho, unitaryTwoRho]
      push_cast
      have hi : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
      linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho hσ₂) hlam
    linarith
  linarith

private theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) : 1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have hxa : 0 ≤ x a := hx a (Finset.mem_cons_self a s)
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ hx i (Finset.mem_cons.mpr (Or.inr hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hxs
    have hprod : (1 + x a) * (1 + ∑ i ∈ s, x i) ≤ (1 + x a) * ∏ i ∈ s, (1 + x i) :=
      mul_le_mul_of_nonneg_left (ih hxs) (by linarith)
    nlinarith

private theorem prod_pow_eq_pow_sum_fin {r : ℕ} (c : ℝ) (lam : Fin r → ℕ) :
    ∏ i : Fin r, c ^ lam i = c ^ (∑ i : Fin r, lam i) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Fin.prod_univ_succ, Fin.sum_univ_succ, pow_add, ih]

private theorem summable_one_add_pow_mul_geometric (d : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ d * c ^ n) := by
  have hnorm : ‖c‖ < 1 := by
    rw [Real.norm_of_nonneg hc0]
    exact hc1
  have hsum : Summable (fun n : ℕ ↦
      ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * ((n : ℝ) ^ k * c ^ n)) :=
    summable_sum fun k _ ↦
      (summable_pow_mul_geometric_of_norm_lt_one k hnorm).mul_left (d.choose k : ℝ)
  refine hsum.congr fun n ↦ ?_
  rw [add_comm (1 : ℝ) (n : ℝ), add_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem summable_prod_fin_nat {r : ℕ} {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf : Summable f) : Summable (fun lam : Fin r → ℕ ↦ ∏ i : Fin r, f (lam i)) := by
  induction r with
  | zero => exact (hasSum_fintype _).summable
  | succ r ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (r + 1) ↦ ℕ)).summable_iff]
    have hcomp : ((fun lam : Fin (r + 1) → ℕ ↦ ∏ i : Fin (r + 1), f (lam i)) ∘
        Fin.consEquiv (fun _ : Fin (r + 1) ↦ ℕ)) =
        fun p : ℕ × (Fin r → ℕ) ↦ f p.1 * ∏ i : Fin r, f (p.2 i) := by
      ext ⟨a, tail⟩
      simp [Fin.prod_univ_succ]
    rw [hcomp]
    exact Summable.mul_of_nonneg hf ih hf_nn (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hf_nn _)

/-- **Absolute Summability of the Polynomial-Weighted `θ`-Tempered Cartan-Shell Majorant**:
converges over `Fin r → ℕ` whenever `1 < q` and `θ₁ + θ₂ < 1 / 2`. -/
theorem summable_poly_mul_satakeShell_of_lt_half (m k r d : ℕ) {q θ₁ θ₂ : ℝ} (hq : 1 < q)
    (hθ : θ₁ + θ₂ < 1 / 2) :
    Summable (fun lam : Fin r → ℕ ↦
      (1 + ∑ i : Fin r, (lam i : ℝ)) ^ d *
        q ^ satakeShellGrowthExponent m k θ₁ θ₂ (fun i ↦ (lam i : ℤ))) := by
  have hq0 : 0 < q := by linarith
  let c : ℝ := q ^ (θ₁ + θ₂ - 1 / 2)
  have hc0 : 0 ≤ c := Real.rpow_nonneg hq0.le _
  have hc1 : c < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  let f : ℕ → ℝ := fun n ↦ (1 + (n : ℝ)) ^ d * c ^ n
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦
    mul_nonneg (pow_nonneg (by positivity) d) (pow_nonneg hc0 n)
  have hprod_sum : Summable (fun lam : Fin r → ℕ ↦ ∏ i : Fin r, f (lam i)) :=
    summable_prod_fin_nat hf_nn (summable_one_add_pow_mul_geometric d hc0 hc1)
  refine Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (pow_nonneg (by positivity) d) (Real.rpow_nonneg hq0.le _))
    (fun lam ↦ ?_) hprod_sum
  rw [satakeShellGrowthExponent_eq]
  simp only [Int.cast_natCast]
  have hpow_le : (1 + ∑ i : Fin r, (lam i : ℝ)) ^ d ≤ ∏ i : Fin r, (1 + (lam i : ℝ)) ^ d := by
    rw [Finset.prod_pow]
    exact pow_le_pow_left₀ (by positivity)
      (one_add_sum_le_prod_one_add Finset.univ fun i _ ↦ Nat.cast_nonneg (lam i)) d
  have hq_eq : q ^ ((θ₁ + θ₂ - 1 / 2) * ∑ i : Fin r, (lam i : ℝ)) = ∏ i : Fin r, c ^ lam i := by
    have hcast : ∑ i : Fin r, (lam i : ℝ) = ((∑ i : Fin r, lam i : ℕ) : ℝ) :=
      (Nat.cast_sum Finset.univ lam).symm
    rw [hcast, Real.rpow_mul hq0.le, Real.rpow_natCast, ← prod_pow_eq_pow_sum_fin]
  dsimp only [f]
  rw [hq_eq, Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right hpow_le (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hc0 _)

/-- Tempered specialization (`θ₁ = θ₂ = 0`) of polynomial-weighted Cartan-shell summability. -/
theorem summable_poly_mul_temperedGgpShell (m k r d : ℕ) {q : ℝ} (hq : 1 < q) :
    Summable (fun lam : Fin r → ℕ ↦
      (1 + ∑ i : Fin r, (lam i : ℝ)) ^ d *
        q ^ (-ggpNetDecayExponent m k (fun i ↦ (lam i : ℤ)))) := by
  refine (summable_poly_mul_satakeShell_of_lt_half m k r d hq
    (show (0 : ℝ) + 0 < 1 / 2 by norm_num)).congr fun lam ↦ ?_
  rw [satakeShellGrowthExponent_tempered]

end ThetaTemperedMargin

/-! ### 5. Block-Unitary Embedding, Non-Abelian Heisenberg Witness, and Sharpness -/

section BlockUnitaryEmbedding

/-- Explicit co-rank-`1` Gross–Prasad block-diagonal unitary embedding `U(m) →* U(m + 1)` sending
`U` to `diag(U, 1)`. -/
def embedUnitaryCorankOne (m : ℕ) :
    Matrix.unitaryGroup (Fin m) ℂ →* Matrix.unitaryGroup (Fin (m + 1)) ℂ where
  toFun U :=
    ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (U : Matrix (Fin m) (Fin m) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)),
      Matrix.submatrix_equiv_mem_unitary.mpr
        (Matrix.fromBlocks_zero_zero_mem_unitaryGroup_iff.mpr ⟨U.2, one_mem _⟩)⟩
  map_one' := Subtype.ext (by simp [Matrix.fromBlocks_one])
  map_mul' _ _ := Subtype.ext (by
    simp only [Matrix.reindex_apply, Submonoid.coe_mul, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add])

/-- Underlying `(m + 1) × (m + 1)` complex matrix of `embedUnitaryCorankOne m U`. -/
theorem coe_embedUnitaryCorankOne (m : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (embedUnitaryCorankOne m U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (U : Matrix (Fin m) (Fin m) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) :=
  rfl

/-- Top-left `m × m` block entry of `embedUnitaryCorankOne m U`. -/
@[simp] theorem embedUnitaryCorankOne_apply_castSucc_castSucc (m : ℕ)
    (U : Matrix.unitaryGroup (Fin m) ℂ) (i j : Fin m) :
    (embedUnitaryCorankOne m U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i.castSucc j.castSucc =
      (U : Matrix (Fin m) (Fin m) ℂ) i j := by simp [coe_embedUnitaryCorankOne]

/-- Top-right off-diagonal entry of `embedUnitaryCorankOne m U` vanishes. -/
@[simp] theorem embedUnitaryCorankOne_apply_castSucc_last (m : ℕ)
    (U : Matrix.unitaryGroup (Fin m) ℂ) (i : Fin m) :
    (embedUnitaryCorankOne m U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i.castSucc (Fin.last m) =
      0 := by simp [coe_embedUnitaryCorankOne]

/-- Bottom-left off-diagonal entry of `embedUnitaryCorankOne m U` vanishes. -/
@[simp] theorem embedUnitaryCorankOne_apply_last_castSucc (m : ℕ)
    (U : Matrix.unitaryGroup (Fin m) ℂ) (j : Fin m) :
    (embedUnitaryCorankOne m U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (Fin.last m) j.castSucc =
      0 := by simp [coe_embedUnitaryCorankOne]

/-- Bottom-right `(m, m)` corner entry of `embedUnitaryCorankOne m U` is `1`. -/
@[simp] theorem embedUnitaryCorankOne_apply_last_last (m : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (embedUnitaryCorankOne m U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (Fin.last m) (Fin.last m) =
      1 := by simp [coe_embedUnitaryCorankOne]

/-- Injectivity of `embedUnitaryCorankOne m`. -/
theorem embedUnitaryCorankOne_injective (m : ℕ) :
    Function.Injective (embedUnitaryCorankOne m) := fun _ _ h ↦
  Subtype.ext (Matrix.ext fun i j ↦ by
    simpa only [embedUnitaryCorankOne_apply_castSucc_castSucc] using
      congrFun (congrFun (congrArg Subtype.val h) i.castSucc) j.castSucc)

/-- Continuity of `embedUnitaryCorankOne m`. -/
@[fun_prop]
theorem continuous_embedUnitaryCorankOne (m : ℕ) : Continuous (embedUnitaryCorankOne m) := by
  rw [continuous_induced_rng]
  refine continuous_matrix fun p q ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) p
  · refine Fin.lastCases ?_ (fun j ↦ ?_) q
    · simpa only [Function.comp_def, embedUnitaryCorankOne_apply_last_last] using continuous_const
    · simpa only [Function.comp_def, embedUnitaryCorankOne_apply_last_castSucc] using
        continuous_const
  · refine Fin.lastCases ?_ (fun j ↦ ?_) q
    · simpa only [Function.comp_def, embedUnitaryCorankOne_apply_castSucc_last] using
        continuous_const
    · simp only [Function.comp_def, embedUnitaryCorankOne_apply_castSucc_castSucc]
      exact (continuous_apply_apply i j).comp continuous_subtype_val

/-- Determinant preservation `det(diag(U, 1)) = det(U)`. -/
@[simp]
theorem det_embedUnitaryCorankOne (m : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (embedUnitaryCorankOne m U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det =
      (U : Matrix (Fin m) (Fin m) ℂ).det := by
  rw [coe_embedUnitaryCorankOne, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

/-- Trace shift `tr(diag(U, 1)) = tr(U) + 1`. -/
@[simp]
theorem trace_embedUnitaryCorankOne (m : ℕ) (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (embedUnitaryCorankOne m U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).trace =
      (U : Matrix (Fin m) (Fin m) ℂ).trace + 1 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_castSucc,
    embedUnitaryCorankOne_apply_castSucc_castSucc, embedUnitaryCorankOne_apply_last_last]

/-- **Geometric Stabilizer Characterization**: `A ∈ U(m + 1)` lies in `(embedUnitaryCorankOne m)`'s
range iff `A` fixes `e_m`. -/
theorem mem_range_embedUnitaryCorankOne_iff {m : ℕ}
    {A : Matrix.unitaryGroup (Fin (m + 1)) ℂ} :
    A ∈ (embedUnitaryCorankOne m).range ↔
      A.1 *ᵥ Pi.single (Fin.last m) 1 = Pi.single (Fin.last m) 1 := by
  refine ⟨?_, fun hA ↦ ?_⟩
  · rintro ⟨U, rfl⟩
    ext p
    refine Fin.lastCases ?_ (fun i ↦ ?_) p
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.castSucc_ne_last]
  · have hcol (p : Fin (m + 1)) :
        A.1 p (Fin.last m) = (Pi.single (Fin.last m) 1 : Fin (m + 1) → ℂ) p := by
      simpa [Matrix.mulVec_single_one] using congrFun hA p
    have hrow (j : Fin m) : A.1 (Fin.last m) j.castSucc = 0 := by
      have hunit := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp A.2) (Fin.last m))
        j.castSucc
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply] at hunit
      simpa [Matrix.conjTranspose_apply, hcol, Pi.single_apply, apply_ite (star : ℂ → ℂ),
        ite_mul, Matrix.one_apply, (Fin.castSucc_ne_last j).symm] using hunit
    let Umat : Matrix (Fin m) (Fin m) ℂ := fun i j ↦ A.1 i.castSucc j.castSucc
    have hAU : A.1 = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks Umat 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      ext p q
      refine Fin.lastCases ?_ (fun i ↦ ?_) p
      · refine Fin.lastCases ?_ (fun j ↦ ?_) q
        · simpa using hcol (Fin.last m)
        · simpa using hrow j
      · refine Fin.lastCases ?_ (fun j ↦ ?_) q
        · simpa [Pi.single_eq_of_ne (Fin.castSucc_ne_last i)] using hcol i.castSucc
        · simp [Umat]
          rfl
    have hU : Umat ∈ Matrix.unitaryGroup (Fin m) ℂ :=
      ((Matrix.reindex_fromBlocks_zero_zero_mem_unitaryGroup_iff finSumFinEquiv).mp
        (hAU ▸ A.2)).1
    exact ⟨⟨Umat, hU⟩, Subtype.ext hAU.symm⟩

/-- **Diagonal Torus Compatibility**: `embedUnitaryCorankOne m` sends `TauCeti.unitaryTorusDiag m θ`
to `TauCeti.unitaryTorusDiag (m + 1) (Fin.snoc θ 0)`. -/
@[simp]
theorem embedUnitaryCorankOne_unitaryTorusDiag (m : ℕ) (θ : Fin m → ℝ) :
    embedUnitaryCorankOne m (TauCeti.unitaryTorusDiag m θ) =
      TauCeti.unitaryTorusDiag (m + 1) (Fin.snoc θ 0) := by
  refine Subtype.ext (Matrix.ext fun p q ↦ ?_)
  refine Fin.lastCases ?_ (fun i ↦ ?_) p
  · refine Fin.lastCases ?_ (fun j ↦ ?_) q
    · simp [TauCeti.coe_unitaryTorusDiag]
    · simp [TauCeti.coe_unitaryTorusDiag, (Fin.castSucc_ne_last j).symm]
  · refine Fin.lastCases ?_ (fun j ↦ ?_) q
    · simp [TauCeti.coe_unitaryTorusDiag, Fin.castSucc_ne_last]
    · by_cases hij : i = j
      · subst hij
        simp [TauCeti.coe_unitaryTorusDiag]
      · have hcs : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_inj.mp h)
        simp [TauCeti.coe_unitaryTorusDiag, hij, hcs]

/-- Euclidean operator norm preservation for `embedUnitaryCorankOne m U` on `ℂ^{m+1}`. -/
theorem norm_toLinearIsometryEquiv_embedUnitaryCorankOne (m : ℕ)
    (U : Matrix.unitaryGroup (Fin m) ℂ) (x : EuclideanSpace ℂ (Fin (m + 1))) :
    ‖Matrix.UnitaryGroup.toLinearIsometryEquiv (embedUnitaryCorankOne m U) x‖ = ‖x‖ :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv (embedUnitaryCorankOne m U)).norm_map x

/-- Isometric subspace inclusion `ℂ^m →ₗᵢ[ℂ] ℂ^{m+1}` appending `0` at `Fin.last m`. -/
noncomputable def embedEuclideanCorankOne (m : ℕ) :
    EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 1)) where
  toFun v := WithLp.toLp 2 (Fin.snoc v.ofLp 0)
  map_add' v w := by
    ext p
    exact Fin.lastCases (by simp) (fun _ ↦ by simp) p
  map_smul' c v := by
    ext p
    exact Fin.lastCases (by simp) (fun _ ↦ by simp) p
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_castSucc]
    simp

/-- `embedEuclideanCorankOne m` preserves the Euclidean norm identically. -/
theorem norm_embedEuclideanCorankOne (m : ℕ) (v : EuclideanSpace ℂ (Fin m)) :
    ‖embedEuclideanCorankOne m v‖ = ‖v‖ :=
  (embedEuclideanCorankOne m).norm_map v

/-- Equivariance of `embedEuclideanCorankOne m` under `U ∈ U(m)` and `embedUnitaryCorankOne m U`. -/
theorem toLinearIsometryEquiv_embedUnitaryCorankOne_embedEuclidean (m : ℕ)
    (U : Matrix.unitaryGroup (Fin m) ℂ) (v : EuclideanSpace ℂ (Fin m)) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv (embedUnitaryCorankOne m U)
        (embedEuclideanCorankOne m v) =
      embedEuclideanCorankOne m (Matrix.UnitaryGroup.toLinearIsometryEquiv U v) := by
  ext p
  refine Fin.lastCases ?_ (fun i ↦ ?_) p
  · simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, embedEuclideanCorankOne,
      Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  · simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, embedEuclideanCorankOne,
      Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- Diagonal Gross–Prasad co-rank-`1` subgroup homomorphism `U ↦ (U, diag(U, 1))`. -/
def grossPrasadDiagCorankOne (m : ℕ) :
    Matrix.unitaryGroup (Fin m) ℂ →*
      Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin (m + 1)) ℂ :=
  MonoidHom.prod (MonoidHom.id _) (embedUnitaryCorankOne m)

/-- Injectivity of `grossPrasadDiagCorankOne m`. -/
theorem grossPrasadDiagCorankOne_injective (m : ℕ) :
    Function.Injective (grossPrasadDiagCorankOne m) := fun _ _ h ↦ congrArg Prod.fst h

end BlockUnitaryEmbedding

section HeisenbergBesselWitness

/-- Non-abelian 2-step nilpotent Heisenberg unipotent radical `N_{Heis}` of the co-rank-`3`
(`k = 1`, `U_1 ⊂ U_4`) Gan–Gross–Prasad parabolic `P_3 ⊂ U_4`. -/
@[ext]
structure BesselHeisenbergRad where
  /-- Complex coordinate pairing the isotropic flag line with `V_0`. -/
  w : ℂ
  /-- Real coordinate pairing the isotropic flag line with `L_0`. -/
  z : ℝ
  /-- Central skew-Hermitian commutator coordinate. -/
  t : ℝ

namespace BesselHeisenbergRad

/-- Identity `(0, 0, 0)` of `BesselHeisenbergRad`. -/
instance instOne : One BesselHeisenbergRad := ⟨⟨0, 0, 0⟩⟩

/-- Heisenberg multiplication `(w₁ + w₂, z₁ + z₂, t₁ + t₂ + Im(conj(w₁) w₂))`. -/
instance instMul : Mul BesselHeisenbergRad :=
  ⟨fun u₁ u₂ ↦ ⟨u₁.w + u₂.w, u₁.z + u₂.z, u₁.t + u₂.t + (u₁.w.re * u₂.w.im - u₁.w.im * u₂.w.re)⟩⟩

/-- Group inverse `(-w, -z, -t)` on `BesselHeisenbergRad`. -/
instance instInv : Inv BesselHeisenbergRad := ⟨fun u ↦ ⟨-u.w, -u.z, -u.t⟩⟩

/-- Group division `u₁ * u₂⁻¹` on `BesselHeisenbergRad`. -/
instance instDiv : Div BesselHeisenbergRad :=
  ⟨fun u₁ u₂ ↦
    ⟨u₁.w - u₂.w, u₁.z - u₂.z, u₁.t - u₂.t + (u₁.w.re * (-u₂.w.im) - u₁.w.im * (-u₂.w.re))⟩⟩

/-- Full `Group` structure on `BesselHeisenbergRad`. -/
instance instGroup : Group BesselHeisenbergRad where
  mul_assoc u₁ u₂ u₃ := BesselHeisenbergRad.ext (add_assoc u₁.w u₂.w u₃.w)
    (add_assoc u₁.z u₂.z u₃.z) (by
      change (u₁.t + u₂.t + (u₁.w.re * u₂.w.im - u₁.w.im * u₂.w.re)) + u₃.t +
          ((u₁.w + u₂.w).re * u₃.w.im - (u₁.w + u₂.w).im * u₃.w.re) =
        u₁.t + (u₂.t + u₃.t + (u₂.w.re * u₃.w.im - u₂.w.im * u₃.w.re)) +
          (u₁.w.re * (u₂.w + u₃.w).im - u₁.w.im * (u₂.w + u₃.w).re)
      simp only [Complex.add_re, Complex.add_im]
      ring)
  one_mul u := BesselHeisenbergRad.ext (zero_add u.w) (zero_add u.z) (by
    change 0 + u.t + ((0 : ℂ).re * u.w.im - (0 : ℂ).im * u.w.re) = u.t
    simp)
  mul_one u := BesselHeisenbergRad.ext (add_zero u.w) (add_zero u.z) (by
    change u.t + 0 + (u.w.re * (0 : ℂ).im - u.w.im * (0 : ℂ).re) = u.t
    simp)
  inv_mul_cancel u := BesselHeisenbergRad.ext (neg_add_cancel u.w) (neg_add_cancel u.z) (by
    change -u.t + u.t + ((-u.w).re * u.w.im - (-u.w).im * u.w.re) = 0
    simp only [Complex.neg_re, Complex.neg_im]
    ring)
  div_eq_mul_inv u₁ u₂ := BesselHeisenbergRad.ext (sub_eq_add_neg u₁.w u₂.w)
    (sub_eq_add_neg u₁.z u₂.z) (by
      change u₁.t - u₂.t + (u₁.w.re * (-u₂.w.im) - u₁.w.im * (-u₂.w.re)) =
        u₁.t + -u₂.t + (u₁.w.re * (-u₂.w).im - u₁.w.im * (-u₂.w).re)
      simp only [Complex.neg_im, Complex.neg_re]
      ring)

/-- Witness that `BesselHeisenbergRad` is genuinely non-abelian. -/
theorem exists_mul_comm_ne : ∃ u₁ u₂ : BesselHeisenbergRad, u₁ * u₂ ≠ u₂ * u₁ := by
  refine ⟨⟨1, 0, 0⟩, ⟨Complex.I, 0, 0⟩, fun h ↦ ?_⟩
  have ht := congrArg BesselHeisenbergRad.t h
  change (0 : ℝ) + 0 + ((1 : ℂ).re * Complex.I.im - (1 : ℂ).im * Complex.I.re) =
    0 + 0 + (Complex.I.re * (1 : ℂ).im - Complex.I.im * (1 : ℂ).re) at ht
  simp at ht
  linarith

end BesselHeisenbergRad

private theorem im_conj_mul_circle (c : Circle) (w₁ w₂ : ℂ) :
    ((c : ℂ) * w₁).re * ((c : ℂ) * w₂).im - ((c : ℂ) * w₁).im * ((c : ℂ) * w₂).re =
      w₁.re * w₂.im - w₁.im * w₂.re := by
  have hnorm : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe c
  simp only [Complex.mul_re, Complex.mul_im]
  linear_combination (w₁.re * w₂.im - w₁.im * w₂.re) * hnorm

/-- Symplectic conjugation action `Circle →* MulAut BesselHeisenbergRad` rotating `w ↦ c · w`. -/
noncomputable def heisenbergCircleAct : Circle →* MulAut BesselHeisenbergRad where
  toFun c :=
    { toFun := fun u ↦ ⟨(c : ℂ) * u.w, u.z, u.t⟩
      invFun := fun u ↦ ⟨(c⁻¹ : Circle) * u.w, u.z, u.t⟩
      left_inv := fun u ↦ BesselHeisenbergRad.ext (by simp) rfl rfl
      right_inv := fun u ↦ BesselHeisenbergRad.ext (by simp) rfl rfl
      map_mul' := fun u₁ u₂ ↦ BesselHeisenbergRad.ext (mul_add (c : ℂ) u₁.w u₂.w) rfl (by
        change u₁.t + u₂.t + (u₁.w.re * u₂.w.im - u₁.w.im * u₂.w.re) =
          u₁.t + u₂.t + (((c : ℂ) * u₁.w).re * ((c : ℂ) * u₂.w).im -
            ((c : ℂ) * u₁.w).im * ((c : ℂ) * u₂.w).re)
        rw [im_conj_mul_circle]) }
  map_one' := MulEquiv.ext fun _ ↦ BesselHeisenbergRad.ext (by simp) rfl rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦ BesselHeisenbergRad.ext (by simp [mul_assoc]) rfl rfl

/-- Nontriviality witness for `heisenbergCircleAct`. -/
theorem heisenbergCircleAct_nontrivial :
    ∃ (c : Circle) (u : BesselHeisenbergRad), heisenbergCircleAct c u ≠ u := by
  refine ⟨Circle.exp Real.pi, ⟨1, 0, 0⟩, fun h ↦ ?_⟩
  have hw : (heisenbergCircleAct (Circle.exp Real.pi) ⟨1, 0, 0⟩).w = 1 :=
    congrArg BesselHeisenbergRad.w h
  change (Circle.exp Real.pi : ℂ) * 1 = 1 at hw
  rw [mul_one, Circle.coe_exp, Complex.exp_pi_mul_I] at hw
  norm_num at hw

/-- Generic `Circle`-invariant unipotent character `u ↦ exp(2πi · u.z)` on `BesselHeisenbergRad`. -/
noncomputable def heisenbergGenericChar : GenericUnipotentChar heisenbergCircleAct where
  toHom :=
    { toFun := fun u ↦ Circle.exp (2 * Real.pi * u.z)
      map_one' := by
        change Circle.exp (2 * Real.pi * 0) = 1
        simp
      map_mul' := fun u₁ u₂ ↦ by
        change Circle.exp (2 * Real.pi * (u₁.z + u₂.z)) =
          Circle.exp (2 * Real.pi * u₁.z) * Circle.exp (2 * Real.pi * u₂.z)
        rw [mul_add, Circle.exp_add] }
  map_act' _ _ := rfl

/-- Evaluating `heisenbergGenericChar` gives `Circle.exp (2 * π * u.z)`. -/
@[simp]
theorem heisenbergGenericChar_apply (u : BesselHeisenbergRad) :
    heisenbergGenericChar u = Circle.exp (2 * Real.pi * u.z) := rfl

/-- At `⟨0, 1/2, 0⟩`, `heisenbergGenericChar` evaluates to `-1 ∈ ℂ`. -/
theorem coe_heisenbergGenericChar_half :
    (heisenbergGenericChar ⟨0, 1 / 2, 0⟩ : ℂ) = -1 := by
  rw [heisenbergGenericChar_apply, Circle.coe_exp]
  have hpi : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    push_cast
    ring
  rw [hpi, Complex.exp_pi_mul_I]

/-- `heisenbergGenericChar` is nontrivial (`≠ 1`). -/
theorem heisenbergGenericChar_ne_one : heisenbergGenericChar ≠ 1 := by
  intro h
  let u0 : BesselHeisenbergRad := ⟨0, 1 / 2, 0⟩
  have hval : (heisenbergGenericChar u0 : ℂ) = ((1 : GenericUnipotentChar _) u0 : ℂ) :=
    congrArg (fun ψ : GenericUnipotentChar _ ↦ (ψ u0 : ℂ)) h
  dsimp only [u0] at hval
  rw [coe_heisenbergGenericChar_half, GenericUnipotentChar.one_apply, Circle.coe_one] at hval
  norm_num at hval

/-- The extended Bessel character `besselChar heisenbergGenericChar` is nontrivial (`≠ 1`). -/
theorem heisenbergBesselChar_ne_one : besselChar heisenbergGenericChar ≠ 1 := by
  intro h
  apply heisenbergGenericChar_ne_one
  refine DFunLike.ext _ _ fun u ↦ ?_
  have hu := congrArg (fun χ : BesselSemidirect _ _ _ →* Circle ↦
      χ (BesselSemidirect.inr heisenbergCircleAct u)) h
  simpa only [besselChar_inr, MonoidHom.one_apply, GenericUnipotentChar.one_apply] using hu

end HeisenbergBesselWitness

section SharpnessThresholds

/-- Net Cartan-shell decay exponent `⟨ρ_{U_m} + ρ_{U_m} - 2ρ_{U_m}, λ⟩` in equal rank
(`U_m × U_m`, co-rank `0`). -/
noncomputable def equalRankNetDecayExponent (m : ℕ) {r : ℕ} (lam : Fin r → ℤ) : ℝ :=
  xiDecayExponent m lam + xiDecayExponent m lam - cartanHaarExponent m lam

/-- **Equal-Rank Zero-Margin Law** (`U_m × U_m`, co-rank `0`): vanishes identically for all `λ`. -/
@[simp]
theorem equalRankNetDecayExponent_eq_zero (m : ℕ) {r : ℕ} (lam : Fin r → ℤ) :
    equalRankNetDecayExponent m lam = 0 := by
  unfold equalRankNetDecayExponent xiDecayExponent cartanHaarExponent
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [unitaryRho]
  ring

/-- In equal rank (`U_m × U_m`), the shell majorant product equals `1` on every shell (`q > 0`). -/
theorem equalRank_shellFactor_eq_one (m : ℕ) {r : ℕ} (lam : Fin r → ℤ) {q : ℝ} (hq : 0 < q) :
    q ^ cartanHaarExponent m lam * q ^ (-xiDecayExponent m lam) *
      q ^ (-xiDecayExponent m lam) = 1 := by
  rw [← Real.rpow_add hq, ← Real.rpow_add hq]
  have hexp : cartanHaarExponent m lam + -xiDecayExponent m lam + -xiDecayExponent m lam =
      -equalRankNetDecayExponent m lam := by
    unfold equalRankNetDecayExponent
    ring
  rw [hexp, equalRankNetDecayExponent_eq_zero, neg_zero, Real.rpow_zero]

/-- **Equal-Rank Shell Divergence**: for `0 < r` and `0 < q`, `q^{-equalRankNetDecayExponent}` is
not summable over `Fin r → ℕ`. -/
theorem not_summable_equalRankShell (m : ℕ) {r : ℕ} (hr : 0 < r) {q : ℝ} (_hq : 0 < q) :
    ¬ Summable (fun lam : Fin r → ℕ ↦
        q ^ (-equalRankNetDecayExponent m (fun i ↦ (lam i : ℤ)))) := by
  intro hs
  let ray : ℕ → (Fin r → ℕ) := fun n _ ↦ n
  have hray : Function.Injective ray := fun _ _ h ↦ congrFun h ⟨0, hr⟩
  have hs_ray := hs.comp_injective hray
  simp only [Function.comp_def, equalRankNetDecayExponent_eq_zero, neg_zero, Real.rpow_zero]
    at hs_ray
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs_ray.tendsto_atTop_zero)

/-- **Critical Untempered Threshold** (`θ₁ = θ₂ = 1 / 4`): net shell decay margin vanishes. -/
theorem satakeShellGrowthExponent_quarter_quarter_eq_zero (m k : ℕ) {r : ℕ}
    (lam : Fin r → ℤ) : satakeShellGrowthExponent m k (1 / 4) (1 / 4) lam = 0 := by
  rw [satakeShellGrowthExponent_eq]
  ring

/-- Whenever `1 / 2 ≤ θ₁ + θ₂`, every nonnegative coweight has `0 ≤ satakeShellGrowthExponent`. -/
theorem satakeShellGrowthExponent_nonneg_of_half_le (m k : ℕ) {θ₁ θ₂ : ℝ}
    (hθ : 1 / 2 ≤ θ₁ + θ₂) {r : ℕ} {lam : Fin r → ℤ} (hnn : ∀ i : Fin r, 0 ≤ lam i) :
    0 ≤ satakeShellGrowthExponent m k θ₁ θ₂ lam := by
  rw [satakeShellGrowthExponent_eq]
  exact mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ by exact_mod_cast hnn i)

/-- **Untempered Threshold Divergence**: for `0 < r`, `1 < q`, and `1 / 2 ≤ θ₁ + θ₂`, the
Cartan-shell majorant fails to be summable over `Fin r → ℕ`. -/
theorem not_summable_satakeShell_of_half_le (m k : ℕ) {r : ℕ} (hr : 0 < r) {q θ₁ θ₂ : ℝ}
    (hq : 1 < q) (hθ : 1 / 2 ≤ θ₁ + θ₂) :
    ¬ Summable (fun lam : Fin r → ℕ ↦
        q ^ satakeShellGrowthExponent m k θ₁ θ₂ (fun i ↦ (lam i : ℤ))) := by
  intro hs
  let ray : ℕ → (Fin r → ℕ) := fun n _ ↦ n
  have hray : Function.Injective ray := fun _ _ h ↦ congrFun h ⟨0, hr⟩
  have hs_ray := hs.comp_injective hray
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤
      q ^ satakeShellGrowthExponent m k θ₁ θ₂ (fun i ↦ (ray n i : ℤ)) := fun n ↦
    Real.one_le_rpow hq.le
      (satakeShellGrowthExponent_nonneg_of_half_le m k hθ fun i ↦ Nat.cast_nonneg (ray n i))
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hs_ray.tendsto_atTop_zero hge1
  linarith

/-- **Sharp Cartan-Shell Convergence Equivalence**: for `0 < r` and `1 < q`, the `θ`-tempered GGP
Cartan-shell majorant converges over `Fin r → ℕ` if and only if `θ₁ + θ₂ < 1 / 2`. -/
theorem summable_satakeShell_iff_lt_half (m k : ℕ) {r : ℕ} (hr : 0 < r) {q θ₁ θ₂ : ℝ}
    (hq : 1 < q) :
    Summable (fun lam : Fin r → ℕ ↦
        q ^ satakeShellGrowthExponent m k θ₁ θ₂ (fun i ↦ (lam i : ℤ))) ↔
      θ₁ + θ₂ < 1 / 2 := by
  refine ⟨fun hs ↦ ?_, fun hθ ↦ ?_⟩
  · by_contra hge
    exact not_summable_satakeShell_of_half_le m k hr hq (not_lt.mp hge) hs
  · simpa only [pow_zero, one_mul] using summable_poly_mul_satakeShell_of_lt_half m k r 0 hq hθ

end SharpnessThresholds

end ClassicalGroups.TemperedBesselConvergence.BesselSubgroupModulus
