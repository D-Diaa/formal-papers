module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_2_3P2.ArchFundamentalDomain
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.NormOne
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Global Description of $\mathrm{GL}_1(\mathbb{A}_K)$ and Fundamental Domains $E_K^1$ and $E_K$

Let $K$ be a number field and fix an infinite place $v_0$ of $K$. This module establishes the
global topological-group structure of $\mathrm{GL}_1(\mathbb{A}_K)$ and its norm-one subgroup
$\mathrm{GL}_1(\mathbb{A}_K)^1$, and constructs strict fundamental domains
$E_K^1 \subset \mathrm{GL}_1(\mathbb{A}_K)^1$ and $E_K \subset \mathrm{GL}_1(\mathbb{A}_K)$ for
the multiplicative action of $K^\times$.

## Main definitions

* `NumberField.IdeleGroup.normOne` and `NumberField.IdeleGroup.normOneProdEquiv`: the norm-one
  idele group $\mathrm{GL}_1(\mathbb{A}_K)^1$ and the topological splitting
  $\mathrm{GL}_1(\mathbb{A}_K) \simeq_{\mathrm{top}} \mathrm{GL}_1(\mathbb{A}_K)^1 \times
  \mathbb{R}_{>0}$.
* `NumberField.IdeleGroup.integralArchSubgroup`, `integralArchNormOneSubgroup`,
  `principalIntegralArchSubgroup`, and `principalIntegralArchNormOneSubgroup`: the open subgroups
  $K_\infty^\times \times \widehat{\mathcal{O}}_K^\times$,
  $K^\times(K_\infty^\times \times \widehat{\mathcal{O}}_K^\times)$, and their norm-one
  restrictions.
* `NumberField.IdeleGroup.ClassGroupReps` and `defaultClassGroupReps`: norm-one idele
  representatives of $\mathrm{Cl}_K$.
* `NumberField.IdeleGroup.globalNormOneFundamentalDomain` and `globalFundamentalDomain`: the
  fundamental domains $E_K^1 \subset \mathrm{GL}_1(\mathbb{A}_K)^1$ and
  $E_K = T_{v_0,\infty} \cdot E_K^1 \subset \mathrm{GL}_1(\mathbb{A}_K)$.

## Main results

* `discreteTopology_principalSubgroup`: discreteness of $K^\times \le \mathrm{GL}_1(\mathbb{A}_K)$.
* `mulProdQuotientEquiv` and `mulProdNormOneQuotientEquiv`: topological group isomorphisms for
  $(K_\infty^\times \times K^\times \times \widehat{\mathcal{O}}_K^\times)/\mathcal{O}_K^\times$
  and its norm-one analogue, with exact kernels (`ker_mulProdHom`, `ker_mulProdNormOneHom`).
* `quotientPrincipalIntegralArchEquivClassGroup` and
  `quotientPrincipalIntegralArchNormOneEquivClassGroup`: isomorphisms with $\mathrm{Cl}_K$.
* Strict fundamental domain, relative compactness, nonempty interior, local finiteness, and
  quotient bijection theorems for $E_K^1$ and $E_K$, plus compact-ray properties for
  $K_{v_0} \cdot \overline{E_K^1}$.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.InfinitePlace
  TauCeti.GlobalNumberFields Topology
open scoped NNReal NumberField

namespace NumberField.IdeleGroup

variable {K : Type*} [Field K] [NumberField K]

/-! ### Topological splitting of the idele group into infinite and finite factors -/

variable (K) in
/-- Topological group isomorphism $\mathrm{GL}_1(\mathbb{A}_K) \simeq_{\mathrm{top}}
K_\infty^\times \times \mathbb{A}_{K,f}^\times$. -/
def archFiniteEquiv :
    IdeleGroup (𝓞 K) K ≃ₜ* (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ :=
  ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)

/-- The infinite component of `archFiniteEquiv K x` is the first component of `x`. -/
@[simp]
theorem coe_archFiniteEquiv_fst (x : IdeleGroup (𝓞 K) K) :
    ((archFiniteEquiv K x).1 : InfiniteAdeleRing K) = (x : AdeleRing (𝓞 K) K).1 := by
  rw [archFiniteEquiv]; rfl

/-- The finite component of `archFiniteEquiv K x` is `toFiniteIdele (𝓞 K) K x`. -/
@[simp]
theorem archFiniteEquiv_snd (x : IdeleGroup (𝓞 K) K) :
    (archFiniteEquiv K x).2 = toFiniteIdele (𝓞 K) K x := by
  apply Units.ext; rw [archFiniteEquiv, coe_toFiniteIdele]; rfl

/-- The inverse of `archFiniteEquiv K` multiplies `ofInfiniteIdele` and `ofFiniteIdele`. -/
@[simp]
theorem archFiniteEquiv_symm_apply
    (p : (InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (archFiniteEquiv K).symm p =
      ofInfiniteIdele (𝓞 K) K p.1 * ofFiniteIdele (𝓞 K) K p.2 := by
  apply Units.ext
  rw [Units.val_mul, coe_ofInfiniteIdele, coe_ofFiniteIdele]
  apply Prod.ext
  · rw [archFiniteEquiv]; change (p.1 : InfiniteAdeleRing K) = _ * 1; rw [mul_one]
  · rw [archFiniteEquiv]; change (p.2 : FiniteAdeleRing (𝓞 K) K) = 1 * _; rw [one_mul]

/-- The infinite component of an idele as a continuous homomorphism. -/
def toInfiniteIdele : IdeleGroup (𝓞 K) K →ₜ* (InfiniteAdeleRing K)ˣ where
  toMonoidHom := (MonoidHom.fst _ _).comp (archFiniteEquiv K).toMonoidHom
  continuous_toFun := continuous_fst.comp (archFiniteEquiv K).continuous

/-- `toInfiniteIdele` coincides with the first component of `archFiniteEquiv K`. -/
theorem toInfiniteIdele_apply (x : IdeleGroup (𝓞 K) K) :
    toInfiniteIdele x = (archFiniteEquiv K x).1 := by
  rw [toInfiniteIdele]; rfl

/-- `toInfiniteIdele` on `ofInfiniteIdele` is the identity. -/
@[simp]
theorem toInfiniteIdele_ofInfiniteIdele (x : (InfiniteAdeleRing K)ˣ) :
    toInfiniteIdele (ofInfiniteIdele (𝓞 K) K x) = x :=
  Units.ext (by rw [toInfiniteIdele_apply, coe_archFiniteEquiv_fst, coe_ofInfiniteIdele])

/-- `toInfiniteIdele` on `ofFiniteIdele` is `1`. -/
@[simp]
theorem toInfiniteIdele_ofFiniteIdele (y : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    toInfiniteIdele (ofFiniteIdele (𝓞 K) K y) = 1 :=
  Units.ext (by rw [toInfiniteIdele_apply, coe_archFiniteEquiv_fst, coe_ofFiniteIdele]; rfl)

/-- `ofInfiniteIdele` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofInfiniteIdele : Continuous (ofInfiniteIdele (𝓞 K) K) := by
  have h : (ofInfiniteIdele (𝓞 K) K : (InfiniteAdeleRing K)ˣ → IdeleGroup (𝓞 K) K) =
      fun x ↦ (archFiniteEquiv K).symm (x, 1) := funext fun x ↦ by simp
  rw [h]
  exact (archFiniteEquiv K).symm.continuous.comp (continuous_id.prodMk continuous_const)

/-- `ofFiniteIdele` is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofFiniteIdele : Continuous (ofFiniteIdele (𝓞 K) K) := by
  have h : (ofFiniteIdele (𝓞 K) K : (FiniteAdeleRing (𝓞 K) K)ˣ → IdeleGroup (𝓞 K) K) =
      fun y ↦ (archFiniteEquiv K).symm (1, y) := funext fun y ↦ by simp
  rw [h]
  exact (archFiniteEquiv K).symm.continuous.comp (continuous_const.prodMk continuous_id)

/-- `toFiniteIdele` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toFiniteIdele : Continuous (toFiniteIdele (𝓞 K) K) := by
  have h : (toFiniteIdele (𝓞 K) K : IdeleGroup (𝓞 K) K → (FiniteAdeleRing (𝓞 K) K)ˣ) =
      fun x ↦ (archFiniteEquiv K x).2 := funext fun x ↦ by simp
  rw [h]
  exact continuous_snd.comp (archFiniteEquiv K).continuous

/-- `ofInfiniteIdele (x_∞) * ofFiniteIdele (x_f)` reconstructs `x`. -/
@[simp]
theorem ofInfiniteIdele_mul_ofFiniteIdele (x : IdeleGroup (𝓞 K) K) :
    ofInfiniteIdele (𝓞 K) K (toInfiniteIdele x) *
      ofFiniteIdele (𝓞 K) K (toFiniteIdele (𝓞 K) K x) = x := by
  rw [toInfiniteIdele_apply, ← archFiniteEquiv_snd, ← archFiniteEquiv_symm_apply]
  exact (archFiniteEquiv K).symm_apply_apply x

/-- `unitEmbedding (𝓞 K) K` is injective on `Kˣ`. -/
theorem unitEmbedding_injective : Function.Injective (unitEmbedding (𝓞 K) K) := by
  intro a b h
  apply Units.ext
  apply AdeleRing.algebraMap_injective (𝓞 K) K
  simpa only [val_unitEmbedding_apply] using congrArg Units.val h

/-! ### Discreteness of $K^\times$ in $\mathrm{GL}_1(\mathbb{A}_K)$ -/

variable (K) in
/-- **Discreteness of $K^\times$ in $\mathrm{GL}_1(\mathbb{A}_K)$**: the subgroup of principal
ideles carries the discrete subspace topology. -/
instance discreteTopology_principalSubgroup :
    DiscreteTopology (principalSubgroup (𝓞 K) K) := by
  have hcont : Continuous (fun x : principalSubgroup (𝓞 K) K ↦
      (⟨(x.1 : AdeleRing (𝓞 K) K), (mem_principalSubgroup_iff (𝓞 K) K x.1).mp x.2⟩ :
        AdeleRing.principalSubgroup (𝓞 K) K)) :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective (fun x : principalSubgroup (𝓞 K) K ↦
      (⟨(x.1 : AdeleRing (𝓞 K) K), (mem_principalSubgroup_iff (𝓞 K) K x.1).mp x.2⟩ :
        AdeleRing.principalSubgroup (𝓞 K) K)) := by
    intro x y h
    exact Subtype.ext (Units.ext (congrArg Subtype.val h))
  exact DiscreteTopology.of_continuous_injective hcont hinj

/-! ### The norm-one idele group $\mathrm{GL}_1(\mathbb{A}_K)^1$ and norm splitting -/

variable (K) in
/-- The **norm-one idele group**
$\mathrm{GL}_1(\mathbb{A}_K)^1 = \ker(\|\cdot\|_{\mathbb{A}_K})$. -/
def normOne : Subgroup (IdeleGroup (𝓞 K) K) :=
  (ideleNorm (K := K)).ker

/-- Membership in `normOne K`. -/
@[simp, grind =]
theorem mem_normOne_iff {x : IdeleGroup (𝓞 K) K} :
    x ∈ normOne K ↔ ideleNorm x = 1 :=
  MonoidHom.mem_ker

/-- `normOne K` is closed in $\mathrm{GL}_1(\mathbb{A}_K)$. -/
theorem isClosed_normOne : IsClosed (normOne K : Set (IdeleGroup (𝓞 K) K)) :=
  isClosed_singleton.preimage (continuous_ideleNorm (K := K))

/-- `normOne K` is locally compact. -/
instance locallyCompactSpace_normOne : LocallyCompactSpace (normOne K) :=
  (isClosed_normOne (K := K)).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- **The idele group splits topologically as $\mathrm{GL}_1(\mathbb{A}_K)^1 \times
\mathbb{R}_{>0}$** via the continuous norm section at a fixed infinite place $v_0$. -/
def normOneProdEquiv (v₀ : InfinitePlace K) :
    IdeleGroup (𝓞 K) K ≃ₜ* normOne K × ℝ≥0ˣ :=
  let f : IdeleGroup (𝓞 K) K →ₜ* ℝ≥0ˣ := .mk ideleNorm continuous_ideleNorm
  have hs : Function.RightInverse (ideleNormSection K v₀) f :=
    ideleNorm_ideleNormSection v₀
  have hN (x : IdeleGroup (𝓞 K) K) : x ∈ normOne K ↔ f x = 1 := mem_normOne_iff
  ContinuousMulEquiv.kerProdOfRightInverse (G := IdeleGroup (𝓞 K) K) (H := ℝ≥0ˣ) f
    (ideleNormSection K v₀) hs hN

/-- The norm-one component of `normOneProdEquiv v₀ x` is `x * (ideleNormSection K v₀ ‖x‖)⁻¹`. -/
@[simp]
theorem coe_normOneProdEquiv_fst (v₀ : InfinitePlace K) (x : IdeleGroup (𝓞 K) K) :
    ((normOneProdEquiv v₀ x).1 : IdeleGroup (𝓞 K) K) =
      x * (ideleNormSection K v₀ (ideleNorm x))⁻¹ := by
  rw [normOneProdEquiv, ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst]
  rfl

/-- The $\mathbb{R}_{>0}$ component of `normOneProdEquiv v₀ x` is `ideleNorm x`. -/
@[simp]
theorem normOneProdEquiv_snd (v₀ : InfinitePlace K) (x : IdeleGroup (𝓞 K) K) :
    (normOneProdEquiv v₀ x).2 = ideleNorm x := by
  rw [normOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd]
  rfl

/-- The inverse of `normOneProdEquiv v₀` multiplies a norm-one idele by the section at $v_0$. -/
@[simp]
theorem normOneProdEquiv_symm_apply (v₀ : InfinitePlace K) (p : normOne K × ℝ≥0ˣ) :
    (normOneProdEquiv v₀).symm p = (p.1 : IdeleGroup (𝓞 K) K) * ideleNormSection K v₀ p.2 := by
  rw [normOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_symm_apply]

variable (K) in
/-- The diagonal embedding of $K^\times$ into $\mathrm{GL}_1(\mathbb{A}_K)^1$, well-defined by
the product formula. -/
def principalNormOne : Kˣ →* normOne K where
  toFun α := ⟨unitEmbedding (𝓞 K) K α, mem_normOne_iff.mpr (ideleNorm_unitEmbedding α)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' α β := Subtype.ext (map_mul _ α β)

/-- Coercion of `principalNormOne K α` to $\mathrm{GL}_1(\mathbb{A}_K)$ is `unitEmbedding`. -/
@[simp]
theorem coe_principalNormOne (α : Kˣ) :
    (principalNormOne K α : IdeleGroup (𝓞 K) K) = unitEmbedding (𝓞 K) K α := by
  rw [principalNormOne]
  rfl

/-- `principalNormOne K` is injective. -/
theorem principalNormOne_injective : Function.Injective (principalNormOne K) :=
  fun _ _ h ↦ unitEmbedding_injective (congrArg Subtype.val h)

/-- The image of `principalNormOne K` is closed and discrete in $\mathrm{GL}_1(\mathbb{A}_K)^1$. -/
instance discreteTopology_range_principalNormOne :
    DiscreteTopology (principalNormOne K).range := by
  have hcont : Continuous (fun x : (principalNormOne K).range ↦
      (⟨(x.1 : IdeleGroup (𝓞 K) K), by
        obtain ⟨α, hα⟩ := x.2
        exact ⟨α, congrArg Subtype.val hα⟩⟩ : principalSubgroup (𝓞 K) K)) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective (fun x : (principalNormOne K).range ↦
      (⟨(x.1 : IdeleGroup (𝓞 K) K), by
        obtain ⟨α, hα⟩ := x.2
        exact ⟨α, congrArg Subtype.val hα⟩⟩ : principalSubgroup (𝓞 K) K)) := by
    intro x y h
    have hval : (x.1 : IdeleGroup (𝓞 K) K) = (y.1 : IdeleGroup (𝓞 K) K) :=
      congrArg (fun t : principalSubgroup (𝓞 K) K ↦ t.1) h
    exact Subtype.ext (Subtype.ext hval)
  exact DiscreteTopology.of_continuous_injective hcont hinj

/-- The idele norm of `ofInfiniteIdele (x_∞) * ofFiniteIdele (u_f)` for
$u_f \in \widehat{\mathcal{O}}_K^\times$ equals `InfiniteIdele.norm K x_∞`. -/
theorem ideleNorm_ofInfiniteIdele_mul_ofFiniteIdele
    (x : (InfiniteAdeleRing K)ˣ) {u : (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hu : u ∈ integralUnits (𝓞 K) K) :
    ideleNorm (ofInfiniteIdele (𝓞 K) K x * ofFiniteIdele (𝓞 K) K u) =
      InfiniteIdele.norm K x := by
  have hfin : ideleNorm (ofFiniteIdele (𝓞 K) K u) = 1 := by
    apply Units.ext
    apply NNReal.eq
    rw [coe_ideleNorm]
    have hinf : (∏ w : InfinitePlace K,
        completionNormalizedAbsValue w (w.ideleInfiniteCoord (ofFiniteIdele (𝓞 K) K u))) = 1 := by
      simp
    have hfin_prod :
        (∏ᶠ v : HeightOneSpectrum (𝓞 K),
          ‖(v.ideleFiniteCoord (ofFiniteIdele (𝓞 K) K u) : v.adicCompletion K)‖) = 1 := by
      refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
      have hv := mem_integralUnits_iff.mp hu v
      rw [HeightOneSpectrum.coe_ideleFiniteCoord, coe_ofFiniteIdele, FinitePlace.norm_def, hv,
        map_one, NNReal.coe_one]
    rw [hinf, hfin_prod, mul_one]
    rfl
  rw [map_mul, hfin, mul_one, InfiniteIdele.ideleNorm_ofInfiniteIdele]

/-! ### Exact sequences for $K^\times(K_\infty^\times \times \widehat{\mathcal{O}}_K^\times)$ -/

variable (K) in
/-- The open subgroup $K_\infty^\times \times \widehat{\mathcal{O}}_K^\times \le
\mathrm{GL}_1(\mathbb{A}_K)$ of ideles that are local units at every finite place. -/
def integralArchSubgroup : Subgroup (IdeleGroup (𝓞 K) K) :=
  ideleCongruenceSubgroup (Modulus.one K)

/-- An idele lies in `integralArchSubgroup K` iff its finite part lies in `integralUnits`. -/
@[simp]
theorem mem_integralArchSubgroup_iff {x : IdeleGroup (𝓞 K) K} :
    x ∈ integralArchSubgroup K ↔ toFiniteIdele (𝓞 K) K x ∈ integralUnits (𝓞 K) K := by
  rw [integralArchSubgroup, mem_ideleCongruenceSubgroup_one_iff, mem_integralUnits_iff]
  refine forall_congr' fun v ↦ ?_
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, coe_toFiniteIdele]

/-- `integralArchSubgroup K` is open in $\mathrm{GL}_1(\mathbb{A}_K)$. -/
theorem isOpen_integralArchSubgroup :
    IsOpen (integralArchSubgroup K : Set (IdeleGroup (𝓞 K) K)) :=
  isOpen_ideleCongruenceSubgroup (Modulus.one K)

variable (K) in
/-- Topological group isomorphism
`integralArchSubgroup K ≃ₜ* (InfiniteAdeleRing K)ˣ × integralUnits (𝓞 K) K`. -/
def integralArchEquiv :
    integralArchSubgroup K ≃ₜ* (InfiniteAdeleRing K)ˣ × integralUnits (𝓞 K) K where
  toFun x := (toInfiniteIdele x.1, ⟨toFiniteIdele (𝓞 K) K x.1,
    mem_integralArchSubgroup_iff.mp x.2⟩)
  invFun p := ⟨ofInfiniteIdele (𝓞 K) K p.1 * ofFiniteIdele (𝓞 K) K p.2.1,
    mem_integralArchSubgroup_iff.mpr (by simp [p.2.2])⟩
  left_inv x := Subtype.ext (ofInfiniteIdele_mul_ofFiniteIdele x.1)
  right_inv p := Prod.ext (by
    dsimp only
    rw [map_mul, toInfiniteIdele_ofInfiniteIdele, toInfiniteIdele_ofFiniteIdele, mul_one])
    (Subtype.ext (by simp))
  map_mul' x y := Prod.ext (map_mul _ _ _) (Subtype.ext (map_mul _ _ _))
  continuous_toFun :=
    (toInfiniteIdele.continuous.comp continuous_subtype_val).prodMk
      ((continuous_toFiniteIdele.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun :=
    ((continuous_ofInfiniteIdele.comp continuous_fst).mul
      (continuous_ofFiniteIdele.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _

variable (K) in
/-- The open norm-one subgroup $K_\infty^{\times,1} \times \widehat{\mathcal{O}}_K^\times \le
\mathrm{GL}_1(\mathbb{A}_K)^1$. -/
def integralArchNormOneSubgroup : Subgroup (normOne K) :=
  (integralArchSubgroup K).subgroupOf (normOne K)

/-- Membership in `integralArchNormOneSubgroup K`. -/
@[simp]
theorem mem_integralArchNormOneSubgroup_iff {x : normOne K} :
    x ∈ integralArchNormOneSubgroup K ↔
      toFiniteIdele (𝓞 K) K x.1 ∈ integralUnits (𝓞 K) K := by
  rw [integralArchNormOneSubgroup, Subgroup.mem_subgroupOf, mem_integralArchSubgroup_iff]

/-- `integralArchNormOneSubgroup K` is open in $\mathrm{GL}_1(\mathbb{A}_K)^1$. -/
theorem isOpen_integralArchNormOneSubgroup :
    IsOpen (integralArchNormOneSubgroup K : Set (normOne K)) :=
  (isOpen_integralArchSubgroup (K := K)).preimage continuous_subtype_val

private lemma toInfiniteIdele_mem_normOne_of_integral (x : integralArchNormOneSubgroup K) :
    toInfiniteIdele x.1.1 ∈ InfiniteIdele.normOne K := by
  rw [InfiniteIdele.mem_normOne_iff]
  have hx1 : ideleNorm x.1.1 = 1 := mem_normOne_iff.mp x.1.2
  have hxf : toFiniteIdele (𝓞 K) K x.1.1 ∈ integralUnits (𝓞 K) K :=
    mem_integralArchNormOneSubgroup_iff.mp x.2
  rw [← ideleNorm_ofInfiniteIdele_mul_ofFiniteIdele (toInfiniteIdele x.1.1) hxf,
    ofInfiniteIdele_mul_ofFiniteIdele, hx1]

private lemma ofInfinite_mul_ofFinite_mem_normOne
    (p : InfiniteIdele.normOne K × integralUnits (𝓞 K) K) :
    ofInfiniteIdele (𝓞 K) K p.1.1 * ofFiniteIdele (𝓞 K) K p.2.1 ∈ normOne K := by
  rw [mem_normOne_iff, ideleNorm_ofInfiniteIdele_mul_ofFiniteIdele _ p.2.2]
  exact InfiniteIdele.mem_normOne_iff.mp p.1.2

private lemma ofInfinite_mul_ofFinite_mem_integralArchNormOne
    (p : InfiniteIdele.normOne K × integralUnits (𝓞 K) K) :
    (⟨ofInfiniteIdele (𝓞 K) K p.1.1 * ofFiniteIdele (𝓞 K) K p.2.1,
      ofInfinite_mul_ofFinite_mem_normOne p⟩ : normOne K) ∈ integralArchNormOneSubgroup K :=
  mem_integralArchNormOneSubgroup_iff.mpr (by simp [p.2.2])

variable (K) in
/-- Topological group isomorphism
`integralArchNormOneSubgroup K ≃ₜ* InfiniteIdele.normOne K × integralUnits (𝓞 K) K`. -/
def integralArchNormOneEquiv :
    integralArchNormOneSubgroup K ≃ₜ* InfiniteIdele.normOne K × integralUnits (𝓞 K) K where
  toFun x :=
    (⟨toInfiniteIdele x.1.1, toInfiniteIdele_mem_normOne_of_integral x⟩,
      ⟨toFiniteIdele (𝓞 K) K x.1.1, mem_integralArchNormOneSubgroup_iff.mp x.2⟩)
  invFun p :=
    ⟨⟨ofInfiniteIdele (𝓞 K) K p.1.1 * ofFiniteIdele (𝓞 K) K p.2.1,
        ofInfinite_mul_ofFinite_mem_normOne p⟩,
      ofInfinite_mul_ofFinite_mem_integralArchNormOne p⟩
  left_inv x := Subtype.ext (Subtype.ext (ofInfiniteIdele_mul_ofFiniteIdele x.1.1))
  right_inv p := Prod.ext (Subtype.ext (by
    dsimp only
    rw [map_mul, toInfiniteIdele_ofInfiniteIdele, toInfiniteIdele_ofFiniteIdele, mul_one]))
    (Subtype.ext (by simp))
  map_mul' x y := Prod.ext (Subtype.ext (map_mul _ _ _)) (Subtype.ext (map_mul _ _ _))
  continuous_toFun := by
    have h1 : Continuous (fun x : integralArchNormOneSubgroup K ↦
        (⟨toInfiniteIdele x.1.1, toInfiniteIdele_mem_normOne_of_integral x⟩ :
          InfiniteIdele.normOne K)) :=
      (toInfiniteIdele.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have h2 : Continuous (fun x : integralArchNormOneSubgroup K ↦
        (⟨toFiniteIdele (𝓞 K) K x.1.1, mem_integralArchNormOneSubgroup_iff.mp x.2⟩ :
          integralUnits (𝓞 K) K)) :=
      (continuous_toFiniteIdele.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    exact h1.prodMk h2
  continuous_invFun := by
    have h1 : Continuous (fun p : InfiniteIdele.normOne K × integralUnits (𝓞 K) K ↦
        (⟨ofInfiniteIdele (𝓞 K) K p.1.1 * ofFiniteIdele (𝓞 K) K p.2.1,
          ofInfinite_mul_ofFinite_mem_normOne p⟩ : normOne K)) :=
      ((continuous_ofInfiniteIdele.comp (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_ofFiniteIdele.comp
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    exact h1.subtype_mk _

variable (K) in
/-- The open finite-index subgroup $K^\times(K_\infty^\times \times \widehat{\mathcal{O}}_K^\times)
\le \mathrm{GL}_1(\mathbb{A}_K)$. -/
def principalIntegralArchSubgroup : Subgroup (IdeleGroup (𝓞 K) K) :=
  principalSubgroup (𝓞 K) K ⊔ integralArchSubgroup K

/-- `principalIntegralArchSubgroup K` is open in $\mathrm{GL}_1(\mathbb{A}_K)$. -/
theorem isOpen_principalIntegralArchSubgroup :
    IsOpen (principalIntegralArchSubgroup K : Set (IdeleGroup (𝓞 K) K)) :=
  Subgroup.isOpen_mono (le_sup_right : integralArchSubgroup K ≤ principalIntegralArchSubgroup K)
    (isOpen_integralArchSubgroup (K := K))

variable (K) in
/-- The open finite-index norm-one subgroup
$K^\times(K_\infty^{\times,1} \times \widehat{\mathcal{O}}_K^\times) \le
\mathrm{GL}_1(\mathbb{A}_K)^1$. -/
def principalIntegralArchNormOneSubgroup : Subgroup (normOne K) :=
  (principalNormOne K).range ⊔ integralArchNormOneSubgroup K

/-- `principalIntegralArchNormOneSubgroup K` coincides with the restriction of
`principalIntegralArchSubgroup K` to $\mathrm{GL}_1(\mathbb{A}_K)^1$. -/
theorem principalIntegralArchNormOneSubgroup_eq_subgroupOf :
    principalIntegralArchNormOneSubgroup K =
      (principalIntegralArchSubgroup K).subgroupOf (normOne K) := by
  ext x
  rw [principalIntegralArchNormOneSubgroup, Subgroup.mem_sup, Subgroup.mem_subgroupOf,
    principalIntegralArchSubgroup, Subgroup.mem_sup]
  constructor
  · rintro ⟨_, ⟨α, rfl⟩, y, hy, hxy⟩
    exact ⟨unitEmbedding (𝓞 K) K α, ⟨α, rfl⟩, y.1, hy, congrArg Subtype.val hxy⟩
  · rintro ⟨_, ⟨α, rfl⟩, y, hy, hxy⟩
    have hy_norm : ideleNorm y = 1 := by
      have hx1 : ideleNorm x.1 = 1 := mem_normOne_iff.mp x.2
      rw [← hxy, map_mul, ideleNorm_unitEmbedding, one_mul] at hx1
      exact hx1
    exact ⟨principalNormOne K α, ⟨α, rfl⟩, ⟨y, hy_norm⟩, hy, Subtype.ext hxy⟩

/-- `principalIntegralArchNormOneSubgroup K` is open in $\mathrm{GL}_1(\mathbb{A}_K)^1$. -/
theorem isOpen_principalIntegralArchNormOneSubgroup :
    IsOpen (principalIntegralArchNormOneSubgroup K : Set (normOne K)) :=
  Subgroup.isOpen_mono
    (le_sup_right : integralArchNormOneSubgroup K ≤ principalIntegralArchNormOneSubgroup K)
    (isOpen_integralArchNormOneSubgroup (K := K))

variable (K) in
/-- The multiplication homomorphism
$$K_\infty^\times \times K^\times \times \widehat{\mathcal{O}}_K^\times \longrightarrow
  K^\times(K_\infty^\times \times \widehat{\mathcal{O}}_K^\times), \qquad
  (x_\infty, \alpha, u_f) \longmapsto \alpha \cdot (x_\infty, u_f),$$
with $K^\times$ realized as the discrete subgroup `principalSubgroup (𝓞 K) K`. -/
def mulProdHom :
    ((InfiniteAdeleRing K)ˣ × principalSubgroup (𝓞 K) K × integralUnits (𝓞 K) K) →ₜ*
      principalIntegralArchSubgroup K where
  toFun p :=
    ⟨p.2.1.1 * (ofInfiniteIdele (𝓞 K) K p.1 * ofFiniteIdele (𝓞 K) K p.2.2.1),
      Subgroup.mul_mem_sup p.2.1.2 (mem_integralArchSubgroup_iff.mpr (by simp [p.2.2.2]))⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p q := Subtype.ext <| by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul]
    ac_rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
      ((continuous_ofInfiniteIdele.comp continuous_fst).mul
        (continuous_ofFiniteIdele.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))).subtype_mk _

/-- `mulProdHom K` is surjective onto
$K^\times(K_\infty^\times \times \widehat{\mathcal{O}}_K^\times)$. -/
theorem mulProdHom_surjective : Function.Surjective (mulProdHom K) := by
  rintro ⟨x, hx⟩
  obtain ⟨a, ha, y, hy, rfl⟩ := Subgroup.mem_sup.mp hx
  refine ⟨(toInfiniteIdele y, ⟨a, ha⟩, ⟨toFiniteIdele (𝓞 K) K y,
    mem_integralArchSubgroup_iff.mp hy⟩), Subtype.ext ?_⟩
  change a * (ofInfiniteIdele (𝓞 K) K (toInfiniteIdele y) *
    ofFiniteIdele (𝓞 K) K (toFiniteIdele (𝓞 K) K y)) = a * y
  rw [ofInfiniteIdele_mul_ofFiniteIdele]

/-- `mulProdHom K` is an open map: the restriction to the slice `{1} ⊂ K^\times` is an open
embedding onto `integralArchSubgroup K`, and translating by $K^\times$ preserves openness. -/
theorem isOpenMap_mulProdHom : IsOpenMap (mulProdHom K) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨p, hpU, rfl⟩
  -- Write `p = (x₀, a₀, u₀)` and pick a product neighborhood `V × {a₀} × W ⊆ U`.
  have hmem : U ∈ nhds p.1 ×ˢ (nhds p.2.1 ×ˢ nhds p.2.2) := by
    have h1 := hU.mem_nhds hpU
    rwa [nhds_prod_eq, nhds_prod_eq] at h1
  rw [Filter.mem_prod_iff] at hmem
  obtain ⟨V, hV, T, hT, hVT⟩ := hmem
  rw [Filter.mem_prod_iff] at hT
  obtain ⟨S, hS, W, hW, hSW⟩ := hT
  obtain ⟨V₀, hV₀_sub, hV₀_open, hp1V₀⟩ := mem_nhds_iff.mp hV
  obtain ⟨W₀, hW₀_sub, hW₀_open, hp22W₀⟩ := mem_nhds_iff.mp hW
  have hp21S : p.2.1 ∈ S := mem_of_mem_nhds hS
  -- The image of `V₀ × {p.2.1} × W₀` is a translate of the open set
  -- `(integralArchEquiv K).symm '' (V₀ ×ˢ W₀)`.
  let A : Set (IdeleGroup (𝓞 K) K) :=
    (fun z : IdeleGroup (𝓞 K) K ↦ p.2.1.1 * z) ''
      ((Subtype.val : integralArchSubgroup K → IdeleGroup (𝓞 K) K) ''
        ((integralArchEquiv K).symm '' (V₀ ×ˢ W₀)))
  have hA_open_G : IsOpen A := by
    have h1 : IsOpen ((integralArchEquiv K).symm '' (V₀ ×ˢ W₀)) :=
      (integralArchEquiv K).symm.toHomeomorph.isOpenMap _ (hV₀_open.prod hW₀_open)
    have h2 : IsOpen ((Subtype.val : integralArchSubgroup K → IdeleGroup (𝓞 K) K) ''
        ((integralArchEquiv K).symm '' (V₀ ×ˢ W₀))) :=
      (isOpen_integralArchSubgroup (K := K)).isOpenMap_subtype_val _ h1
    exact (Homeomorph.mulLeft p.2.1.1).isOpenMap _ h2
  let B : Set (principalIntegralArchSubgroup K) :=
    (Subtype.val : principalIntegralArchSubgroup K → IdeleGroup (𝓞 K) K) ⁻¹' A
  have hB_open : IsOpen B := hA_open_G.preimage continuous_subtype_val
  have hB_mem : mulProdHom K p ∈ B := by
    refine ⟨ofInfiniteIdele (𝓞 K) K p.1 * ofFiniteIdele (𝓞 K) K p.2.2.1, ?_, rfl⟩
    refine ⟨⟨ofInfiniteIdele (𝓞 K) K p.1 * ofFiniteIdele (𝓞 K) K p.2.2.1,
      mem_integralArchSubgroup_iff.mpr (by simp [p.2.2.2])⟩, ?_, rfl⟩
    exact ⟨(p.1, p.2.2), ⟨hp1V₀, hp22W₀⟩, rfl⟩
  have hB_sub : B ⊆ mulProdHom K '' U := by
    rintro ⟨z, hz⟩ ⟨w, ⟨⟨w', hw'⟩, ⟨⟨x, u⟩, ⟨hxV₀, huW₀⟩, hxu⟩, rfl⟩, hzw⟩
    refine ⟨(x, p.2.1, u), hVT ⟨hV₀_sub hxV₀, hSW ⟨hp21S, hW₀_sub huW₀⟩⟩, ?_⟩
    apply Subtype.ext
    rw [← hzw]
    change p.2.1.1 * (ofInfiniteIdele (𝓞 K) K x * ofFiniteIdele (𝓞 K) K u.1) = p.2.1.1 * w'
    congr 1
    exact congrArg Subtype.val hxu
  exact Filter.mem_of_superset (hB_open.mem_nhds hB_mem) hB_sub

variable (K) in
/-- Diagonal embedding of global units $\mathcal{O}_K^\times$ into the kernel of `mulProdHom K`:
$$\varepsilon \longmapsto (\varepsilon_\infty, \varepsilon^{-1}, \varepsilon_f).$$ -/
def unitKerEmbedding :
    (𝓞 K)ˣ →*
      (InfiniteAdeleRing K)ˣ × principalSubgroup (𝓞 K) K × integralUnits (𝓞 K) K where
  toFun u :=
    ((InfiniteIdele.unitEmbedding K u : (InfiniteAdeleRing K)ˣ),
      ⟨unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u⁻¹),
        ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom u⁻¹, rfl⟩⟩,
      ⟨FiniteAdeleRing.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u),
        FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u⟩)
  map_one' := Prod.ext (by simp) (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)))
  map_mul' u v := Prod.ext (by simp) (Prod.ext
    (Subtype.ext <| by
      change unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom (u * v)⁻¹) =
        unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u⁻¹) *
        unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom v⁻¹)
      rw [mul_inv, map_mul, map_mul, mul_comm])
    (Subtype.ext (by simp)))

/-- `unitKerEmbedding K` is injective. -/
theorem unitKerEmbedding_injective : Function.Injective (unitKerEmbedding K) := by
  intro u v h
  have h2 := congrArg (fun p ↦ p.2.1.1) h
  have hinv : Units.map (algebraMap (𝓞 K) K).toMonoidHom u⁻¹ =
      Units.map (algebraMap (𝓞 K) K).toMonoidHom v⁻¹ :=
    unitEmbedding_injective h2
  have hcoe : ((u⁻¹ : (𝓞 K)ˣ) : K) = ((v⁻¹ : (𝓞 K)ˣ) : K) := congrArg Units.val hinv
  exact inv_injective (NumberField.Units.coe_injective K hcoe)

/-- **Exactness of the global multiplication sequence**: the kernel of `mulProdHom K` is
precisely the range of `unitKerEmbedding K`. -/
theorem ker_mulProdHom :
    (mulProdHom K).toMonoidHom.ker = (unitKerEmbedding K).range := by
  ext ⟨x, ⟨a, ha⟩, ⟨u, hu⟩⟩
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hker
    have hval : a * (ofInfiniteIdele (𝓞 K) K x * ofFiniteIdele (𝓞 K) K u) = 1 :=
      congrArg Subtype.val hker
    obtain ⟨α, rfl⟩ := ha
    have ha_inv : unitEmbedding (𝓞 K) K α⁻¹ =
        ofInfiniteIdele (𝓞 K) K x * ofFiniteIdele (𝓞 K) K u := by
      rw [map_inv]
      exact inv_eq_of_mul_eq_one_right hval
    have hmem_cong : unitEmbedding (𝓞 K) K α⁻¹ ∈ ideleCongruenceSubgroup (Modulus.one K) := by
      rw [ha_inv]
      exact mem_integralArchSubgroup_iff.mpr (by simp [hu])
    rw [unitEmbedding_mem_ideleCongruenceSubgroup_iff, Subgroup.mem_map] at hmem_cong
    obtain ⟨ε, _, hε⟩ := hmem_cong
    refine ⟨ε, ?_⟩
    have hα : α = Units.map (algebraMap (𝓞 K) K).toMonoidHom ε⁻¹ := by
      rw [map_inv, hε, inv_inv]
    have hα_inv_eq : unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom ε) =
        ofInfiniteIdele (𝓞 K) K x * ofFiniteIdele (𝓞 K) K u := by
      rw [hε, ha_inv]
    refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · have hinf := congrArg toInfiniteIdele hα_inv_eq
      simp only [map_mul, toInfiniteIdele_ofInfiniteIdele, toInfiniteIdele_ofFiniteIdele,
        mul_one] at hinf
      change (InfiniteIdele.unitEmbedding K ε : (InfiniteAdeleRing K)ˣ) = x
      rw [← hinf]
      apply Units.ext
      rw [toInfiniteIdele_apply, coe_archFiniteEquiv_fst, val_unitEmbedding_apply]
      funext w
      rw [InfiniteIdele.coe_unitEmbedding_apply]
      rfl
    · change unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom ε⁻¹) =
        unitEmbedding (𝓞 K) K α
      rw [hα]
    · have hfin := congrArg (toFiniteIdele (𝓞 K) K) hα_inv_eq
      change FiniteAdeleRing.unitEmbedding (𝓞 K) K
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom ε) = u
      simpa using hfin
  · rintro ⟨ε, hε⟩
    rw [← hε]
    apply Subtype.ext
    change unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom ε⁻¹) *
        (ofInfiniteIdele (𝓞 K) K (InfiniteIdele.unitEmbedding K ε : (InfiniteAdeleRing K)ˣ) *
          ofFiniteIdele (𝓞 K) K
            (FiniteAdeleRing.unitEmbedding (𝓞 K) K
              (Units.map (algebraMap (𝓞 K) K).toMonoidHom ε))) = 1
    have hprod :
        ofInfiniteIdele (𝓞 K) K (InfiniteIdele.unitEmbedding K ε : (InfiniteAdeleRing K)ˣ) *
        ofFiniteIdele (𝓞 K) K
          (FiniteAdeleRing.unitEmbedding (𝓞 K) K
            (Units.map (algebraMap (𝓞 K) K).toMonoidHom ε)) =
        unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom ε) := by
      apply Units.ext
      rw [Units.val_mul, coe_ofInfiniteIdele, coe_ofFiniteIdele, val_unitEmbedding_apply]
      apply Prod.ext
      · change ((InfiniteIdele.unitEmbedding K ε : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) *
            1 = (algebraMap K (AdeleRing (𝓞 K) K) (ε : K)).1
        rw [mul_one]
        funext w
        rw [InfiniteIdele.coe_unitEmbedding_apply]
        rfl
      · change 1 * ((FiniteAdeleRing.unitEmbedding (𝓞 K) K
            (Units.map (algebraMap (𝓞 K) K).toMonoidHom ε) : FiniteAdeleRing (𝓞 K) K)) =
          (algebraMap K (AdeleRing (𝓞 K) K) (ε : K)).2
        rw [one_mul]
        rfl
    rw [hprod, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]

variable (K) in
/-- **Topological group isomorphism for the global multiplication sequence**:
$$(K_\infty^\times \times K^\times \times \widehat{\mathcal{O}}_K^\times) / \mathcal{O}_K^\times
  \simeq_{\mathrm{top}} K^\times(K_\infty^\times \times \widehat{\mathcal{O}}_K^\times).$$ -/
def mulProdQuotientEquiv :
    ((InfiniteAdeleRing K)ˣ × principalSubgroup (𝓞 K) K × integralUnits (𝓞 K) K) ⧸
        (unitKerEmbedding K).range ≃ₜ*
      principalIntegralArchSubgroup K :=
  (Subgroup.quotientContinuousMulEquivOfEq (ker_mulProdHom (K := K)).symm).trans <|
    ContinuousMulEquiv.quotientKerEquivOfSurjective (mulProdHom K).toMonoidHom
      ((isOpenMap_mulProdHom (K := K)).isStrictMap (mulProdHom K).continuous)
      (mulProdHom_surjective (K := K))

/-- Every principal idele has idele norm `1`. -/
private lemma ideleNorm_eq_one_of_mem_principal {a : IdeleGroup (𝓞 K) K}
    (ha : a ∈ principalSubgroup (𝓞 K) K) : ideleNorm a = 1 := by
  obtain ⟨α, rfl⟩ := ha
  exact ideleNorm_unitEmbedding α

private lemma mulProdNormOne_mem_normOne
    (p : InfiniteIdele.normOne K × principalSubgroup (𝓞 K) K × integralUnits (𝓞 K) K) :
    p.2.1.1 * (ofInfiniteIdele (𝓞 K) K p.1.1 * ofFiniteIdele (𝓞 K) K p.2.2.1) ∈ normOne K := by
  rw [mem_normOne_iff, map_mul, ideleNorm_eq_one_of_mem_principal p.2.1.2, one_mul,
    ideleNorm_ofInfiniteIdele_mul_ofFiniteIdele p.1.1 p.2.2.2,
    InfiniteIdele.mem_normOne_iff.mp p.1.2]

private lemma mulProdNormOne_mem_subgroup
    (p : InfiniteIdele.normOne K × principalSubgroup (𝓞 K) K × integralUnits (𝓞 K) K) :
    (⟨p.2.1.1 * (ofInfiniteIdele (𝓞 K) K p.1.1 * ofFiniteIdele (𝓞 K) K p.2.2.1),
      mulProdNormOne_mem_normOne p⟩ : normOne K) ∈ principalIntegralArchNormOneSubgroup K := by
  rw [principalIntegralArchNormOneSubgroup_eq_subgroupOf, Subgroup.mem_subgroupOf]
  exact Subgroup.mul_mem_sup p.2.1.2 (mem_integralArchSubgroup_iff.mpr (by simp [p.2.2.2]))

variable (K) in
/-- Norm-one multiplication homomorphism
$$K_\infty^{\times,1} \times K^\times \times \widehat{\mathcal{O}}_K^\times \longrightarrow
  K^\times(K_\infty^{\times,1} \times \widehat{\mathcal{O}}_K^\times).$$ -/
def mulProdNormOneHom :
    (InfiniteIdele.normOne K × principalSubgroup (𝓞 K) K × integralUnits (𝓞 K) K) →ₜ*
      principalIntegralArchNormOneSubgroup K where
  toFun p :=
    ⟨⟨p.2.1.1 * (ofInfiniteIdele (𝓞 K) K p.1.1 * ofFiniteIdele (𝓞 K) K p.2.2.1),
        mulProdNormOne_mem_normOne p⟩,
      mulProdNormOne_mem_subgroup p⟩
  map_one' := Subtype.ext (Subtype.ext (by simp))
  map_mul' p q := Subtype.ext <| Subtype.ext <| by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul]
    ac_rfl
  continuous_toFun := by
    have h1 : Continuous
        (fun p : InfiniteIdele.normOne K × principalSubgroup (𝓞 K) K × integralUnits (𝓞 K) K ↦
          (⟨p.2.1.1 * (ofInfiniteIdele (𝓞 K) K p.1.1 * ofFiniteIdele (𝓞 K) K p.2.2.1),
            mulProdNormOne_mem_normOne p⟩ : normOne K)) :=
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
        ((continuous_ofInfiniteIdele.comp (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_ofFiniteIdele.comp
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))).subtype_mk _
    exact h1.subtype_mk _

/-- `mulProdNormOneHom K` is surjective onto
$K^\times(K_\infty^{\times,1} \times \widehat{\mathcal{O}}_K^\times)$. -/
theorem mulProdNormOneHom_surjective : Function.Surjective (mulProdNormOneHom K) := by
  rintro ⟨x, hx⟩
  obtain ⟨_, ⟨α, rfl⟩, y, hy, hxy⟩ := Subgroup.mem_sup.mp hx
  let p := integralArchNormOneEquiv K ⟨y, hy⟩
  refine ⟨(p.1, ⟨unitEmbedding (𝓞 K) K α, ⟨α, rfl⟩⟩, p.2), Subtype.ext (Subtype.ext ?_)⟩
  change unitEmbedding (𝓞 K) K α *
      (ofInfiniteIdele (𝓞 K) K p.1.1 * ofFiniteIdele (𝓞 K) K p.2.1) = x.1
  have hy_eq : ofInfiniteIdele (𝓞 K) K p.1.1 * ofFiniteIdele (𝓞 K) K p.2.1 = y.1 :=
    ofInfiniteIdele_mul_ofFiniteIdele y.1
  rw [hy_eq]
  exact congrArg Subtype.val hxy

/-- `mulProdNormOneHom K` is an open map. -/
theorem isOpenMap_mulProdNormOneHom : IsOpenMap (mulProdNormOneHom K) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨p, hpU, rfl⟩
  have hmem : U ∈ nhds p.1 ×ˢ (nhds p.2.1 ×ˢ nhds p.2.2) := by
    have h1 := hU.mem_nhds hpU
    rwa [nhds_prod_eq, nhds_prod_eq] at h1
  rw [Filter.mem_prod_iff] at hmem
  obtain ⟨V, hV, T, hT, hVT⟩ := hmem
  rw [Filter.mem_prod_iff] at hT
  obtain ⟨S, hS, W, hW, hSW⟩ := hT
  obtain ⟨V₀, hV₀_sub, hV₀_open, hp1V₀⟩ := mem_nhds_iff.mp hV
  obtain ⟨W₀, hW₀_sub, hW₀_open, hp22W₀⟩ := mem_nhds_iff.mp hW
  have hp21S : p.2.1 ∈ S := mem_of_mem_nhds hS
  have hp21_norm : p.2.1.1 ∈ normOne K :=
    mem_normOne_iff.mpr (ideleNorm_eq_one_of_mem_principal p.2.1.2)
  let a₀ : normOne K := ⟨p.2.1.1, hp21_norm⟩
  let A : Set (normOne K) :=
    (fun z : normOne K ↦ a₀ * z) ''
      ((Subtype.val : integralArchNormOneSubgroup K → normOne K) ''
        ((integralArchNormOneEquiv K).symm '' (V₀ ×ˢ W₀)))
  have hA_open : IsOpen A := by
    have h1 : IsOpen ((integralArchNormOneEquiv K).symm '' (V₀ ×ˢ W₀)) :=
      (integralArchNormOneEquiv K).symm.toHomeomorph.isOpenMap _ (hV₀_open.prod hW₀_open)
    have h2 : IsOpen ((Subtype.val : integralArchNormOneSubgroup K → normOne K) ''
        ((integralArchNormOneEquiv K).symm '' (V₀ ×ˢ W₀))) :=
      (isOpen_integralArchNormOneSubgroup (K := K)).isOpenMap_subtype_val _ h1
    exact (Homeomorph.mulLeft a₀).isOpenMap _ h2
  let B : Set (principalIntegralArchNormOneSubgroup K) :=
    (Subtype.val : principalIntegralArchNormOneSubgroup K → normOne K) ⁻¹' A
  have hB_open : IsOpen B := hA_open.preimage continuous_subtype_val
  have hB_mem : mulProdNormOneHom K p ∈ B := by
    refine ⟨((integralArchNormOneEquiv K).symm (p.1, p.2.2) : normOne K), ?_, ?_⟩
    · refine ⟨(integralArchNormOneEquiv K).symm (p.1, p.2.2),
        ⟨(p.1, p.2.2), ⟨hp1V₀, hp22W₀⟩, rfl⟩, rfl⟩
    · apply Subtype.ext
      rfl
  have hB_sub : B ⊆ mulProdNormOneHom K '' U := by
    rintro ⟨z, hz⟩ ⟨w, ⟨⟨w', hw'⟩, ⟨⟨x, u⟩, ⟨hxV₀, huW₀⟩, hxu⟩, rfl⟩, hzw⟩
    refine ⟨(x, p.2.1, u), hVT ⟨hV₀_sub hxV₀, hSW ⟨hp21S, hW₀_sub huW₀⟩⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    have hzw' := congrArg Subtype.val hzw
    rw [← hzw']
    change p.2.1.1 * (ofInfiniteIdele (𝓞 K) K x.1 * ofFiniteIdele (𝓞 K) K u.1) =
      p.2.1.1 * w'.1
    congr 1
    exact congrArg (fun t : integralArchNormOneSubgroup K ↦ t.1.1) hxu
  exact Filter.mem_of_superset (hB_open.mem_nhds hB_mem) hB_sub

variable (K) in
/-- Diagonal embedding of global units $\mathcal{O}_K^\times$ into the kernel of
`mulProdNormOneHom K`. -/
def unitKerNormOneEmbedding :
    (𝓞 K)ˣ →*
      InfiniteIdele.normOne K × principalSubgroup (𝓞 K) K × integralUnits (𝓞 K) K where
  toFun u :=
    (InfiniteIdele.unitEmbedding K u,
      ⟨unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u⁻¹),
        ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom u⁻¹, rfl⟩⟩,
      ⟨FiniteAdeleRing.unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u),
        FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u⟩)
  map_one' := Prod.ext (by simp) (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)))
  map_mul' u v := Prod.ext (by simp) (Prod.ext
    (Subtype.ext <| by
      change unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom (u * v)⁻¹) =
        unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u⁻¹) *
        unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom v⁻¹)
      rw [mul_inv, map_mul, map_mul, mul_comm])
    (Subtype.ext (by simp)))

/-- `unitKerNormOneEmbedding K` is injective. -/
theorem unitKerNormOneEmbedding_injective : Function.Injective (unitKerNormOneEmbedding K) := by
  intro u v h
  have h2 := congrArg (fun p ↦ p.2.1.1) h
  have hinv : Units.map (algebraMap (𝓞 K) K).toMonoidHom u⁻¹ =
      Units.map (algebraMap (𝓞 K) K).toMonoidHom v⁻¹ :=
    unitEmbedding_injective h2
  exact inv_injective (NumberField.Units.coe_injective K (congrArg Units.val hinv))

/-- **Exactness of the norm-one multiplication sequence**: the kernel of `mulProdNormOneHom K`
is precisely the range of `unitKerNormOneEmbedding K`. -/
theorem ker_mulProdNormOneHom :
    (mulProdNormOneHom K).toMonoidHom.ker = (unitKerNormOneEmbedding K).range := by
  ext ⟨x, a, u⟩
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  have hiff : (mulProdNormOneHom K).toMonoidHom (x, a, u) = 1 ↔
      (mulProdHom K).toMonoidHom (x.1, a, u) = 1 := by
    constructor <;> intro h
    · exact Subtype.ext (congrArg (fun t : principalIntegralArchNormOneSubgroup K ↦ t.1.1) h)
    · apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun t : principalIntegralArchSubgroup K ↦ t.1) h
  rw [hiff, ← MonoidHom.mem_ker, ker_mulProdHom, MonoidHom.mem_range]
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨ε, Prod.ext (Subtype.ext (congrArg Prod.fst hε))
      (Prod.ext (congrArg (fun p ↦ p.2.1) hε) (congrArg (fun p ↦ p.2.2) hε))⟩
  · rintro ⟨ε, hε⟩
    refine ⟨ε, Prod.ext (congrArg (fun p ↦ p.1.1) hε)
      (Prod.ext (congrArg (fun p ↦ p.2.1) hε) (congrArg (fun p ↦ p.2.2) hε))⟩

variable (K) in
/-- **Topological group isomorphism for the norm-one multiplication sequence**:
$$(K_\infty^{\times,1} \times K^\times \times \widehat{\mathcal{O}}_K^\times) /
    \mathcal{O}_K^\times \simeq_{\mathrm{top}}
  K^\times(K_\infty^{\times,1} \times \widehat{\mathcal{O}}_K^\times).$$ -/
def mulProdNormOneQuotientEquiv :
    (InfiniteIdele.normOne K × principalSubgroup (𝓞 K) K × integralUnits (𝓞 K) K) ⧸
        (unitKerNormOneEmbedding K).range ≃ₜ*
      principalIntegralArchNormOneSubgroup K :=
  (Subgroup.quotientContinuousMulEquivOfEq (ker_mulProdNormOneHom (K := K)).symm).trans <|
    ContinuousMulEquiv.quotientKerEquivOfSurjective (mulProdNormOneHom K).toMonoidHom
      ((isOpenMap_mulProdNormOneHom (K := K)).isStrictMap (mulProdNormOneHom K).continuous)
      (mulProdNormOneHom_surjective (K := K))

/-! ### Ideal class group quotient and finite coset decomposition -/

variable (K) in
/-- The ideal class homomorphism $\mathrm{GL}_1(\mathbb{A}_K) \to \mathrm{Cl}_K$ reading the
class of the finite component of an idele. -/
def toClassGroupHom : IdeleGroup (𝓞 K) K →* ClassGroup (𝓞 K) :=
  (FiniteAdeleRing.toClassGroup (𝓞 K) K).comp (toFiniteIdele (𝓞 K) K)

/-- `toClassGroupHom K` is surjective. -/
theorem toClassGroupHom_surjective : Function.Surjective (toClassGroupHom K) := by
  intro c
  obtain ⟨b, _, hb⟩ := ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq (K := K) c
  exact ⟨b, hb⟩

/-- The kernel of `toClassGroupHom K` is `principalIntegralArchSubgroup K`. -/
theorem ker_toClassGroupHom :
    (toClassGroupHom K).ker = principalIntegralArchSubgroup K := by
  ext x
  rw [MonoidHom.mem_ker, toClassGroupHom, MonoidHom.comp_apply,
    ← MonoidHom.mem_ker, FiniteAdeleRing.ker_toClassGroup, Subgroup.mem_sup,
    principalIntegralArchSubgroup, Subgroup.mem_sup]
  constructor
  · rintro ⟨f, hf, _, ⟨α, rfl⟩, hfa⟩
    refine ⟨unitEmbedding (𝓞 K) K α, ⟨α, rfl⟩,
      x * (unitEmbedding (𝓞 K) K α)⁻¹, ?_, by rw [mul_comm, inv_mul_cancel_right]⟩
    rw [mem_integralArchSubgroup_iff, map_mul, map_inv, toFiniteIdele_unitEmbedding, ← hfa,
      mul_inv_cancel_right]
    exact hf
  · rintro ⟨_, ⟨α, rfl⟩, y, hy, rfl⟩
    refine ⟨toFiniteIdele (𝓞 K) K y, mem_integralArchSubgroup_iff.mp hy,
      FiniteAdeleRing.unitEmbedding (𝓞 K) K α, ⟨α, rfl⟩, ?_⟩
    rw [map_mul, toFiniteIdele_unitEmbedding, mul_comm]

/-- `toClassGroupHom K` restricted to $\mathrm{GL}_1(\mathbb{A}_K)^1$ is surjective onto
$\mathrm{Cl}_K$. -/
theorem toClassGroupHom_normOne_surjective :
    Function.Surjective ((toClassGroupHom K).domRestrict (normOne K)) := by
  intro c
  obtain ⟨b, hb1, hbc⟩ := ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq (K := K) c
  exact ⟨⟨b, mem_normOne_iff.mpr hb1⟩, hbc⟩

/-- The kernel of `toClassGroupHom K` restricted to $\mathrm{GL}_1(\mathbb{A}_K)^1$ is
`principalIntegralArchNormOneSubgroup K`. -/
theorem ker_toClassGroupHom_normOne :
    ((toClassGroupHom K).domRestrict (normOne K)).ker =
      principalIntegralArchNormOneSubgroup K := by
  rw [MonoidHom.ker_domRestrict, ker_toClassGroupHom,
    principalIntegralArchNormOneSubgroup_eq_subgroupOf]

variable (K) in
/-- **Class group quotient of $\mathrm{GL}_1(\mathbb{A}_K)$**:
$$\mathrm{GL}_1(\mathbb{A}_K) / K^\times(K_\infty^\times \times \widehat{\mathcal{O}}_K^\times)
  \simeq^* \mathrm{Cl}_K.$$ -/
def quotientPrincipalIntegralArchEquivClassGroup :
    IdeleGroup (𝓞 K) K ⧸ principalIntegralArchSubgroup K ≃* ClassGroup (𝓞 K) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_toClassGroupHom (K := K)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (toClassGroupHom K)
      (toClassGroupHom_surjective (K := K)))

variable (K) in
/-- **Class group quotient of $\mathrm{GL}_1(\mathbb{A}_K)^1$**:
$$\mathrm{GL}_1(\mathbb{A}_K)^1 /
    K^\times(K_\infty^{\times,1} \times \widehat{\mathcal{O}}_K^\times)
  \simeq^* \mathrm{Cl}_K.$$ -/
def quotientPrincipalIntegralArchNormOneEquivClassGroup :
    normOne K ⧸ principalIntegralArchNormOneSubgroup K ≃* ClassGroup (𝓞 K) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_toClassGroupHom_normOne (K := K)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ((toClassGroupHom K).domRestrict (normOne K))
      (toClassGroupHom_normOne_surjective (K := K)))

/-! ### Norm-one ideal class representatives and global fundamental domains $E_K^1$ and $E_K$ -/

variable (K) in
/-- A family of norm-one idele representatives $a : \mathrm{Cl}_K \to \mathrm{GL}_1(\mathbb{A}_K)^1$
representing every ideal class $c \in \mathrm{Cl}_K$. -/
structure ClassGroupReps where
  /-- The chosen norm-one idele representative of each ideal class. -/
  rep : ClassGroup (𝓞 K) → normOne K
  /-- Each representative maps to its ideal class under `toClassGroupHom K`. -/
  toClassGroup_rep : ∀ c : ClassGroup (𝓞 K), toClassGroupHom K (rep c).1 = c

variable (K) in
/-- Canonical choice of norm-one ideal class representatives with $a_1 = 1$. -/
def defaultClassGroupReps : ClassGroupReps K where
  rep c := by
    classical
    exact if hc : c = 1 then 1
      else ⟨(ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq (K := K) c).choose,
        mem_normOne_iff.mpr
          (ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq (K := K) c).choose_spec.1⟩
  toClassGroup_rep c := by
    classical
    by_cases hc : c = 1
    · subst hc
      simp [toClassGroupHom]
    · simp only [dite_eq_right, hc, not_false_eq_true]
      exact (ClassGroup.exists_ideleNorm_eq_one_and_toClassGroup_eq (K := K) c).choose_spec.2

/-- The default representative of the trivial ideal class is `1`. -/
@[simp]
theorem defaultClassGroupReps_one : (defaultClassGroupReps K).rep 1 = 1 := by
  classical
  simp [defaultClassGroupReps]

/-- The basic norm-one block $E_0 \times \widehat{\mathcal{O}}_K^\times$ embedded into
$\mathrm{GL}_1(\mathbb{A}_K)^1$. -/
def archBlockNormOne (v₀ : InfinitePlace K) : Set (normOne K) :=
  (Subtype.val : integralArchNormOneSubgroup K → normOne K) ''
    ((integralArchNormOneEquiv K).symm ''
      (InfiniteIdele.archFundamentalDomain v₀ ×ˢ (Set.univ : Set (integralUnits (𝓞 K) K))))

/-- Membership in `archBlockNormOne v₀`. -/
theorem mem_archBlockNormOne_iff {v₀ : InfinitePlace K} {x : normOne K} :
    x ∈ archBlockNormOne v₀ ↔
      ∃ hx : toFiniteIdele (𝓞 K) K x.1 ∈ integralUnits (𝓞 K) K,
        (integralArchNormOneEquiv K ⟨x, mem_integralArchNormOneSubgroup_iff.mpr hx⟩).1 ∈
          InfiniteIdele.archFundamentalDomain v₀ := by
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨⟨xinf, ufin⟩, ⟨hxinf, _⟩, hpair⟩, rfl⟩
    have hx : toFiniteIdele (𝓞 K) K y.1 ∈ integralUnits (𝓞 K) K :=
      mem_integralArchNormOneSubgroup_iff.mp hy
    refine ⟨hx, ?_⟩
    have heq : (integralArchNormOneEquiv K ⟨y, hy⟩).1 = xinf := by
      have h1 := congrArg (integralArchNormOneEquiv K) hpair
      rw [ContinuousMulEquiv.apply_symm_apply] at h1
      exact congrArg Prod.fst h1.symm
    simpa [heq] using hxinf
  · rintro ⟨hx, hinf⟩
    let y : integralArchNormOneSubgroup K := ⟨x, mem_integralArchNormOneSubgroup_iff.mpr hx⟩
    refine ⟨y, ⟨integralArchNormOneEquiv K y, ⟨hinf, Set.mem_univ _⟩,
      (integralArchNormOneEquiv K).symm_apply_apply y⟩, rfl⟩

/-- `archBlockNormOne v₀` has compact closure in $\mathrm{GL}_1(\mathbb{A}_K)^1$. -/
theorem isCompact_closure_archBlockNormOne (v₀ : InfinitePlace K) :
    IsCompact (closure (archBlockNormOne v₀)) := by
  have hcomp_prod :
      IsCompact (closure (InfiniteIdele.archFundamentalDomain v₀) ×ˢ
        (Set.univ : Set (integralUnits (𝓞 K) K))) := by
    have hcomp_u : IsCompact (Set.univ : Set (integralUnits (𝓞 K) K)) := by
      have hsub : IsCompact (integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :=
        TauCeti.isCompact_integralUnits (𝓞 K) K
      exact isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp hsub)
    exact (InfiniteIdele.isCompact_closure_archFundamentalDomain v₀).prod hcomp_u
  have hcomp_img :
      IsCompact ((Subtype.val : integralArchNormOneSubgroup K → normOne K) ''
        ((integralArchNormOneEquiv K).symm ''
          (closure (InfiniteIdele.archFundamentalDomain v₀) ×ˢ
            (Set.univ : Set (integralUnits (𝓞 K) K))))) :=
    (hcomp_prod.image (integralArchNormOneEquiv K).symm.continuous).image continuous_subtype_val
  refine hcomp_img.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcomp_img.isClosed)
  rintro _ ⟨y, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
  exact ⟨_, ⟨p, ⟨subset_closure hp1, hp2⟩, rfl⟩, rfl⟩

/-- `archBlockNormOne v₀` has nonempty interior in $\mathrm{GL}_1(\mathbb{A}_K)^1$. -/
theorem nonempty_interior_archBlockNormOne (v₀ : InfinitePlace K) :
    (interior (archBlockNormOne v₀)).Nonempty := by
  have hV_open : IsOpen ((Subtype.val : integralArchNormOneSubgroup K → normOne K) ''
      ((integralArchNormOneEquiv K).symm ''
        (interior (InfiniteIdele.archFundamentalDomain v₀) ×ˢ
          (Set.univ : Set (integralUnits (𝓞 K) K))))) := by
    have h1 : IsOpen ((integralArchNormOneEquiv K).symm ''
        (interior (InfiniteIdele.archFundamentalDomain v₀) ×ˢ
          (Set.univ : Set (integralUnits (𝓞 K) K)))) :=
      (integralArchNormOneEquiv K).symm.toHomeomorph.isOpenMap _
        (isOpen_interior.prod isOpen_univ)
    exact (isOpen_integralArchNormOneSubgroup (K := K)).isOpenMap_subtype_val _ h1
  have hV_sub : (Subtype.val : integralArchNormOneSubgroup K → normOne K) ''
      ((integralArchNormOneEquiv K).symm ''
        (interior (InfiniteIdele.archFundamentalDomain v₀) ×ˢ
          (Set.univ : Set (integralUnits (𝓞 K) K)))) ⊆ archBlockNormOne v₀ := by
    rintro _ ⟨y, ⟨p, ⟨hp1, hp2⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨p, ⟨interior_subset hp1, hp2⟩, rfl⟩, rfl⟩
  obtain ⟨x₀, hx₀⟩ := InfiniteIdele.nonempty_interior_archFundamentalDomain v₀
  exact ⟨_, interior_maximal hV_sub hV_open
    ⟨_, ⟨(x₀, 1), ⟨hx₀, Set.mem_univ _⟩, rfl⟩, rfl⟩⟩

/-- **The global norm-one fundamental domain** $E_K^1 \subset \mathrm{GL}_1(\mathbb{A}_K)^1$ for
the multiplicative action of $K^\times$:
$$E_K^1 = \bigsqcup_{c \in \mathrm{Cl}_K} a_c \cdot
  (E_0 \times \widehat{\mathcal{O}}_K^\times).$$ -/
def globalNormOneFundamentalDomain (v₀ : InfinitePlace K) (reps : ClassGroupReps K) :
    Set (normOne K) :=
  ⋃ c : ClassGroup (𝓞 K),
    (fun y : normOne K ↦ reps.rep c * y) '' archBlockNormOne v₀

/-- The pieces $a_c \cdot (E_0 \times \widehat{\mathcal{O}}_K^\times)$ in
`globalNormOneFundamentalDomain v₀ reps` are pairwise disjoint (having distinct ideal classes). -/
theorem pairwise_disjoint_globalNormOneFundamentalDomain_pieces (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) :
    Pairwise (Function.onFun Disjoint fun c : ClassGroup (𝓞 K) ↦
      (fun y : normOne K ↦ reps.rep c * y) '' archBlockNormOne v₀) := by
  intro c₁ c₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
  dsimp only at hxy
  have hcl : ∀ y ∈ archBlockNormOne v₀, toClassGroupHom K y.1 = 1 := by
    intro y hy
    obtain ⟨hfin, _⟩ := mem_archBlockNormOne_iff.mp hy
    rw [← MonoidHom.mem_ker, ker_toClassGroupHom]
    exact Subgroup.mem_sup_right (mem_integralArchSubgroup_iff.mpr hfin)
  have h1 : toClassGroupHom K (reps.rep c₁ * y₁).1 = c₁ := by
    rw [Subgroup.coe_mul, map_mul, reps.toClassGroup_rep c₁, hcl y₁ hy₁, mul_one]
  have h2 : toClassGroupHom K (reps.rep c₂ * y₂).1 = c₂ := by
    rw [Subgroup.coe_mul, map_mul, reps.toClassGroup_rep c₂, hcl y₂ hy₂, mul_one]
  rw [hxy] at h2
  exact hne (h1.symm.trans h2)

/-- **Relative compactness of $E_K^1$ in $\mathrm{GL}_1(\mathbb{A}_K)^1$**:
$\overline{E_K^1}$ is compact. -/
theorem isCompact_closure_globalNormOneFundamentalDomain (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) :
    IsCompact (closure (globalNormOneFundamentalDomain v₀ reps)) := by
  have hfin : (Set.univ : Set (ClassGroup (𝓞 K))).Finite := Set.finite_univ
  rw [globalNormOneFundamentalDomain, closure_iUnion_of_finite]
  refine isCompact_iUnion fun c ↦ ?_
  have hcl : closure ((fun y : normOne K ↦ reps.rep c * y) '' archBlockNormOne v₀) =
      (fun y : normOne K ↦ reps.rep c * y) '' closure (archBlockNormOne v₀) :=
    ((Homeomorph.mulLeft (reps.rep c)).image_closure _).symm
  rw [hcl]
  exact (isCompact_closure_archBlockNormOne v₀).image (continuous_const.mul continuous_id)

/-- **Relative compactness of $E_K^1$ in $\mathrm{GL}_1(\mathbb{A}_K)$**. -/
theorem isCompact_closure_coe_globalNormOneFundamentalDomain (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) :
    IsCompact (closure ((Subtype.val : normOne K → IdeleGroup (𝓞 K) K) ''
      globalNormOneFundamentalDomain v₀ reps)) := by
  have hcl : closure ((Subtype.val : normOne K → IdeleGroup (𝓞 K) K) ''
        globalNormOneFundamentalDomain v₀ reps) =
      (Subtype.val : normOne K → IdeleGroup (𝓞 K) K) ''
        closure (globalNormOneFundamentalDomain v₀ reps) :=
    (isClosed_normOne (K := K)).isClosedEmbedding_subtypeVal.closure_image_eq _
  rw [hcl]
  exact (isCompact_closure_globalNormOneFundamentalDomain v₀ reps).image continuous_subtype_val

/-- **Nonempty interior of $E_K^1$ in $\mathrm{GL}_1(\mathbb{A}_K)^1$.** -/
theorem nonempty_interior_globalNormOneFundamentalDomain (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) :
    (interior (globalNormOneFundamentalDomain v₀ reps)).Nonempty := by
  obtain ⟨y, hy⟩ := nonempty_interior_archBlockNormOne v₀
  have hsub : (fun z : normOne K ↦ reps.rep 1 * z) '' archBlockNormOne v₀ ⊆
      globalNormOneFundamentalDomain v₀ reps :=
    Set.subset_iUnion (fun c ↦ (fun z : normOne K ↦ reps.rep c * z) '' archBlockNormOne v₀) 1
  have himg : interior ((fun z : normOne K ↦ reps.rep 1 * z) '' archBlockNormOne v₀) =
      (fun z : normOne K ↦ reps.rep 1 * z) '' interior (archBlockNormOne v₀) :=
    ((Homeomorph.mulLeft (reps.rep 1)).image_interior _).symm
  have hmem : reps.rep 1 * y ∈
      interior ((fun z : normOne K ↦ reps.rep 1 * z) '' archBlockNormOne v₀) := by
    rw [himg]
    exact ⟨y, hy, rfl⟩
  exact ⟨reps.rep 1 * y, interior_mono hsub hmem⟩

/-- **Strict fundamental domain property of $E_K^1$ for $K^\times$ acting on
$\mathrm{GL}_1(\mathbb{A}_K)^1$**: every $x \in \mathrm{GL}_1(\mathbb{A}_K)^1$ admits a unique
$\alpha \in K^\times$ such that $\alpha \cdot x \in E_K^1$. -/
theorem existsUnique_principal_mul_mem_globalNormOneFundamentalDomain (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) (x : normOne K) :
    ∃! α : Kˣ, principalNormOne K α * x ∈ globalNormOneFundamentalDomain v₀ reps := by
  -- Step 1: let `c` be the ideal class of `x`, so `(reps.rep c)⁻¹ * x` lies in
  -- `principalIntegralArchNormOneSubgroup K`.
  let c : ClassGroup (𝓞 K) := toClassGroupHom K x.1
  have hmem_ker : (reps.rep c)⁻¹ * x ∈ principalIntegralArchNormOneSubgroup K := by
    rw [← ker_toClassGroupHom_normOne, MonoidHom.mem_ker, MonoidHom.domRestrict_apply,
      Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, reps.toClassGroup_rep c]
    exact inv_mul_cancel c
  obtain ⟨_, ⟨β, rfl⟩, y, hy, hxy⟩ := Subgroup.mem_sup.mp hmem_ker
  -- `principalNormOne K β * y = (reps.rep c)⁻¹ * x`, so `β⁻¹ * x = reps.rep c * y` with
  -- `y ∈ K_∞^{×,1} × 𝒪̂^×`.
  let y_inf : InfiniteIdele.normOne K := (integralArchNormOneEquiv K ⟨y, hy⟩).1
  obtain ⟨u, hu_mem, hu_uniq⟩ :=
    InfiniteIdele.existsUnique_unit_mul_mem_archFundamentalDomain v₀ y_inf
  let α₀ : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u * β⁻¹
  have hprod_eq (α : Kˣ) :
      principalNormOne K α * x =
        reps.rep c * (principalNormOne K (α * β) * y) := by
    have hx_eq : x = reps.rep c * (principalNormOne K β * y) := by
      rw [hxy, mul_inv_cancel_left]
    rw [hx_eq, map_mul]
    ac_rfl
  have hunit_inf (w : (𝓞 K)ˣ) :
      (integralArchNormOneEquiv K
        ⟨principalNormOne K (Units.map (algebraMap (𝓞 K) K).toMonoidHom w) * y,
          mul_mem (mem_integralArchNormOneSubgroup_iff.mpr (by
            simp [FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits])) hy⟩).1 =
        InfiniteIdele.unitEmbedding K w * y_inf := by
    apply Subtype.ext
    apply Units.ext
    change ((toInfiniteIdele (principalNormOne K (Units.map (algebraMap (𝓞 K) K).toMonoidHom w) *
        y).1 : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) =
      ((InfiniteIdele.unitEmbedding K w : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K) *
        ((y_inf : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K)
    rw [Subgroup.coe_mul, map_mul, Units.val_mul]
    congr 1
    · rw [coe_principalNormOne, toInfiniteIdele_apply, coe_archFiniteEquiv_fst,
        val_unitEmbedding_apply]
      funext v
      rw [InfiniteIdele.coe_unitEmbedding_apply]
      rfl
  refine ⟨α₀, ?_, ?_⟩
  · dsimp only
    rw [globalNormOneFundamentalDomain]
    refine Set.mem_iUnion.mpr ⟨c, principalNormOne K (α₀ * β) * y, ?_, (hprod_eq α₀).symm⟩
    have hα₀β : α₀ * β = Units.map (algebraMap (𝓞 K) K).toMonoidHom u := by
      simp [α₀]
    rw [hα₀β, mem_archBlockNormOne_iff]
    refine ⟨?_, ?_⟩
    · rw [Subgroup.coe_mul, map_mul, coe_principalNormOne, toFiniteIdele_unitEmbedding]
      exact mul_mem (FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits u)
        (mem_integralArchNormOneSubgroup_iff.mp hy)
    · simpa only [hunit_inf u] using hu_mem
  · intro α hα
    rw [globalNormOneFundamentalDomain, Set.mem_iUnion] at hα
    obtain ⟨c', z, hz_block, hcz⟩ := hα
    -- First show `c' = c` by comparing ideal classes.
    have hcl_z : toClassGroupHom K z.1 = 1 := by
      obtain ⟨hfin, _⟩ := mem_archBlockNormOne_iff.mp hz_block
      rw [← MonoidHom.mem_ker, ker_toClassGroupHom]
      exact Subgroup.mem_sup_right (mem_integralArchSubgroup_iff.mpr hfin)
    have hcl_α : toClassGroupHom K (principalNormOne K α).1 = 1 := by
      rw [← MonoidHom.mem_ker, ker_toClassGroupHom]
      exact Subgroup.mem_sup_left ⟨α, rfl⟩
    have hc' : c' = c := by
      have h1 : toClassGroupHom K (reps.rep c' * z).1 = c' := by
        rw [Subgroup.coe_mul, map_mul, reps.toClassGroup_rep c', hcl_z, mul_one]
      have h2 : toClassGroupHom K (principalNormOne K α * x).1 = c := by
        rw [Subgroup.coe_mul, map_mul, hcl_α, one_mul]
      exact h1.symm.trans (congrArg (fun t : normOne K ↦ toClassGroupHom K t.1) hcz |>.trans h2)
    subst hc'
    -- Now cancel `reps.rep c`: `principalNormOne K (α * β) * y = z ∈ archBlockNormOne v₀`.
    have hz_eq : principalNormOne K (α * β) * y = z :=
      mul_left_cancel ((hprod_eq α).symm.trans hcz.symm)
    obtain ⟨hz_fin, hz_inf⟩ := mem_archBlockNormOne_iff.mp hz_block
    have hαβ_fin : unitEmbedding (𝓞 K) K (α * β) ∈ ideleCongruenceSubgroup (Modulus.one K) := by
      rw [← integralArchSubgroup, mem_integralArchSubgroup_iff]
      have hmul_fin : toFiniteIdele (𝓞 K) K (principalNormOne K (α * β) * y).1 ∈
          integralUnits (𝓞 K) K := hz_eq ▸ hz_fin
      rw [Subgroup.coe_mul, map_mul, coe_principalNormOne] at hmul_fin
      have hy_fin : toFiniteIdele (𝓞 K) K y.1 ∈ integralUnits (𝓞 K) K :=
        mem_integralArchNormOneSubgroup_iff.mp hy
      simpa using mul_mem hmul_fin (inv_mem hy_fin)
    rw [unitEmbedding_mem_ideleCongruenceSubgroup_iff, Subgroup.mem_map] at hαβ_fin
    obtain ⟨w, _, hw⟩ := hαβ_fin
    have hw_mem : InfiniteIdele.unitEmbedding K w * y_inf ∈
        InfiniteIdele.archFundamentalDomain v₀ := by
      have h1 : (integralArchNormOneEquiv K ⟨principalNormOne K (α * β) * y,
          mem_integralArchNormOneSubgroup_iff.mpr (hz_eq ▸ hz_fin)⟩).1 =
          InfiniteIdele.unitEmbedding K w * y_inf := by
        have hsub : (⟨principalNormOne K (α * β) * y,
            mem_integralArchNormOneSubgroup_iff.mpr (hz_eq ▸ hz_fin)⟩ :
            integralArchNormOneSubgroup K) =
          ⟨principalNormOne K (Units.map (algebraMap (𝓞 K) K).toMonoidHom w) * y,
            mul_mem (mem_integralArchNormOneSubgroup_iff.mpr (by
              simp [FiniteAdeleRing.unitEmbedding_map_algebraMap_mem_integralUnits])) hy⟩ := by
          apply Subtype.ext
          change principalNormOne K (α * β) * y =
            principalNormOne K (Units.map (algebraMap (𝓞 K) K).toMonoidHom w) * y
          rw [hw]
        rw [hsub, hunit_inf w]
      rw [← h1]
      have hsub2 : (⟨principalNormOne K (α * β) * y,
          mem_integralArchNormOneSubgroup_iff.mpr (hz_eq ▸ hz_fin)⟩ :
          integralArchNormOneSubgroup K) =
        ⟨z, mem_integralArchNormOneSubgroup_iff.mpr hz_fin⟩ := Subtype.ext hz_eq
      rw [hsub2]
      exact hz_inf
    have hwu : w = u := hu_uniq w hw_mem
    subst hwu
    exact eq_mul_inv_of_mul_eq hw.symm

/-- Covering form:
$\bigcup_{\alpha \in K^\times} \alpha \cdot E_K^1 = \mathrm{GL}_1(\mathbb{A}_K)^1$. -/
theorem iUnion_principalNormOne_mul_globalNormOneFundamentalDomain (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) :
    (⋃ α : Kˣ, (fun y : normOne K ↦ principalNormOne K α * y) ''
      globalNormOneFundamentalDomain v₀ reps) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨α, hα, -⟩ := existsUnique_principal_mul_mem_globalNormOneFundamentalDomain v₀ reps x
  exact ⟨α⁻¹, principalNormOne K α * x, hα, by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩

/-- Pairwise disjointness: distinct elements of $K^\times$ give disjoint translates of $E_K^1$. -/
theorem pairwise_disjoint_principalNormOne_mul_globalNormOneFundamentalDomain
    (v₀ : InfinitePlace K) (reps : ClassGroupReps K) :
    Pairwise (Function.onFun Disjoint fun α : Kˣ ↦
      (fun y : normOne K ↦ principalNormOne K α * y) ''
        globalNormOneFundamentalDomain v₀ reps) := by
  intro α₁ α₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
  dsimp only at hxy
  have h1 : principalNormOne K α₁⁻¹ * (principalNormOne K α₁ * y₁) ∈
      globalNormOneFundamentalDomain v₀ reps := by
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have h2 : principalNormOne K α₂⁻¹ * (principalNormOne K α₁ * y₁) ∈
      globalNormOneFundamentalDomain v₀ reps := by
    rw [← hxy, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact hy₂
  have huniq := (existsUnique_principal_mul_mem_globalNormOneFundamentalDomain v₀ reps
    (principalNormOne K α₁ * y₁)).unique h1 h2
  exact hne (inv_injective huniq)

/-- **Local finiteness of $K^\times$-translates of $\overline{E_K^1}$**: for every compact subset
$C \subset \mathrm{GL}_1(\mathbb{A}_K)^1$, only finitely many $\alpha \in K^\times$ satisfy
$(\alpha \cdot \overline{E_K^1}) \cap C \neq \emptyset$. -/
theorem finite_principal_mul_closure_globalNormOneFundamentalDomain_inter (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) {C : Set (normOne K)} (hC : IsCompact C) :
    {α : Kˣ |
      ((fun y : normOne K ↦ principalNormOne K α * y) ''
        closure (globalNormOneFundamentalDomain v₀ reps) ∩ C).Nonempty}.Finite := by
  let D : Set (normOne K) :=
    (fun p : normOne K × normOne K ↦ p.1 * p.2⁻¹) ''
      (C ×ˢ closure (globalNormOneFundamentalDomain v₀ reps))
  have hD : IsCompact D :=
    (hC.prod (isCompact_closure_globalNormOneFundamentalDomain v₀ reps)).image
      (continuous_fst.mul (continuous_inv.comp continuous_snd))
  have hclosed : IsClosed ((principalNormOne K).range : Set (normOne K)) :=
    (principalNormOne K).range.isClosed_of_discreteTopology
  have hcomp : IsCompact ((Subtype.val : (principalNormOne K).range → normOne K) ⁻¹' D) :=
    hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hD
  have hfin_range : ((Subtype.val : (principalNormOne K).range → normOne K) ⁻¹' D).Finite :=
    hcomp.finite_of_discrete
  let g : Kˣ → (principalNormOne K).range := fun α ↦ ⟨principalNormOne K α, ⟨α, rfl⟩⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦
    principalNormOne_injective (congrArg Subtype.val h)
  refine (hfin_range.preimage hg_inj.injOn).subset ?_
  rintro α ⟨z, ⟨y, hy, rfl⟩, hzC⟩
  exact ⟨(principalNormOne K α * y, y), ⟨hzC, hy⟩, by simp [g]⟩

/-- Variant of local finiteness for translates of $E_K^1$ itself. -/
theorem finite_principal_mul_globalNormOneFundamentalDomain_inter (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) {C : Set (normOne K)} (hC : IsCompact C) :
    {α : Kˣ |
      ((fun y : normOne K ↦ principalNormOne K α * y) ''
        globalNormOneFundamentalDomain v₀ reps ∩ C).Nonempty}.Finite :=
  (finite_principal_mul_closure_globalNormOneFundamentalDomain_inter v₀ reps hC).subset
    fun _ ⟨z, ⟨y, hy, hzy⟩, hzC⟩ ↦ ⟨z, ⟨y, subset_closure hy, hzy⟩, hzC⟩

/-- **Quotient bijection for $E_K^1$**: the quotient projection
$\mathrm{GL}_1(\mathbb{A}_K)^1 \to C_K^1$ restricts to a bijection
$E_K^1 \xrightarrow{\sim} C_K^1$. -/
theorem bijective_quotient_globalNormOneFundamentalDomain (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) :
    Function.Bijective (fun x : globalNormOneFundamentalDomain v₀ reps ↦
      (⟨(x.1.1 : IdeleClassGroup (𝓞 K) K),
        IdeleClassGroup.mk_mem_normOne_iff.mpr (mem_normOne_iff.mp x.1.2)⟩ :
        IdeleClassGroup.normOne K)) := by
  constructor
  · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
    have hq : (x₁.1 : IdeleClassGroup (𝓞 K) K) = (x₂.1 : IdeleClassGroup (𝓞 K) K) :=
      congrArg Subtype.val h
    obtain ⟨α, hα⟩ : x₁.1⁻¹ * x₂.1 ∈ principalSubgroup (𝓞 K) K := QuotientGroup.eq.mp hq
    have hx₂_eq : x₂ = principalNormOne K α * x₁ := by
      apply Subtype.ext
      change x₂.1 = unitEmbedding (𝓞 K) K α * x₁.1
      rw [hα, mul_comm, mul_inv_cancel_left]
    have h1 : principalNormOne K 1 * x₁ ∈ globalNormOneFundamentalDomain v₀ reps := by
      simpa using hx₁
    have h2 : principalNormOne K α * x₁ ∈ globalNormOneFundamentalDomain v₀ reps := by
      rwa [← hx₂_eq]
    have hα1 : α = 1 :=
      (existsUnique_principal_mul_mem_globalNormOneFundamentalDomain v₀ reps x₁).unique h2 h1
    apply Subtype.ext
    change x₁ = x₂
    rw [hx₂_eq, hα1, map_one, one_mul]
  · rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    let x' : normOne K := ⟨x, mem_normOne_iff.mpr (IdeleClassGroup.mk_mem_normOne_iff.mp hc)⟩
    obtain ⟨α, hα, -⟩ :=
      existsUnique_principal_mul_mem_globalNormOneFundamentalDomain v₀ reps x'
    let y : globalNormOneFundamentalDomain v₀ reps := ⟨principalNormOne K α * x', hα⟩
    refine ⟨y, Subtype.ext ?_⟩
    have hy : ((principalNormOne K α * x' : normOne K) : IdeleGroup (𝓞 K) K) =
        unitEmbedding (𝓞 K) K α * x := by
      rw [Subgroup.coe_mul, coe_principalNormOne]
    dsimp only
    rw [show y.1.1 = ((principalNormOne K α * x' : normOne K) : IdeleGroup (𝓞 K) K) from rfl,
      hy, mul_comm, QuotientGroup.mk_mul_of_mem x (MonoidHom.mem_range.mpr ⟨α, rfl⟩)]

/-! ### The global fundamental domain $E_K = T_{v_0,\infty} \cdot E_K^1$ -/

/-- **The global fundamental domain** $E_K = T_{v_0,\infty} \cdot E_K^1 \subset
\mathrm{GL}_1(\mathbb{A}_K)$ for the multiplicative action of $K^\times$ on
$\mathrm{GL}_1(\mathbb{A}_K)$. -/
def globalFundamentalDomain (v₀ : InfinitePlace K) (reps : ClassGroupReps K) :
    Set (IdeleGroup (𝓞 K) K) :=
  (normOneProdEquiv v₀).symm '' (globalNormOneFundamentalDomain v₀ reps ×ˢ Set.univ)

/-- Membership in `globalFundamentalDomain v₀ reps` via the norm splitting. -/
theorem mem_globalFundamentalDomain_iff {v₀ : InfinitePlace K} {reps : ClassGroupReps K}
    {x : IdeleGroup (𝓞 K) K} :
    x ∈ globalFundamentalDomain v₀ reps ↔
      (normOneProdEquiv v₀ x).1 ∈ globalNormOneFundamentalDomain v₀ reps := by
  rw [globalFundamentalDomain]
  constructor
  · rintro ⟨p, ⟨hp1, _⟩, rfl⟩
    rw [(normOneProdEquiv v₀).apply_symm_apply]
    exact hp1
  · intro hx
    exact ⟨normOneProdEquiv v₀ x, ⟨hx, Set.mem_univ _⟩,
      (normOneProdEquiv v₀).symm_apply_apply x⟩

/-- **Strict fundamental domain property of $E_K$ for $K^\times$ acting on
$\mathrm{GL}_1(\mathbb{A}_K)$**: every idele $x \in \mathrm{GL}_1(\mathbb{A}_K)$ admits a unique
$\alpha \in K^\times$ such that $\alpha \cdot x \in E_K$. -/
theorem existsUnique_principal_mul_mem_globalFundamentalDomain (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) (x : IdeleGroup (𝓞 K) K) :
    ∃! α : Kˣ, unitEmbedding (𝓞 K) K α * x ∈ globalFundamentalDomain v₀ reps := by
  have hfst (α : Kˣ) :
      (normOneProdEquiv v₀ (unitEmbedding (𝓞 K) K α * x)).1 =
        principalNormOne K α * (normOneProdEquiv v₀ x).1 := by
    apply Subtype.ext
    rw [coe_normOneProdEquiv_fst, Subgroup.coe_mul, coe_principalNormOne,
      coe_normOneProdEquiv_fst, map_mul, ideleNorm_unitEmbedding, one_mul, mul_assoc]
  simpa only [mem_globalFundamentalDomain_iff, hfst] using
    existsUnique_principal_mul_mem_globalNormOneFundamentalDomain v₀ reps
      (normOneProdEquiv v₀ x).1

/-- Covering form:
$\bigcup_{\alpha \in K^\times} \alpha \cdot E_K = \mathrm{GL}_1(\mathbb{A}_K)$. -/
theorem iUnion_unitEmbedding_mul_globalFundamentalDomain (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) :
    (⋃ α : Kˣ, (fun y : IdeleGroup (𝓞 K) K ↦ unitEmbedding (𝓞 K) K α * y) ''
      globalFundamentalDomain v₀ reps) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨α, hα, -⟩ := existsUnique_principal_mul_mem_globalFundamentalDomain v₀ reps x
  exact ⟨α⁻¹, unitEmbedding (𝓞 K) K α * x, hα, by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩

/-- Pairwise disjointness: distinct elements of $K^\times$ give disjoint translates of $E_K$. -/
theorem pairwise_disjoint_unitEmbedding_mul_globalFundamentalDomain (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) :
    Pairwise (Function.onFun Disjoint fun α : Kˣ ↦
      (fun y : IdeleGroup (𝓞 K) K ↦ unitEmbedding (𝓞 K) K α * y) ''
        globalFundamentalDomain v₀ reps) := by
  intro α₁ α₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
  dsimp only at hxy
  have h1 : unitEmbedding (𝓞 K) K α₁⁻¹ * (unitEmbedding (𝓞 K) K α₁ * y₁) ∈
      globalFundamentalDomain v₀ reps := by
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have h2 : unitEmbedding (𝓞 K) K α₂⁻¹ * (unitEmbedding (𝓞 K) K α₁ * y₁) ∈
      globalFundamentalDomain v₀ reps := by
    rw [← hxy, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact hy₂
  have huniq := (existsUnique_principal_mul_mem_globalFundamentalDomain v₀ reps
    (unitEmbedding (𝓞 K) K α₁ * y₁)).unique h1 h2
  exact hne (inv_injective huniq)

/-- **Nonempty interior of $E_K$ in $\mathrm{GL}_1(\mathbb{A}_K)$.** -/
theorem nonempty_interior_globalFundamentalDomain (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) :
    (interior (globalFundamentalDomain v₀ reps)).Nonempty := by
  rw [globalFundamentalDomain]
  have himg : interior ((normOneProdEquiv v₀).symm ''
      (globalNormOneFundamentalDomain v₀ reps ×ˢ Set.univ)) =
      (normOneProdEquiv v₀).symm ''
        interior (globalNormOneFundamentalDomain v₀ reps ×ˢ (Set.univ : Set ℝ≥0ˣ)) :=
    ((normOneProdEquiv v₀).symm.toHomeomorph.image_interior _).symm
  rw [himg, interior_prod_eq, interior_univ]
  exact ((nonempty_interior_globalNormOneFundamentalDomain v₀ reps).prod Set.univ_nonempty).image _

/-- **Quotient bijection for $E_K$**: the quotient projection
$\mathrm{GL}_1(\mathbb{A}_K) \to C_K$ restricts to a bijection
$E_K \xrightarrow{\sim} C_K$. -/
theorem bijective_quotient_globalFundamentalDomain (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) :
    Function.Bijective (fun x : globalFundamentalDomain v₀ reps ↦
      (x.1 : IdeleClassGroup (𝓞 K) K)) := by
  constructor
  · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
    obtain ⟨α, hα⟩ : x₁⁻¹ * x₂ ∈ principalSubgroup (𝓞 K) K := QuotientGroup.eq.mp h
    have hx₂_eq : x₂ = unitEmbedding (𝓞 K) K α * x₁ := by
      rw [hα, mul_comm, mul_inv_cancel_left]
    have h1 : unitEmbedding (𝓞 K) K 1 * x₁ ∈ globalFundamentalDomain v₀ reps := by
      simpa using hx₁
    have h2 : unitEmbedding (𝓞 K) K α * x₁ ∈ globalFundamentalDomain v₀ reps := by
      rwa [← hx₂_eq]
    have hα1 : α = 1 :=
      (existsUnique_principal_mul_mem_globalFundamentalDomain v₀ reps x₁).unique h2 h1
    apply Subtype.ext
    change x₁ = x₂
    rw [hx₂_eq, hα1, map_one, one_mul]
  · intro c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨α, hα, -⟩ := existsUnique_principal_mul_mem_globalFundamentalDomain v₀ reps x
    refine ⟨⟨unitEmbedding (𝓞 K) K α * x, hα⟩, ?_⟩
    change ((unitEmbedding (𝓞 K) K α * x : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) =
      (x : IdeleClassGroup (𝓞 K) K)
    rw [mul_comm, QuotientGroup.mk_mul_of_mem x (MonoidHom.mem_range.mpr ⟨α, rfl⟩)]

/-- **Local finiteness of $K^\times$-translates of $E_K$**: for every compact subset
$C \subset \mathrm{GL}_1(\mathbb{A}_K)$, only finitely many $\alpha \in K^\times$ satisfy
$(\alpha \cdot E_K) \cap C \neq \emptyset$. -/
theorem finite_principal_mul_globalFundamentalDomain_inter (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) {C : Set (IdeleGroup (𝓞 K) K)} (hC : IsCompact C) :
    {α : Kˣ |
      ((fun y : IdeleGroup (𝓞 K) K ↦ unitEmbedding (𝓞 K) K α * y) ''
        globalFundamentalDomain v₀ reps ∩ C).Nonempty}.Finite := by
  let C₁ : Set (normOne K) := (fun x ↦ (normOneProdEquiv v₀ x).1) '' C
  have hC₁ : IsCompact C₁ := hC.image (continuous_fst.comp (normOneProdEquiv v₀).continuous)
  refine (finite_principal_mul_globalNormOneFundamentalDomain_inter v₀ reps hC₁).subset ?_
  rintro α ⟨z, ⟨y, hy, rfl⟩, hzC⟩
  refine ⟨(normOneProdEquiv v₀ (unitEmbedding (𝓞 K) K α * y)).1,
    ⟨(normOneProdEquiv v₀ y).1, mem_globalFundamentalDomain_iff.mp hy, ?_⟩,
    ⟨_, hzC, rfl⟩⟩
  apply Subtype.ext
  rw [coe_normOneProdEquiv_fst, Subgroup.coe_mul, coe_principalNormOne,
    coe_normOneProdEquiv_fst, map_mul, ideleNorm_unitEmbedding, one_mul, mul_assoc]

/-- The compact-ray product $K_{v_0} \cdot \overline{E_K^1} \subset \mathrm{GL}_1(\mathbb{A}_K)$
associated to a subset $K_{v_0} \subset \mathbb{R}_{>0}$. -/
def rayMulClosureGlobalNormOne (v₀ : InfinitePlace K) (reps : ClassGroupReps K)
    (K₀ : Set ℝ≥0ˣ) : Set (IdeleGroup (𝓞 K) K) :=
  (normOneProdEquiv v₀).symm '' (closure (globalNormOneFundamentalDomain v₀ reps) ×ˢ K₀)

/-- If $K_{v_0} \subset \mathbb{R}_{>0}$ is compact, then $K_{v_0} \cdot \overline{E_K^1}$ is
compact in $\mathrm{GL}_1(\mathbb{A}_K)$. -/
theorem isCompact_rayMulClosureGlobalNormOne (v₀ : InfinitePlace K) (reps : ClassGroupReps K)
    {K₀ : Set ℝ≥0ˣ} (hK₀ : IsCompact K₀) :
    IsCompact (rayMulClosureGlobalNormOne v₀ reps K₀) :=
  ((isCompact_closure_globalNormOneFundamentalDomain v₀ reps).prod hK₀).image
    (normOneProdEquiv v₀).symm.continuous

/-- If $K_{v_0} \subset \mathbb{R}_{>0}$ has nonempty interior, then
$K_{v_0} \cdot \overline{E_K^1}$ has nonempty interior in $\mathrm{GL}_1(\mathbb{A}_K)$. -/
theorem nonempty_interior_rayMulClosureGlobalNormOne (v₀ : InfinitePlace K)
    (reps : ClassGroupReps K) {K₀ : Set ℝ≥0ˣ} (hK₀ : (interior K₀).Nonempty) :
    (interior (rayMulClosureGlobalNormOne v₀ reps K₀)).Nonempty := by
  rw [rayMulClosureGlobalNormOne]
  have himg : interior ((normOneProdEquiv v₀).symm ''
      (closure (globalNormOneFundamentalDomain v₀ reps) ×ˢ K₀)) =
      (normOneProdEquiv v₀).symm ''
        interior (closure (globalNormOneFundamentalDomain v₀ reps) ×ˢ K₀) :=
    ((normOneProdEquiv v₀).symm.toHomeomorph.image_interior _).symm
  rw [himg, interior_prod_eq]
  have hE : (interior (closure (globalNormOneFundamentalDomain v₀ reps))).Nonempty :=
    (nonempty_interior_globalNormOneFundamentalDomain v₀ reps).mono (interior_mono subset_closure)
  exact (hE.prod hK₀).image _

end NumberField.IdeleGroup
