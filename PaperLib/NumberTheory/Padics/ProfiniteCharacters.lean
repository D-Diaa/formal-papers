module

public import PaperLib.NumberTheory.Padics.SubgroupLattice
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.GroupTheory.Transfer
public import Mathlib.Topology.Separation.Connected
public import TauCeti.CategoryTheory.Pro.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicUnits

import Mathlib.CategoryTheory.Limits.FunctorToTypes
import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# Continuous Homomorphisms, Abelian Transfer, and Pro-Abelian Colimit Separation

This module develops two complementary themes building on the closed subgroup lattice of
$\mathbb{Z}_p^\times$ (`PaperLib.NumberTheory.Padics.SubgroupLattice`):

1. **Continuous homomorphisms, restriction, and abelian transfer** (`namespace PadicInt`):
   evaluation at a topological generator injects $G \to_{t*} H$ into $H$ for Hausdorff $H$;
   continuous homomorphisms out of $\mathbb{Z}_p$ or any torsion-free procyclic pro-$p$ group
   into a commutative pro-$p$ group $H$ are canonically isomorphic to $H$, with explicit
   identifications for $U^{(k)} \to_{t*} U^{(1)} \simeq_+ \mathbb{Z}_p$ ($p \neq 2$),
   $U^{(k)} \to_{t*} \mathbb{Z}_2^\times \simeq_* \mathbb{Z}_2^\times$,
   $U^{[k]} \to_{t*} \mathbb{Z}_2^\times \simeq_* \mathbb{Z}_2^\times$, and
   $V^{(k)} \to_{t*} \mathbb{Z}_2^\times \simeq_* \mathbb{Z}_2^\times \times \{\pm 1\}$
   ($k \ge 2$), alongside the finite cyclic $\mathbb{Z}/m\mathbb{Z}$ case. For inclusions
   $H_1 \le H_2$ of commutative topological groups, continuous restriction $\mathrm{res}$ and
   abelian transfer $\mathrm{cores}$ (matching Mathlib's `MonoidHom.transfer`) satisfy
   $\mathrm{cores} \circ \mathrm{res} = (\cdot)^{[H_2 : H_1]} = \mathrm{res} \circ \mathrm{cores}$,
   with explicit formulas across all six dyadic index-$2$ lattice edges (Cases I--VI) and the
   odd-prime case (Case VII).
2. **Pro-abelian vs discrete filtered colimit separation** (`namespace TauCeti.Pro` and
   `namespace PadicInt`): every morphism `Pro.mk F ⟶ Pro.const.obj Y` factors through a finite
   stage, and equality of two stage-factored morphisms holds at a further finite stage.
   Consequently, the directed system $k \mapsto \mathrm{Pro.mk}(j \mapsto \mathbb{Z}/p^j\mathbb{Z}
   \times A)$ under multiplication by $p$ on the first factor in `TauCeti.Pro AddCommGrpCat` has
   universal colimit `Pro.const A` with respect to all finite constant targets, yet fails to be a
   colimit in full `TauCeti.Pro AddCommGrpCat` as witnessed by an explicit cocone into the
   Pr\"ufer $p$-group $\mathbb{Q}_p / \mathbb{Z}_p$. By contrast, the discrete directed system
   $k \mapsto \mathbb{Z}_p \times A$ in `AddCommGrpCat` has colimit $\mathbb{Q}_p \times A$,
   giving a strict separation witnessed on concrete nontrivial finite groups
   $\mathbb{Z}/2\mathbb{Z}$ and $\mathbb{Z}/8\mathbb{Z}$.

## Main declarations

- Section 1 (Continuous homomorphisms & procyclic/cyclic duals):
  `PadicInt.continuousMonoidHom_ext_of_topologicalClosure_zpowers_eq_top`,
  `PadicInt.eval_injective_of_topologicalClosure_zpowers_eq_top`,
  `PadicInt.continuousMonoidHomEquivOfIsProP`,
  `PadicInt.procyclicContinuousMonoidHomEquiv`,
  `PadicInt.unitsPrincipalContinuousMonoidHomEquiv`,
  `PadicInt.unitsPrincipalContinuousHomEquivPadicInt`,
  `PadicInt.unitsPrincipalTwoContinuousMonoidHomEquiv`,
  `PadicInt.dyadicTwistedSubgroupContinuousMonoidHomEquiv`,
  `PadicInt.unitsPlusMinusContinuousMonoidHomEquiv`,
  `PadicInt.zmodContinuousMonoidHomEquiv`, `PadicInt.zmodAddMonoidHomEquiv`,
  `PadicInt.zmodContinuousMonoidHomUnitsTwoEquiv`,
  `PadicInt.zmodContinuousMonoidHomUnitsOddEquiv`.
- Section 2 (Restriction and abelian transfer):
  `PadicInt.continuousHomRes`, `PadicInt.powRelIndexHom`, `PadicInt.continuousHomCores`,
  `PadicInt.continuousHomCores_eq_transfer`,
  `PadicInt.continuousHomCores_comp_res`, `PadicInt.continuousHomRes_comp_cores`,
  `PadicInt.continuousHomCores_res_unitsPrincipal_two_succ`,
  `PadicInt.continuousHomCores_res_unitsPrincipal_unitsPlusMinus`,
  `PadicInt.continuousHomCores_res_unitsPlusMinus_succ`,
  `PadicInt.continuousHomCores_res_dyadicTwistedSubgroup_unitsPlusMinus`,
  `PadicInt.continuousHomCores_res_unitsPrincipal_succ_dyadicTwistedSubgroup`,
  `PadicInt.continuousHomCores_res_bot_zpowers_neg_one`,
  `PadicInt.continuousHomCores_res_sup_unitsPrincipal`,
  `PadicInt.continuousHomCores_res_of_le_rootsOfUnity`.
- Section 3 (Pro-abelian vs discrete filtered colimit separation):
  `TauCeti.Pro.exists_eq_π_comp_const_map`,
  `TauCeti.Pro.exists_map_comp_eq_of_π_comp_const_map_eq`,
  `PadicInt.zmodPowProdDiagram`, `PadicInt.proPadicIntProd`, `PadicInt.proMulPFst`,
  `PadicInt.proSnd`, `PadicInt.proInr`, `PadicInt.proMulPFstDiagram`, `PadicInt.proSndCocone`,
  `PadicInt.existsUnique_desc_proSndCocone_of_finite`,
  `PadicInt.pruferCocone`, `PadicInt.not_nonempty_isColimit_proSndCocone`,
  `PadicInt.discreteMulPFstDiagram`, `PadicInt.discretePadicColimitCocone`,
  `PadicInt.discretePadicColimitCoconeIsColimit`,
  `PadicInt.isEmpty_iso_discreteColimit_proColimit_of_finite`,
  `PadicInt.pro_vs_discrete_colimit_separation_zmod_two`,
  `PadicInt.pro_vs_discrete_colimit_separation_zmod_eight`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace PadicInt

/-! ### 1. Evaluation at Topological Generators and Procyclic / Cyclic Continuous Homomorphisms -/

section ContinuousHomIdentifications

/-- Two continuous monoid homomorphisms from a topologically procyclic group into a Hausdorff
topological monoid agree everywhere if they agree at a topological generator. -/
theorem continuousMonoidHom_ext_of_topologicalClosure_zpowers_eq_top
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Monoid H] [TopologicalSpace H] [T2Space H]
    {α : G} (hα : (Subgroup.zpowers α).topologicalClosure = ⊤)
    {f g : G →ₜ* H} (h : f α = g α) : f = g := by
  apply ContinuousMonoidHom.toMonoidHom_injective
  rw [Subgroup.zpowers_eq_closure] at hα
  exact MonoidHom.eq_of_eqOn_of_topologicalClosure_closure_eq_top hα
    f.continuous g.continuous (Set.eqOn_singleton.mpr h)

/-- Evaluation at a topological generator injects `G →ₜ* H` into `H` whenever `H` is Hausdorff. -/
theorem eval_injective_of_topologicalClosure_zpowers_eq_top
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Monoid H] [TopologicalSpace H] [T2Space H]
    {α : G} (hα : (Subgroup.zpowers α).topologicalClosure = ⊤) :
    Function.Injective (fun f : G →ₜ* H ↦ f α) :=
  fun _ _ h ↦ continuousMonoidHom_ext_of_topologicalClosure_zpowers_eq_top hα h

variable {p : ℕ} [hp : Fact p.Prime]

/-- Evaluation at `1` identifies continuous homomorphisms from `Multiplicative ℤ_[p]` into a
commutative pro-$p$ group `H` with `H` itself; the inverse is the $p$-adic power map. -/
noncomputable def continuousMonoidHomEquivOfIsProP
    {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (hH : TauCeti.IsProP p H) :
    (Multiplicative ℤ_[p] →ₜ* H) ≃* H where
  toFun φ := φ (Multiplicative.ofAdd 1)
  invFun a := hH.padicPowHom a
  left_inv φ := (hH.eq_padicPowHom φ).symm
  right_inv a := hH.padicPowHom_ofAdd_one a
  map_mul' _ _ := rfl

@[simp]
theorem continuousMonoidHomEquivOfIsProP_apply
    {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (hH : TauCeti.IsProP p H)
    (φ : Multiplicative ℤ_[p] →ₜ* H) :
    continuousMonoidHomEquivOfIsProP hH φ = φ (Multiplicative.ofAdd 1) := by rfl

@[simp]
theorem continuousMonoidHomEquivOfIsProP_symm_apply
    {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (hH : TauCeti.IsProP p H) (a : H) :
    (continuousMonoidHomEquivOfIsProP hH).symm a = hH.padicPowHom a := by rfl

/-- Evaluation at a topological generator `α` of infinite order identifies continuous homomorphisms
from a procyclic pro-$p$ group `P` into a commutative pro-$p$ group `H` with `H`. -/
noncomputable def procyclicContinuousMonoidHomEquiv
    {P H : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H]
    (hP : TauCeti.IsProP p P) (hH : TauCeti.IsProP p H)
    {α : P} (hα : (Subgroup.closure ({α} : Set P)).topologicalClosure = ⊤)
    (hfin : ¬ IsOfFinOrder α) :
    (P →ₜ* H) ≃* H where
  toFun φ := φ α
  invFun a := (hH.padicPowHom a).comp ((hP.padicPowEquiv hα hfin).symm : P →ₜ* Multiplicative ℤ_[p])
  left_inv φ := by
    apply continuousMonoidHom_ext_of_topologicalClosure_zpowers_eq_top
      (by rwa [Subgroup.zpowers_eq_closure])
    have h1 : (hP.padicPowEquiv hα hfin).symm α = Multiplicative.ofAdd 1 := by
      apply (hP.padicPowEquiv hα hfin).injective; simp
    simp [h1]
  right_inv a := by
    have h1 : (hP.padicPowEquiv hα hfin).symm α = Multiplicative.ofAdd 1 := by
      apply (hP.padicPowEquiv hα hfin).injective; simp
    simp [h1]
  map_mul' _ _ := rfl

@[simp]
theorem procyclicContinuousMonoidHomEquiv_apply
    {P H : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H]
    (hP : TauCeti.IsProP p P) (hH : TauCeti.IsProP p H)
    {α : P} (hα : (Subgroup.closure ({α} : Set P)).topologicalClosure = ⊤)
    (hfin : ¬ IsOfFinOrder α) (φ : P →ₜ* H) :
    procyclicContinuousMonoidHomEquiv hP hH hα hfin φ = φ α := by rfl

private lemma isCompact_unitsPrincipal (k : ℕ) : CompactSpace (TauCeti.unitsPrincipal p k) :=
  isCompact_iff_compactSpace.mp (TauCeti.isClosed_unitsPrincipal p k).isCompact

/-- Evaluation at a unit `w` of exact level `k` identifies continuous homomorphisms from
`U^(k) = 1 + p^k ℤ_p` into any commutative pro-$p$ group `H` with `H`. -/
noncomputable def unitsPrincipalContinuousMonoidHomEquiv
    {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (hH : TauCeti.IsProP p H)
    {k : ℕ} (hk : 0 < k) (hk₂ : p = 2 → 2 ≤ k)
    {w : ℤ_[p]ˣ} (hw : w ∈ TauCeti.unitsPrincipal p k)
    (hw' : w ∉ TauCeti.unitsPrincipal p (k + 1)) :
    (TauCeti.unitsPrincipal p k →ₜ* H) ≃* H :=
  have := isCompact_unitsPrincipal (p := p) k
  procyclicContinuousMonoidHomEquiv (TauCeti.isProP_unitsPrincipal p hk) hH
    (TauCeti.topologicalClosure_closure_singleton_unitsPrincipal_eq_top hk hk₂ hw hw')
    (fun hfin ↦ TauCeti.not_isOfFinOrder_of_mem_unitsPrincipal hk hk₂ hw
      (fun h ↦ hw' (h ▸ one_mem _)) ((TauCeti.unitsPrincipal p k).subtype.isOfFinOrder hfin))

@[simp]
theorem unitsPrincipalContinuousMonoidHomEquiv_apply
    {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (hH : TauCeti.IsProP p H)
    {k : ℕ} (hk : 0 < k) (hk₂ : p = 2 → 2 ≤ k)
    {w : ℤ_[p]ˣ} (hw : w ∈ TauCeti.unitsPrincipal p k)
    (hw' : w ∉ TauCeti.unitsPrincipal p (k + 1)) (φ : TauCeti.unitsPrincipal p k →ₜ* H) :
    unitsPrincipalContinuousMonoidHomEquiv hH hk hk₂ hw hw' φ = φ ⟨w, hw⟩ := by rfl

/-- For an odd prime $p$ and $k \ge 1$, the group of continuous homomorphisms
$U^{(k)} \to_{t*} U^{(1)}$ is additively isomorphic to $\mathbb{Z}_p$. -/
noncomputable def unitsPrincipalContinuousHomEquivPadicInt (hp2 : p ≠ 2) {k : ℕ} (hk : 1 ≤ k)
    {w : ℤ_[p]ˣ} (hw : w ∈ TauCeti.unitsPrincipal p k)
    (hw' : w ∉ TauCeti.unitsPrincipal p (k + 1))
    {w₁ : ℤ_[p]ˣ} (hw₁ : w₁ ∈ TauCeti.unitsPrincipal p 1)
    (hw₁' : w₁ ∉ TauCeti.unitsPrincipal p 2) :
    Additive (TauCeti.unitsPrincipal p k →ₜ* TauCeti.unitsPrincipal p 1) ≃+ ℤ_[p] :=
  have := isCompact_unitsPrincipal (p := p) 1
  MulEquiv.toAdditive <|
    (unitsPrincipalContinuousMonoidHomEquiv (TauCeti.isProP_unitsPrincipal p one_pos)
      (by omega) (fun h ↦ absurd h hp2) hw hw').trans
      (TauCeti.principalUnitsEquiv one_pos (fun h ↦ absurd h hp2) hw₁ hw₁').symm.toMulEquiv

/-- For $p = 2$ and $k \ge 2$, evaluation at $1 + 2^k$ identifies continuous homomorphisms
$U^{(k)} \to_{t*} \mathbb{Z}_2^\times$ with $\mathbb{Z}_2^\times$. -/
noncomputable def unitsPrincipalTwoContinuousMonoidHomEquiv {k : ℕ} (hk : 2 ≤ k) :
    (TauCeti.unitsPrincipal 2 k →ₜ* ℤ_[2]ˣ) ≃* ℤ_[2]ˣ :=
  unitsPrincipalContinuousMonoidHomEquiv TauCeti.isProP_units_padicInt_two (by omega)
    (fun _ ↦ hk) (oneAddTwoPowUnit_mem_unitsPrincipal (by omega))
    (oneAddTwoPowUnit_notMem_unitsPrincipal_succ (by omega))

@[simp]
theorem unitsPrincipalTwoContinuousMonoidHomEquiv_apply {k : ℕ} (hk : 2 ≤ k)
    (φ : TauCeti.unitsPrincipal 2 k →ₜ* ℤ_[2]ˣ) :
    unitsPrincipalTwoContinuousMonoidHomEquiv hk φ =
      φ ⟨oneAddTwoPowUnit k, oneAddTwoPowUnit_mem_unitsPrincipal (by omega)⟩ := by rfl

/-- The dyadic twisted unit $2^k - 1$ belongs to $U^{[k]} = \overline{\langle 2^k - 1 \rangle}$. -/
theorem dyadicTwistedUnit_mem_dyadicTwistedSubgroup (k : ℕ) :
    dyadicTwistedUnit k ∈ dyadicTwistedSubgroup k := by
  rw [dyadicTwistedSubgroup_def]
  exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)

private lemma topologicalClosure_closure_singleton_dyadicTwistedSubgroup_eq_top (k : ℕ) :
    (Subgroup.closure ({⟨dyadicTwistedUnit k,
      dyadicTwistedUnit_mem_dyadicTwistedSubgroup k⟩} :
        Set (dyadicTwistedSubgroup k))).topologicalClosure = ⊤ := by
  rw [← Subgroup.zpowers_eq_closure, ← Subgroup.dense_iff_topologicalClosure_eq_top]
  have h := (Subgroup.dense_preimage_val_iff_le_topologicalClosure
    (Subgroup.zpowers_le.mpr (dyadicTwistedUnit_mem_dyadicTwistedSubgroup k))).mpr
    (dyadicTwistedSubgroup_def k).le
  convert h using 2
  ext y
  simp only [Set.mem_preimage, SetLike.mem_coe, Subgroup.mem_zpowers_iff, Subtype.ext_iff,
    Subgroup.coe_zpow]

private lemma not_isOfFinOrder_dyadicTwistedUnit {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsOfFinOrder (⟨dyadicTwistedUnit k,
      dyadicTwistedUnit_mem_dyadicTwistedSubgroup k⟩ : dyadicTwistedSubgroup k) := by
  intro hfin
  have hsq_fin : IsOfFinOrder ((dyadicTwistedUnit k) ^ 2) :=
    ((dyadicTwistedSubgroup k).subtype.isOfFinOrder hfin).pow
  have hsq_mem : (dyadicTwistedUnit k) ^ 2 ∈ TauCeti.unitsPrincipal 2 (k + 1) := by
    rw [← neg_sq]
    simpa only [pow_one] using TauCeti.pow_pow_mem_unitsPrincipal (by omega : 0 < k)
      (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega)) 1
  have hsq_not : (dyadicTwistedUnit k) ^ 2 ∉ TauCeti.unitsPrincipal 2 (k + 2) := by
    rw [← neg_sq]
    simpa only [pow_one] using TauCeti.pow_pow_notMem_unitsPrincipal (by omega : 0 < k)
      (fun _ ↦ hk) (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))
      (neg_dyadicTwistedUnit_notMem_unitsPrincipal_succ (by omega)) 1
  exact TauCeti.not_isOfFinOrder_of_mem_unitsPrincipal (by omega : 0 < k + 1)
    (fun _ ↦ by omega) hsq_mem (fun h ↦ hsq_not (h ▸ one_mem _)) hsq_fin

/-- For $p = 2$ and $k \ge 2$, evaluation at $2^k - 1$ identifies continuous homomorphisms from
the twisted subgroup $U^{[k]}$ into $\mathbb{Z}_2^\times$ with $\mathbb{Z}_2^\times$. -/
noncomputable def dyadicTwistedSubgroupContinuousMonoidHomEquiv {k : ℕ} (hk : 2 ≤ k) :
    (dyadicTwistedSubgroup k →ₜ* ℤ_[2]ˣ) ≃* ℤ_[2]ˣ :=
  have : CompactSpace (dyadicTwistedSubgroup k) :=
    isCompact_iff_compactSpace.mp (isClosed_dyadicTwistedSubgroup k).isCompact
  procyclicContinuousMonoidHomEquiv
    (TauCeti.isProP_units_padicInt_two.subgroup (dyadicTwistedSubgroup k))
    TauCeti.isProP_units_padicInt_two
    (topologicalClosure_closure_singleton_dyadicTwistedSubgroup_eq_top k)
    (not_isOfFinOrder_dyadicTwistedUnit hk)

@[simp]
theorem dyadicTwistedSubgroupContinuousMonoidHomEquiv_apply {k : ℕ} (hk : 2 ≤ k)
    (φ : dyadicTwistedSubgroup k →ₜ* ℤ_[2]ˣ) :
    dyadicTwistedSubgroupContinuousMonoidHomEquiv hk φ =
      φ ⟨dyadicTwistedUnit k, dyadicTwistedUnit_mem_dyadicTwistedSubgroup k⟩ := by rfl

private lemma mem_zpowers_neg_one_iff_sq_eq_one (u : ℤ_[2]ˣ) :
    u ∈ Subgroup.zpowers (-1 : ℤ_[2]ˣ) ↔ u ^ 2 = 1 := by
  rw [Subgroup.mem_zpowers_neg_one_iff]
  refine ⟨by rintro (rfl | rfl) <;> simp, fun h ↦ ?_⟩
  have hval : (u : ℤ_[2]) ^ 2 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
  rcases sq_eq_one_iff.mp hval with h1 | hneg
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext (by simpa using hneg))

private noncomputable def unitsPlusMinusMulEquivProd {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.unitsPlusMinus k ≃ₜ*
      TauCeti.unitsPrincipal 2 k × Subgroup.zpowers (-1 : ℤ_[2]ˣ) :=
  let hdisj := TauCeti.disjoint_unitsPrincipal_zpowers_neg_one hk
  let mulHom : TauCeti.unitsPrincipal 2 k × Subgroup.zpowers (-1 : ℤ_[2]ˣ) →*
      TauCeti.unitsPlusMinus k :=
    { toFun := fun q ↦ ⟨q.1.1 * q.2.1,
        (TauCeti.unitsPlusMinus k).mul_mem
          (TauCeti.unitsPrincipal_le_unitsPlusMinus k q.1.2)
          (Subgroup.zpowers_le.mpr (TauCeti.neg_one_mem_unitsPlusMinus k) q.2.2)⟩
      map_one' := by ext; simp
      map_mul' := fun a b ↦ Subtype.ext (by simp [mul_left_comm, mul_comm]) }
  have hcont : Continuous mulHom :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hbij : Function.Bijective mulHom := by
    refine ⟨(injective_iff_map_eq_one mulHom).mpr fun ⟨u, s⟩ h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hus : (u : ℤ_[2]ˣ) * (s : ℤ_[2]ˣ) = 1 := congrArg Subtype.val h
      have hu1 : (u : ℤ_[2]ˣ) = 1 :=
        Subgroup.disjoint_def.mp hdisj u.2
          (eq_inv_of_mul_eq_one_left hus ▸ (Subgroup.zpowers (-1)).inv_mem s.2)
      exact Prod.ext (Subtype.ext hu1) (Subtype.ext (by simpa [hu1] using hus))
    · rcases TauCeti.mem_unitsPlusMinus_iff.mp hx with hpos | hneg
      · exact ⟨(⟨x, hpos⟩, 1), Subtype.ext (mul_one x)⟩
      · exact ⟨(⟨-x, hneg⟩, ⟨-1, Subgroup.mem_zpowers (-1)⟩), Subtype.ext (by simp [mulHom])⟩
  have := isCompact_unitsPrincipal (p := 2) k
  have : CompactSpace (Subgroup.zpowers (-1 : ℤ_[2]ˣ)) := by
    have : Finite (Subgroup.zpowers (-1 : ℤ_[2]ˣ)) :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp⟩).finite_zpowers
    exact Finite.compactSpace
  ((MulEquiv.ofBijective mulHom hbij).toContinuousMulEquiv fun _ ↦
    (hcont.homeoOfEquivCompactToT2
      (f := (MulEquiv.ofBijective mulHom hbij).toEquiv)).isOpen_preimage).symm

/-- Evaluation at `1 : ZMod m` identifies continuous homomorphisms from
`Multiplicative (ZMod m)` into a commutative topological group `H` with the $m$-torsion subgroup
`ker (· ^ m)` of `H`. -/
def zmodContinuousMonoidHomEquiv (m : ℕ) [NeZero m]
    {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] :
    (Multiplicative (ZMod m) →ₜ* H) ≃* (powMonoidHom m : H →* H).ker where
  toFun φ := ⟨φ (Multiplicative.ofAdd 1), by
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, ← ofAdd_nsmul, nsmul_one,
      ZMod.natCast_self, ofAdd_zero, map_one]⟩
  invFun h :=
    { toFun := fun x ↦ h.1 ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hm : h.1 ^ m = 1 := MonoidHom.mem_ker.mp h.2
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) m
        rw [toAdd_mul, ZMod.val_add, ← pow_add]
        calc h.1 ^ (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % m)
            = (h.1 ^ m) ^ (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) / m) *
                h.1 ^ (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % m) := by
              rw [hm, one_pow, one_mul]
          _ = _ := by rw [← pow_mul, ← pow_add, hdiv]
      continuous_toFun := continuous_of_discreteTopology }
  left_inv φ := by
    ext x
    change φ (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd x).val = φ x
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  right_inv h := by
    ext
    change h.1 ^ (1 : ZMod m).val = h.1
    rcases eq_or_ne m 1 with rfl | hm1
    · have hm : h.1 ^ 1 = 1 := MonoidHom.mem_ker.mp h.2
      rw [pow_one] at hm; simp [hm]
    · have : Fact (1 < m) := ⟨by have := NeZero.pos m; omega⟩
      rw [ZMod.val_one, pow_one]
  map_mul' _ _ := rfl

@[simp]
theorem zmodContinuousMonoidHomEquiv_apply (m : ℕ) [NeZero m]
    {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : Multiplicative (ZMod m) →ₜ* H) :
    ((zmodContinuousMonoidHomEquiv m φ : (powMonoidHom m : H →* H).ker) : H) =
      φ (Multiplicative.ofAdd 1) := by rfl

@[simp]
theorem zmodContinuousMonoidHomEquiv_symm_apply (m : ℕ) [NeZero m]
    {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    (h : (powMonoidHom m : H →* H).ker) (x : Multiplicative (ZMod m)) :
    (zmodContinuousMonoidHomEquiv m).symm h x = h.1 ^ (Multiplicative.toAdd x).val := by rfl

/-- Additive evaluation at `1 : ZMod m` identifies `ZMod m →+ A` with the $m$-torsion subgroup
`ker (m • ·)` of any additive commutative group `A`. -/
def zmodAddMonoidHomEquiv (m : ℕ) [NeZero m] {A : Type*} [AddCommGroup A] :
    (ZMod m →+ A) ≃+ (nsmulAddMonoidHom m : A →+ A).ker where
  toFun φ := ⟨φ 1, by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← map_nsmul, nsmul_one,
      ZMod.natCast_self, map_zero]⟩
  invFun a :=
    { toFun := fun x ↦ x.val • a.1
      map_zero' := by simp
      map_add' := fun x y ↦ by
        have hm : m • a.1 = 0 := AddMonoidHom.mem_ker.mp a.2
        have hdiv := Nat.div_add_mod (x.val + y.val) m
        rw [ZMod.val_add, ← add_smul]
        calc ((x.val + y.val) % m) • a.1
            = ((x.val + y.val) / m) • (m • a.1) + ((x.val + y.val) % m) • a.1 := by
              rw [hm, smul_zero, zero_add]
          _ = _ := by rw [smul_smul, mul_comm, ← add_smul, hdiv] }
  left_inv φ := by
    ext x; change x.val • φ 1 = φ x; rw [← map_nsmul, nsmul_one, ZMod.natCast_zmod_val]
  right_inv a := by
    ext; change (1 : ZMod m).val • a.1 = a.1
    rcases eq_or_ne m 1 with rfl | hm1
    · have hm : 1 • a.1 = 0 := AddMonoidHom.mem_ker.mp a.2
      rw [one_smul] at hm; simp [hm]
    · have : Fact (1 < m) := ⟨by have := NeZero.pos m; omega⟩
      rw [ZMod.val_one, one_smul]
  map_add' _ _ := rfl

@[simp]
theorem zmodAddMonoidHomEquiv_apply (m : ℕ) [NeZero m] {A : Type*} [AddCommGroup A]
    (φ : ZMod m →+ A) :
    ((zmodAddMonoidHomEquiv m φ : (nsmulAddMonoidHom m : A →+ A).ker) : A) = φ 1 := by rfl

/-- Evaluation at `1` identifies `Multiplicative (ZMod 2) →ₜ* ℤ_[2]ˣ` with `⟨-1⟩ ≤ ℤ_[2]ˣ`. -/
noncomputable def zmodContinuousMonoidHomUnitsTwoEquiv :
    (Multiplicative (ZMod 2) →ₜ* ℤ_[2]ˣ) ≃* Subgroup.zpowers (-1 : ℤ_[2]ˣ) :=
  (zmodContinuousMonoidHomEquiv 2).trans <| MulEquiv.subgroupCongr <| by
    ext u; rw [MonoidHom.mem_ker, powMonoidHom_apply, mem_zpowers_neg_one_iff_sq_eq_one]

/-- For a prime $p$ and $m \ge 1$, evaluation at `1` identifies
`Multiplicative (ZMod m) →ₜ* ℤ_[p]ˣ` with `rootsOfUnity m ℤ_[p]`. -/
noncomputable def zmodContinuousMonoidHomUnitsOddEquiv (m : ℕ) [NeZero m] :
    (Multiplicative (ZMod m) →ₜ* ℤ_[p]ˣ) ≃* rootsOfUnity m ℤ_[p] :=
  (zmodContinuousMonoidHomEquiv m).trans <| MulEquiv.subgroupCongr <| by
    ext u; rw [MonoidHom.mem_ker, powMonoidHom_apply, mem_rootsOfUnity]

private noncomputable def zpowersNegOneEquivZModTwo :
    Subgroup.zpowers (-1 : ℤ_[2]ˣ) ≃ₜ* Multiplicative (ZMod 2) :=
  let f : Multiplicative (ZMod 2) →* Subgroup.zpowers (-1 : ℤ_[2]ˣ) :=
    { toFun := fun x ↦ ⟨(-1 : ℤ_[2]ˣ) ^ (Multiplicative.toAdd x).val,
        Subgroup.pow_mem _ (Subgroup.mem_zpowers (-1)) _⟩
      map_one' := by ext; simp
      map_mul' := fun x y ↦ Subtype.ext <| by
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 2
        rw [toAdd_mul, ZMod.val_add, Subgroup.coe_mul, ← pow_add]
        conv_rhs => rw [← hdiv, pow_add, pow_mul, neg_one_sq, one_pow, one_mul] }
  have hbij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_one f).mpr fun x hx ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · have hval : (-1 : ℤ_[2]ˣ) ^ (Multiplicative.toAdd x).val = 1 := congrArg Subtype.val hx
      have hlt : (Multiplicative.toAdd x).val < 2 := ZMod.val_lt _
      interval_cases hv : (Multiplicative.toAdd x).val
      · exact Multiplicative.toAdd.injective
          (by rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), hv]; rfl)
      · rw [pow_one] at hval; have h1 := congrArg Units.val hval; norm_num at h1
    · rcases Subgroup.mem_zpowers_neg_one_iff.mp hu with rfl | rfl
      · exact ⟨1, by ext; simp [f]⟩
      · exact ⟨Multiplicative.ofAdd 1, Subtype.ext (by
          change (-1 : ℤ_[2]ˣ) ^ (1 : ZMod 2).val = -1; rw [ZMod.val_one, pow_one])⟩
  have : Finite (Subgroup.zpowers (-1 : ℤ_[2]ˣ)) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp⟩).finite_zpowers
  have : DiscreteTopology (Subgroup.zpowers (-1 : ℤ_[2]ˣ)) := Finite.instDiscreteTopology
  ((MulEquiv.ofBijective f hbij).toContinuousMulEquiv fun _ ↦
    ⟨fun _ ↦ isOpen_discrete _, fun _ ↦ isOpen_discrete _⟩).symm

private def prodContinuousMonoidHomEquiv
    {A B H : Type*} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] :
    (A × B →ₜ* H) ≃* (A →ₜ* H) × (B →ₜ* H) where
  toFun φ :=
    (φ.comp ⟨MonoidHom.inl A B, continuous_id.prodMk continuous_const⟩,
     φ.comp ⟨MonoidHom.inr A B, continuous_const.prodMk continuous_id⟩)
  invFun p :=
    { toFun := fun x ↦ p.1 x.1 * p.2 x.2
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [mul_assoc, mul_left_comm, mul_comm]
      continuous_toFun :=
        (p.1.continuous.comp continuous_fst).mul (p.2.continuous.comp continuous_snd) }
  left_inv φ := by
    ext ⟨a, b⟩
    change φ (a, 1) * φ (1, b) = φ (a, b)
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  right_inv p := Prod.ext (by ext a; change p.1 a * p.2 1 = p.1 a; simp)
    (by ext b; change p.1 1 * p.2 b = p.2 b; simp)
  map_mul' _ _ := rfl

private def continuousMonoidHomCongrLeft
    {A B H : Type*} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] (e : A ≃ₜ* B) :
    (A →ₜ* H) ≃* (B →ₜ* H) where
  toFun φ := φ.comp (e.symm : B →ₜ* A)
  invFun ψ := ψ.comp (e : A →ₜ* B)
  left_inv φ := by ext x; simp
  right_inv ψ := by ext y; simp
  map_mul' _ _ := rfl

/-- For $p = 2$ and $k \ge 2$, evaluation at $(1 + 2^k, -1)$ identifies continuous homomorphisms
$V^{(k)} \to_{t*} \mathbb{Z}_2^\times$ with $\mathbb{Z}_2^\times \times \{\pm 1\}$. -/
noncomputable def unitsPlusMinusContinuousMonoidHomEquiv {k : ℕ} (hk : 2 ≤ k) :
    (TauCeti.unitsPlusMinus k →ₜ* ℤ_[2]ˣ) ≃*
      ℤ_[2]ˣ × Subgroup.zpowers (-1 : ℤ_[2]ˣ) :=
  (continuousMonoidHomCongrLeft (unitsPlusMinusMulEquivProd hk)).trans <|
    prodContinuousMonoidHomEquiv.trans <|
      MulEquiv.prodCongr (unitsPrincipalTwoContinuousMonoidHomEquiv hk) <|
        (continuousMonoidHomCongrLeft zpowersNegOneEquivZModTwo).trans
          zmodContinuousMonoidHomUnitsTwoEquiv

@[simp]
theorem unitsPlusMinusContinuousMonoidHomEquiv_apply_fst {k : ℕ} (hk : 2 ≤ k)
    (φ : TauCeti.unitsPlusMinus k →ₜ* ℤ_[2]ˣ) :
    (unitsPlusMinusContinuousMonoidHomEquiv hk φ).1 =
      φ ⟨oneAddTwoPowUnit k, TauCeti.unitsPrincipal_le_unitsPlusMinus k
        (oneAddTwoPowUnit_mem_unitsPrincipal (by omega))⟩ := by
  change φ ((unitsPlusMinusMulEquivProd hk).symm
    (⟨oneAddTwoPowUnit k, oneAddTwoPowUnit_mem_unitsPrincipal (by omega)⟩, 1)) = _
  congr 1; apply Subtype.ext; exact mul_one _

@[simp]
theorem unitsPlusMinusContinuousMonoidHomEquiv_apply_snd {k : ℕ} (hk : 2 ≤ k)
    (φ : TauCeti.unitsPlusMinus k →ₜ* ℤ_[2]ˣ) :
    ((unitsPlusMinusContinuousMonoidHomEquiv hk φ).2 : ℤ_[2]ˣ) =
      φ ⟨-1, TauCeti.neg_one_mem_unitsPlusMinus k⟩ := by
  change φ ((unitsPlusMinusMulEquivProd hk).symm
    (1, zpowersNegOneEquivZModTwo.symm (Multiplicative.ofAdd 1))) = _
  congr 1; apply Subtype.ext
  change (1 : ℤ_[2]ˣ) * (-1 : ℤ_[2]ˣ) ^ (1 : ZMod 2).val = -1
  rw [ZMod.val_one, pow_one, one_mul]

end ContinuousHomIdentifications

/-! ### 2. Continuous Restriction and Abelian Transfer (`res` and `cores`) -/

section RestrictionAndTransfer

variable {G A : Type*} [CommGroup G] [TopologicalSpace G]
  [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- Continuous restriction homomorphism `(H₂ →ₜ* A) →* (H₁ →ₜ* A)` induced by an inclusion
$H_1 \le H_2$ of subgroups of a commutative topological group `G`. -/
def continuousHomRes {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂) :
    (H₂ →ₜ* A) →* (H₁ →ₜ* A) where
  toFun ψ := ψ.comp ⟨Subgroup.inclusion hle, continuous_induced_rng.mpr continuous_subtype_val⟩
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp]
theorem continuousHomRes_apply {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂)
    (ψ : H₂ →ₜ* A) (x : H₁) : continuousHomRes hle ψ x = ψ ⟨x.1, hle x.2⟩ := by rfl

@[simp]
theorem continuousHomRes_refl (H : Subgroup G) :
    continuousHomRes (A := A) (le_refl H) = MonoidHom.id (H →ₜ* A) := by ext; rfl

theorem continuousHomRes_comp {H₁ H₂ H₃ : Subgroup G} (h₁₂ : H₁ ≤ H₂) (h₂₃ : H₂ ≤ H₃) :
    (continuousHomRes (A := A) h₁₂).comp (continuousHomRes h₂₃) =
      continuousHomRes (h₁₂.trans h₂₃) := by ext; rfl

section Transfer

variable [IsTopologicalGroup G]

/-- The continuous abelian transfer power map $H_2 \to_{t*} H_1$, sending
$x \mapsto x^{[H_2 : H_1]}$. -/
noncomputable def powRelIndexHom (H₁ H₂ : Subgroup G) : H₂ →ₜ* H₁ where
  toFun x := ⟨x.1 ^ H₁.relIndex H₂, H₁.pow_relIndex_mem x.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_pow]
  continuous_toFun :=
    ((continuous_pow (H₁.relIndex H₂)).comp continuous_subtype_val).subtype_mk _

@[simp]
theorem coe_powRelIndexHom_apply (H₁ H₂ : Subgroup G) (x : H₂) :
    ((powRelIndexHom H₁ H₂ x : H₁) : G) = x.1 ^ H₁.relIndex H₂ := by rfl

/-- Continuous abelian transfer (corestriction) homomorphism `(H₁ →ₜ* A) →* (H₂ →ₜ* A)` for
subgroups $H_1, H_2$ of a commutative topological group `G`:
`cores φ x = φ (x ^ [H₂ : H₁])`. -/
noncomputable def continuousHomCores (H₁ H₂ : Subgroup G) :
    (H₁ →ₜ* A) →* (H₂ →ₜ* A) where
  toFun φ := φ.comp (powRelIndexHom H₁ H₂)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp]
theorem continuousHomCores_apply (H₁ H₂ : Subgroup G) (φ : H₁ →ₜ* A) (x : H₂) :
    continuousHomCores H₁ H₂ φ x = φ ⟨x.1 ^ H₁.relIndex H₂, H₁.pow_relIndex_mem x.2⟩ := by rfl

/-- For finite-index $H_1 \le H_2$ in a commutative topological group, the underlying homomorphism
of `continuousHomCores H₁ H₂ φ` agrees with Mathlib's group-theoretic `MonoidHom.transfer`. -/
theorem continuousHomCores_eq_transfer {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂)
    [(H₁.subgroupOf H₂).FiniteIndex] (φ : H₁ →ₜ* A) :
    (continuousHomCores H₁ H₂ φ : H₂ →* A) =
      MonoidHom.transfer (φ.toMonoidHom.comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom) := by
  ext x
  rw [MonoidHom.transfer_eq_pow _ x (fun k g₀ _ ↦ by rw [mul_comm, mul_inv_cancel_left])]
  rfl

/-- Fundamental transfer--restriction identity: $\mathrm{cores} \circ \mathrm{res} =
(\cdot)^{[H_2 : H_1]}$. -/
theorem continuousHomCores_comp_res {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂) (ψ : H₂ →ₜ* A) :
    continuousHomCores H₁ H₂ (continuousHomRes hle ψ) = ψ ^ H₁.relIndex H₂ := by
  ext x
  rw [continuousHomCores_apply, continuousHomRes_apply, ContinuousMonoidHom.pow_apply]
  have hx : (⟨x.1 ^ H₁.relIndex H₂, hle (H₁.pow_relIndex_mem x.2)⟩ : H₂) = x ^ H₁.relIndex H₂ :=
    Subtype.ext rfl
  rw [hx, map_pow]

/-- Dual restriction--transfer identity: $\mathrm{res} \circ \mathrm{cores} =
(\cdot)^{[H_2 : H_1]}$. -/
theorem continuousHomRes_comp_cores {H₁ H₂ : Subgroup G} (hle : H₁ ≤ H₂) (φ : H₁ →ₜ* A) :
    continuousHomRes hle (continuousHomCores H₁ H₂ φ) = φ ^ H₁.relIndex H₂ := by
  ext x
  rw [continuousHomRes_apply, continuousHomCores_apply, ContinuousMonoidHom.pow_apply]
  have hx : (⟨x.1 ^ H₁.relIndex H₂, H₁.pow_relIndex_mem (hle x.2)⟩ : H₁) = x ^ H₁.relIndex H₂ :=
    Subtype.ext rfl
  rw [hx, map_pow]

/-- Covariant functoriality of abelian transfer along a tower $H_1 \le H_2 \le H_3$. -/
theorem continuousHomCores_comp {H₁ H₂ H₃ : Subgroup G} (h₁₂ : H₁ ≤ H₂) (h₂₃ : H₂ ≤ H₃) :
    (continuousHomCores (A := A) H₂ H₃).comp (continuousHomCores H₁ H₂) =
      continuousHomCores H₁ H₃ := by
  ext φ x
  simp only [MonoidHom.comp_apply, continuousHomCores_apply]
  congr 1; apply Subtype.ext
  change (x.1 ^ H₂.relIndex H₃) ^ H₁.relIndex H₂ = x.1 ^ H₁.relIndex H₃
  rw [← pow_mul, mul_comm, Subgroup.relIndex_mul_relIndex _ _ _ h₁₂ h₂₃]

end Transfer

/-! #### Explicit Restriction & Transfer Formulas for Dyadic Cases I--VI and Odd-Prime Case VII -/

/-- Case I ($U^{(k+1)} \le U^{(k)}$, $k \ge 2$): $\mathrm{cores} \circ \mathrm{res} = (\cdot)^2$,
with explicit evaluation on $1 + 2^k$ and $(1 + 2^k)^2$. -/
theorem continuousHomCores_res_unitsPrincipal_two_succ {k : ℕ} (hk : 2 ≤ k)
    (ψ : TauCeti.unitsPrincipal 2 k →ₜ* A) (φ : TauCeti.unitsPrincipal 2 (k + 1) →ₜ* A) :
    let hle := TauCeti.unitsPrincipal_antitone 2 (Nat.le_succ k)
    let u : TauCeti.unitsPrincipal 2 k :=
      ⟨oneAddTwoPowUnit k, oneAddTwoPowUnit_mem_unitsPrincipal (by omega)⟩
    let u2 : TauCeti.unitsPrincipal 2 (k + 1) :=
      ⟨(oneAddTwoPowUnit k) ^ 2, by
        simpa only [pow_one] using TauCeti.pow_pow_mem_unitsPrincipal (by omega : 0 < k)
          (oneAddTwoPowUnit_mem_unitsPrincipal (by omega)) 1⟩
    continuousHomCores _ _ (continuousHomRes hle ψ) = ψ ^ 2 ∧
      continuousHomRes hle ψ u2 = (ψ u) ^ 2 ∧ continuousHomCores _ _ φ u = φ u2 := by
  have hidx : (TauCeti.unitsPrincipal 2 (k + 1)).relIndex (TauCeti.unitsPrincipal 2 k) = 2 := by
    simpa only [pow_one] using TauCeti.relIndex_unitsPrincipal 2 (by omega : 0 < k) 1
  refine ⟨by rw [continuousHomCores_comp_res, hidx],
    by rw [continuousHomRes_apply, ← map_pow]; rfl, by simp only [continuousHomCores_apply, hidx]⟩

/-- Case II ($U^{(k)} \le V^{(k)}$, $k \ge 2$): $\mathrm{cores} \circ \mathrm{res} = (\cdot)^2$,
$\mathrm{res}$ forgets the sign, and $\mathrm{cores}$ squares on $1 + 2^k$ and kills $-1$. -/
theorem continuousHomCores_res_unitsPrincipal_unitsPlusMinus {k : ℕ} (hk : 2 ≤ k)
    (ψ : TauCeti.unitsPlusMinus k →ₜ* A) (φ : TauCeti.unitsPrincipal 2 k →ₜ* A) :
    let hle := TauCeti.unitsPrincipal_le_unitsPlusMinus k
    let u : TauCeti.unitsPrincipal 2 k :=
      ⟨oneAddTwoPowUnit k, oneAddTwoPowUnit_mem_unitsPrincipal (by omega)⟩
    let uV : TauCeti.unitsPlusMinus k := ⟨oneAddTwoPowUnit k, hle u.2⟩
    let negV : TauCeti.unitsPlusMinus k := ⟨-1, TauCeti.neg_one_mem_unitsPlusMinus k⟩
    continuousHomCores _ _ (continuousHomRes hle ψ) = ψ ^ 2 ∧
      continuousHomRes hle ψ u = ψ uV ∧
      continuousHomCores _ _ φ uV = (φ u) ^ 2 ∧ continuousHomCores _ _ φ negV = 1 := by
  have hidx := relIndex_unitsPrincipal_two_unitsPlusMinus hk
  refine ⟨by rw [continuousHomCores_comp_res, hidx], rfl,
    by simp only [continuousHomCores_apply, hidx]; rw [← map_pow]; rfl,
    by simp only [continuousHomCores_apply, hidx]; convert map_one φ using 2; ext; simp⟩

/-- Case III ($V^{(k+1)} \le V^{(k)}$, $k \ge 2$): $\mathrm{cores} \circ \mathrm{res} = (\cdot)^2$,
with explicit evaluation on $1 + 2^k$, $(1 + 2^k)^2$, and $-1$. -/
theorem continuousHomCores_res_unitsPlusMinus_succ {k : ℕ} (hk : 2 ≤ k)
    (ψ : TauCeti.unitsPlusMinus k →ₜ* A) (φ : TauCeti.unitsPlusMinus (k + 1) →ₜ* A) :
    let hle := TauCeti.unitsPlusMinus_antitone (Nat.le_succ k)
    let u : TauCeti.unitsPlusMinus k :=
      ⟨oneAddTwoPowUnit k, TauCeti.unitsPrincipal_le_unitsPlusMinus k
        (oneAddTwoPowUnit_mem_unitsPrincipal (by omega))⟩
    let u2 : TauCeti.unitsPlusMinus (k + 1) :=
      ⟨(oneAddTwoPowUnit k) ^ 2, TauCeti.unitsPrincipal_le_unitsPlusMinus (k + 1) (by
        simpa only [pow_one] using TauCeti.pow_pow_mem_unitsPrincipal (by omega : 0 < k)
          (oneAddTwoPowUnit_mem_unitsPrincipal (by omega)) 1)⟩
    let neg₁ : TauCeti.unitsPlusMinus (k + 1) := ⟨-1, TauCeti.neg_one_mem_unitsPlusMinus (k + 1)⟩
    let neg₂ : TauCeti.unitsPlusMinus k := ⟨-1, TauCeti.neg_one_mem_unitsPlusMinus k⟩
    continuousHomCores _ _ (continuousHomRes hle ψ) = ψ ^ 2 ∧
      continuousHomRes hle ψ u2 = (ψ u) ^ 2 ∧ continuousHomRes hle ψ neg₁ = ψ neg₂ ∧
      continuousHomCores _ _ φ u = φ u2 ∧ continuousHomCores _ _ φ neg₂ = 1 := by
  have hidx := relIndex_unitsPlusMinus_succ hk
  refine ⟨by rw [continuousHomCores_comp_res, hidx],
    by rw [continuousHomRes_apply, ← map_pow]; rfl, rfl,
    by simp only [continuousHomCores_apply, hidx],
    by simp only [continuousHomCores_apply, hidx]; convert map_one φ using 2; ext; simp⟩

/-- Case IV ($U^{[k]} \le V^{(k)}$, $k \ge 2$): $\mathrm{cores} \circ \mathrm{res} = (\cdot)^2$,
with $\mathrm{res}(\psi)(2^k - 1) = \psi(-1)\,\psi(1 - 2^k)$, $\mathrm{cores}(\varphi)(1 - 2^k) =
\varphi(2^k - 1)^2$, and $\mathrm{cores}(\varphi)(-1) = 1$. -/
theorem continuousHomCores_res_dyadicTwistedSubgroup_unitsPlusMinus {k : ℕ} (hk : 2 ≤ k)
    (ψ : TauCeti.unitsPlusMinus k →ₜ* A) (φ : dyadicTwistedSubgroup k →ₜ* A) :
    let hle := dyadicTwistedSubgroup_le_unitsPlusMinus hk
    let t : dyadicTwistedSubgroup k :=
      ⟨dyadicTwistedUnit k, dyadicTwistedUnit_mem_dyadicTwistedSubgroup k⟩
    let negt : TauCeti.unitsPlusMinus k :=
      ⟨-dyadicTwistedUnit k, TauCeti.unitsPrincipal_le_unitsPlusMinus k
        (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega))⟩
    let negV : TauCeti.unitsPlusMinus k := ⟨-1, TauCeti.neg_one_mem_unitsPlusMinus k⟩
    continuousHomCores _ _ (continuousHomRes hle ψ) = ψ ^ 2 ∧
      continuousHomRes hle ψ t = ψ negV * ψ negt ∧
      continuousHomCores _ _ φ negt = (φ t) ^ 2 ∧ continuousHomCores _ _ φ negV = 1 := by
  have hidx := relIndex_dyadicTwistedSubgroup_unitsPlusMinus hk
  refine ⟨by rw [continuousHomCores_comp_res, hidx],
    by rw [continuousHomRes_apply, ← map_mul]; congr 1; ext; simp,
    by simp only [continuousHomCores_apply, hidx]; rw [← map_pow]; congr 1; ext; simp,
    by simp only [continuousHomCores_apply, hidx]; convert map_one φ using 2; ext; simp⟩

/-- Case V ($U^{(k+1)} \le U^{[k]}$, $k \ge 2$): $\mathrm{cores} \circ \mathrm{res} = (\cdot)^2$,
with $\mathrm{res}(\psi)((2^k - 1)^2) = \psi(2^k - 1)^2$ and
$\mathrm{cores}(\varphi)(2^k - 1) = \varphi((2^k - 1)^2)$. -/
theorem continuousHomCores_res_unitsPrincipal_succ_dyadicTwistedSubgroup {k : ℕ} (hk : 2 ≤ k)
    (ψ : dyadicTwistedSubgroup k →ₜ* A) (φ : TauCeti.unitsPrincipal 2 (k + 1) →ₜ* A) :
    let hle := unitsPrincipal_succ_le_dyadicTwistedSubgroup hk
    let t : dyadicTwistedSubgroup k :=
      ⟨dyadicTwistedUnit k, dyadicTwistedUnit_mem_dyadicTwistedSubgroup k⟩
    let t2 : TauCeti.unitsPrincipal 2 (k + 1) :=
      ⟨(dyadicTwistedUnit k) ^ 2, by
        rw [← neg_sq]
        simpa only [pow_one] using TauCeti.pow_pow_mem_unitsPrincipal (by omega : 0 < k)
          (neg_dyadicTwistedUnit_mem_unitsPrincipal (by omega)) 1⟩
    continuousHomCores _ _ (continuousHomRes hle ψ) = ψ ^ 2 ∧
      continuousHomRes hle ψ t2 = (ψ t) ^ 2 ∧ continuousHomCores _ _ φ t = φ t2 := by
  have hidx := relIndex_unitsPrincipal_succ_dyadicTwistedSubgroup hk
  refine ⟨by rw [continuousHomCores_comp_res, hidx],
    by rw [continuousHomRes_apply, ← map_pow]; rfl, by simp only [continuousHomCores_apply, hidx]⟩

/-- Case VI ($\{1\} \le \{\pm 1\}$): $\mathrm{cores} \circ \mathrm{res} = (\cdot)^2 = 1$ and
$\mathrm{cores}(\varphi)(-1) = 1$. -/
theorem continuousHomCores_res_bot_zpowers_neg_one
    (ψ : Subgroup.zpowers (-1 : ℤ_[2]ˣ) →ₜ* A) (φ : (⊥ : Subgroup ℤ_[2]ˣ) →ₜ* A) :
    let hle : (⊥ : Subgroup ℤ_[2]ˣ) ≤ Subgroup.zpowers (-1 : ℤ_[2]ˣ) := bot_le
    continuousHomCores (⊥ : Subgroup ℤ_[2]ˣ) (Subgroup.zpowers (-1 : ℤ_[2]ˣ))
        (continuousHomRes hle ψ) = ψ ^ 2 ∧
      continuousHomCores (⊥ : Subgroup ℤ_[2]ˣ) (Subgroup.zpowers (-1 : ℤ_[2]ˣ))
        (continuousHomRes hle ψ) = 1 ∧
      continuousHomCores (⊥ : Subgroup ℤ_[2]ˣ) (Subgroup.zpowers (-1 : ℤ_[2]ˣ))
        φ ⟨-1, Subgroup.mem_zpowers (-1)⟩ = 1 := by
  have hidx := relIndex_bot_zpowers_neg_one_two
  refine ⟨by rw [continuousHomCores_comp_res, hidx], ?_, ?_⟩
  · ext ⟨x, hx⟩
    simp only [continuousHomCores_apply, continuousHomRes_apply, hidx,
      ContinuousMonoidHom.coe_one, Pi.one_apply]
    rcases Subgroup.mem_zpowers_neg_one_iff.mp hx with rfl | rfl <;>
      · convert map_one ψ using 2; ext; simp
  · simp only [continuousHomCores_apply, hidx]
    convert map_one φ using 2; ext; simp

/-- Case VII (open subgroups at any prime $p$): for $F_1 \le F_2 \le \mu_{p-1}(\mathbb{Z}_p)$ and
$1 \le k_2 \le k_1$, $\mathrm{cores} \circ \mathrm{res}$ raises continuous homomorphisms to the
power $(|F_2| / |F_1|) \cdot p^{k_1 - k_2}$. -/
theorem continuousHomCores_res_sup_unitsPrincipal {p : ℕ} [Fact p.Prime]
    {F₁ F₂ : Subgroup ℤ_[p]ˣ} (hF₁₂ : F₁ ≤ F₂) (hF₂ : F₂ ≤ rootsOfUnity (p - 1) ℤ_[p])
    {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (hk : k₂ ≤ k₁)
    (ψ : (F₂ ⊔ TauCeti.unitsPrincipal p k₂ : Subgroup ℤ_[p]ˣ) →ₜ* A) :
    continuousHomCores (F₁ ⊔ TauCeti.unitsPrincipal p k₁) (F₂ ⊔ TauCeti.unitsPrincipal p k₂)
      (continuousHomRes (sup_le_sup hF₁₂ (TauCeti.unitsPrincipal_antitone p hk)) ψ) =
      ψ ^ ((Nat.card F₂ / Nat.card F₁) * p ^ (k₁ - k₂)) := by
  rw [continuousHomCores_comp_res, relIndex_sup_unitsPrincipal hF₁₂ hF₂ hk₂ hk]

/-- Case VII (finite subgroups inside $\mu_{p-1}(\mathbb{Z}_p)$): for $G_1 \le G_2 \le
\mu_{p-1}(\mathbb{Z}_p)$, $\mathrm{cores} \circ \mathrm{res} = (\cdot)^{|G_2| / |G_1|}$. -/
theorem continuousHomCores_res_of_le_rootsOfUnity {p : ℕ} [Fact p.Prime]
    {G₁ G₂ : Subgroup ℤ_[p]ˣ} (h₁₂ : G₁ ≤ G₂) (h₂ : G₂ ≤ rootsOfUnity (p - 1) ℤ_[p])
    (ψ : G₂ →ₜ* A) :
    continuousHomCores G₁ G₂ (continuousHomRes h₁₂ ψ) = ψ ^ (Nat.card G₂ / Nat.card G₁) := by
  rw [continuousHomCores_comp_res, relIndex_of_le_rootsOfUnity h₁₂ h₂]

end RestrictionAndTransfer

end PadicInt

/-! ### 3. Pro-Abelian vs Discrete Filtered Colimit Separation -/

namespace TauCeti.Pro

universe v u

private noncomputable def indLimInclusionIso {C : Type u} [Category.{v} C]
    {I : Type v} [SmallCategory I] [IsCofiltered I] (F : I ⥤ C) :
    (Ind.inclusion Cᵒᵖ).obj (colimit (F.op ⋙ Ind.yoneda)) ≅ colimit (F.op ⋙ yoneda) :=
  preservesColimitIso (Ind.inclusion Cᵒᵖ) (F.op ⋙ Ind.yoneda) ≪≫
    HasColimit.isoOfNatIso (Functor.isoWhiskerLeft F.op Ind.yonedaCompInclusion)

private lemma map_ι_comp_indLimInclusionIso_hom {C : Type u} [Category.{v} C]
    {I : Type v} [SmallCategory I] [IsCofiltered I] (F : I ⥤ C) (i : Iᵒᵖ) :
    (Ind.inclusion Cᵒᵖ).map (colimit.ι (F.op ⋙ Ind.yoneda) i) ≫
        (indLimInclusionIso F).hom =
      (Ind.yonedaCompInclusion (C := Cᵒᵖ)).hom.app (F.op.obj i) ≫
        colimit.ι (F.op ⋙ yoneda) i := by
  rw [indLimInclusionIso, Iso.trans_hom, ← Category.assoc, ι_preservesColimitIso_hom]
  simp

private lemma unop_π_comp_const_map {C : Type u} [Category.{v} C]
    {I : Type v} [SmallCategory I] [IsCofiltered I]
    (F : I ⥤ C) {Y : C} (i : I) (g : F.obj i ⟶ Y) :
    (π F i ≫ const.map g).unop = Ind.yoneda.map g.op ≫ colimit.ι (F.op ⋙ Ind.yoneda) (op i) := by
  rw [π_def, const_map]
  rfl

/-- Every morphism from a presented pro-object `Pro.mk F` to a constant pro-object `Pro.const Y`
factors through some stage projection `Pro.π F i`. -/
theorem exists_eq_π_comp_const_map {C : Type u} [Category.{v} C]
    {I : Type v} [SmallCategory I] [IsCofiltered I]
    (F : I ⥤ C) (Y : C) (f : mk F ⟶ const.obj Y) :
    ∃ (i : I) (g : F.obj i ⟶ Y), f = π F i ≫ const.map g := by
  have : IsFiltered Iᵒᵖ := inferInstance
  let f' : Ind.yoneda.obj (op Y) ⟶ colimit (F.op ⋙ Ind.yoneda) := f.unop
  let η : yoneda.obj (op Y) ⟶ colimit (F.op ⋙ yoneda) :=
    Ind.yonedaCompInclusion.inv.app (op Y) ≫
      (Ind.inclusion Cᵒᵖ).map f' ≫ (indLimInclusionIso F).hom
  obtain ⟨i, y, hy⟩ :=
    FunctorToTypes.jointly_surjective'.{v, v} (F.op ⋙ yoneda) (op (op Y)) (yonedaEquiv η)
  refine ⟨i.unop, y.unop, ?_⟩
  apply Quiver.Hom.unop_inj
  rw [unop_π_comp_const_map]
  change f' = Ind.yoneda.map y ≫ colimit.ι (F.op ⋙ Ind.yoneda) i
  apply (Ind.inclusion Cᵒᵖ).map_injective
  have hη : yoneda.map y ≫ colimit.ι (F.op ⋙ yoneda) i = η := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    exact hy.symm
  have hnat : (Ind.yonedaCompInclusion (C := Cᵒᵖ)).hom.app (op Y) ≫ yoneda.map y =
      (Ind.inclusion Cᵒᵖ).map (Ind.yoneda.map y) ≫
        (Ind.yonedaCompInclusion (C := Cᵒᵖ)).hom.app (F.op.obj i) :=
    ((Ind.yonedaCompInclusion (C := Cᵒᵖ)).hom.naturality y).symm
  have hRHS : (Ind.inclusion Cᵒᵖ).map f' ≫ (indLimInclusionIso F).hom =
      (Ind.inclusion Cᵒᵖ).map (Ind.yoneda.map y ≫ colimit.ι (F.op ⋙ Ind.yoneda) i) ≫
        (indLimInclusionIso F).hom := by
    rw [Functor.map_comp, Category.assoc, map_ι_comp_indLimInclusionIso_hom, ← Category.assoc,
      ← hnat, Category.assoc, hη]
    simp [η]
  exact (cancel_mono (indLimInclusionIso F).hom).mp hRHS

/-- Two stage-factored morphisms `Pro.mk F ⟶ Pro.const Y` are equal only if they agree after
precomposing with some transition map `F.map u` at a further stage `j ⟶ i`. -/
theorem exists_map_comp_eq_of_π_comp_const_map_eq {C : Type u} [Category.{v} C]
    {I : Type v} [SmallCategory I] [IsCofiltered I]
    (F : I ⥤ C) {Y : C} {i : I} {g₁ g₂ : F.obj i ⟶ Y}
    (h : π F i ≫ const.map g₁ = π F i ≫ const.map g₂) :
    ∃ (j : I) (u : j ⟶ i), F.map u ≫ g₁ = F.map u ≫ g₂ := by
  have : IsFiltered Iᵒᵖ := inferInstance
  have hunop : Ind.yoneda.map g₁.op ≫ colimit.ι (F.op ⋙ Ind.yoneda) (op i) =
      Ind.yoneda.map g₂.op ≫ colimit.ι (F.op ⋙ Ind.yoneda) (op i) := by
    rw [← unop_π_comp_const_map, ← unop_π_comp_const_map]
    exact congrArg Quiver.Hom.unop h
  have hstep : ∀ g : F.obj i ⟶ Y,
      Ind.yonedaCompInclusion.inv.app (op Y) ≫
        (Ind.inclusion Cᵒᵖ).map (Ind.yoneda.map g.op ≫ colimit.ι (F.op ⋙ Ind.yoneda) (op i)) ≫
        (indLimInclusionIso F).hom =
      yoneda.map g.op ≫ colimit.ι (F.op ⋙ yoneda) (op i) := fun g ↦ by
    have hnat : yoneda.map g.op ≫ Ind.yonedaCompInclusion.inv.app (F.op.obj (op i)) =
        Ind.yonedaCompInclusion.inv.app (op Y) ≫
          (Ind.inclusion Cᵒᵖ).map (Ind.yoneda.map g.op) :=
      (Ind.yonedaCompInclusion (C := Cᵒᵖ)).inv.naturality g.op
    rw [Functor.map_comp, Category.assoc, map_ι_comp_indLimInclusionIso_hom]
    have hinv : Ind.yonedaCompInclusion.inv.app (F.op.obj (op i)) ≫
        Ind.yonedaCompInclusion.hom.app (F.op.obj (op i)) = 𝟙 _ :=
      (Ind.yonedaCompInclusion (C := Cᵒᵖ)).inv_hom_id_app _
    rw [← Category.assoc, ← Category.assoc, ← hnat, Category.assoc, Category.assoc,
      ← Category.assoc _ (Ind.yonedaCompInclusion.hom.app (F.op.obj (op i))),
      hinv]
    erw [Category.id_comp]
  have hinc : yoneda.map g₁.op ≫ colimit.ι (F.op ⋙ yoneda) (op i) =
      yoneda.map g₂.op ≫ colimit.ι (F.op ⋙ yoneda) (op i) := by
    rw [← hstep g₁, ← hstep g₂, hunop]
  have hyon := congrArg yonedaEquiv hinc
  simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] at hyon
  let ev : (Cᵒᵖᵒᵖ ⥤ Type v) ⥤ Type v := (evaluation Cᵒᵖᵒᵖ (Type v)).obj (op (op Y))
  let hev := preservesColimitIso ev (F.op ⋙ yoneda)
  have hcol : (colimit.ι ((F.op ⋙ yoneda) ⋙ ev) (op i)) g₁.op =
      (colimit.ι ((F.op ⋙ yoneda) ⋙ ev) (op i)) g₂.op := by
    have h1 := congrArg (fun f : ((F.op ⋙ yoneda) ⋙ ev).obj (op i) ⟶ _ ↦ f g₁.op)
      (ι_preservesColimitIso_inv ev (F.op ⋙ yoneda) (op i))
    have h2 := congrArg (fun f : ((F.op ⋙ yoneda) ⋙ ev).obj (op i) ⟶ _ ↦ f g₂.op)
      (ι_preservesColimitIso_inv ev (F.op ⋙ yoneda) (op i))
    dsimp [ev, types_comp_apply] at h1 h2
    exact hev.toEquiv.symm.injective (h1.trans (hyon.trans h2.symm))
  obtain ⟨k, f₁, f₂, hkf⟩ :=
    (Types.FilteredColimit.colimit_eq_iff ((F.op ⋙ yoneda) ⋙ ev)).mp hcol
  let m := IsFiltered.coeq f₁ f₂
  let e : k ⟶ m := IsFiltered.coeqHom f₁ f₂
  refine ⟨m.unop, (f₁ ≫ e).unop, ?_⟩
  apply Quiver.Hom.op_inj
  have h1 : ((F.op ⋙ yoneda) ⋙ ev).map (f₁ ≫ e) g₁.op =
      ((F.op ⋙ yoneda) ⋙ ev).map (f₂ ≫ e) g₂.op := by
    simp only [Functor.map_comp, types_comp_apply]
    exact congrArg (((F.op ⋙ yoneda) ⋙ ev).map e) hkf
  have hcoeq := IsFiltered.coeq_condition f₁ f₂
  have h1' : ((F.op ⋙ yoneda) ⋙ ev).map (f₁ ≫ e) g₁.op =
      ((F.op ⋙ yoneda) ⋙ ev).map (f₁ ≫ e) g₂.op := by
    conv_rhs => rw [hcoeq]
    exact h1
  simpa [ev] using h1'

end TauCeti.Pro

namespace PadicInt

section ProVsDiscreteColimit

variable (p : ℕ) [hp : Fact p.Prime]

/-- The cofiltered diagram `ℕᵒᵖ ⥤ AddCommGrpCat` sending `op j` to `ZMod (p ^ j) × A` with
reduction modulo `p ^ j` on the first factor and identity on `A`. -/
@[expose]
noncomputable def zmodPowProdDiagram (A : Type) [AddCommGroup A] :
    ℕᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj j := AddCommGrpCat.of (ZMod (p ^ j.unop) × A)
  map {j₂ j₁} f :=
    AddCommGrpCat.ofHom <|
      (ZMod.castHom (pow_dvd_pow p (leOfHom f.unop)) (ZMod (p ^ j₁.unop))).toAddMonoidHom.prodMap
        (AddMonoidHom.id A)
  map_id j := by apply AddCommGrpCat.hom_ext; ext ⟨z, a⟩ <;> simp
  map_comp {j₃ j₂ j₁} f g := by
    apply AddCommGrpCat.hom_ext; ext ⟨z, a⟩
    · change ZMod.castHom (pow_dvd_pow p (leOfHom (f ≫ g).unop)) (ZMod (p ^ j₁.unop)) z =
        ZMod.castHom (pow_dvd_pow p (leOfHom g.unop)) (ZMod (p ^ j₁.unop))
          (ZMod.castHom (pow_dvd_pow p (leOfHom f.unop)) (ZMod (p ^ j₂.unop)) z)
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    · rfl

/-- The pro-abelian group $\varprojlim_j (\mathbb{Z}/p^j\mathbb{Z} \times A)$ in
`TauCeti.Pro AddCommGrpCat`. -/
noncomputable abbrev proPadicIntProd (A : Type) [AddCommGroup A] :
    TauCeti.Pro AddCommGrpCat.{0} :=
  TauCeti.Pro.mk (zmodPowProdDiagram p A)

/-- Natural transformation implementing multiplication by `p` on the first factor of
`zmodPowProdDiagram p A`. -/
@[expose]
noncomputable def mulPFstNatTrans (A : Type) [AddCommGroup A] :
    zmodPowProdDiagram p A ⟶ zmodPowProdDiagram p A where
  app j := AddCommGrpCat.ofHom <|
    (nsmulAddMonoidHom (α := ZMod (p ^ j.unop)) p).prodMap (AddMonoidHom.id A)
  naturality {j₂ j₁} f := by
    apply AddCommGrpCat.hom_ext; ext ⟨z, a⟩
    exact Prod.ext
      (map_nsmul (ZMod.castHom (pow_dvd_pow p (leOfHom f.unop)) (ZMod (p ^ j₁.unop))) p z).symm
      rfl

/-- Multiplication by `p` on the first factor of `proPadicIntProd p A` in
`TauCeti.Pro AddCommGrpCat`. -/
@[expose]
noncomputable def proMulPFst (A : Type) [AddCommGroup A] :
    proPadicIntProd p A ⟶ proPadicIntProd p A :=
  TauCeti.Pro.lim.map (mulPFstNatTrans p A)

/-- Stage-`j` projection `(ℤ/p^j × A) ⟶ A` in `AddCommGrpCat`. -/
@[expose]
noncomputable def stageSnd (A : Type) [AddCommGroup A] (j : ℕ) :
    (zmodPowProdDiagram p A).obj (op j) ⟶ AddCommGrpCat.of A :=
  AddCommGrpCat.ofHom (AddMonoidHom.snd (ZMod (p ^ j)) A)

/-- Stage-`j` right inclusion `A ⟶ (ℤ/p^j × A)` in `AddCommGrpCat`. -/
@[expose]
noncomputable def stageInr (A : Type) [AddCommGroup A] (j : ℕ) :
    AddCommGrpCat.of A ⟶ (zmodPowProdDiagram p A).obj (op j) :=
  AddCommGrpCat.ofHom (AddMonoidHom.inr (ZMod (p ^ j)) A)

/-- Canonical projection `proPadicIntProd p A ⟶ Pro.const A` onto the second factor. -/
noncomputable def proSnd (A : Type) [AddCommGroup A] :
    proPadicIntProd p A ⟶ TauCeti.Pro.const.obj (AddCommGrpCat.of A) :=
  TauCeti.Pro.π (zmodPowProdDiagram p A) (op 0) ≫ TauCeti.Pro.const.map (stageSnd p A 0)

omit hp in
theorem proSnd_eq_π_comp_snd (A : Type) [AddCommGroup A] (j : ℕ) :
    proSnd p A =
      TauCeti.Pro.π (zmodPowProdDiagram p A) (op j) ≫ TauCeti.Pro.const.map (stageSnd p A j) := by
  have hle : (0 : ℕ) ≤ j := Nat.zero_le j
  rw [proSnd, ← TauCeti.Pro.π_naturality (zmodPowProdDiagram p A) (op (homOfLE hle)),
    Category.assoc, ← Functor.map_comp]
  rfl

/-- Canonical section `Pro.const A ⟶ proPadicIntProd p A` sending `a ↦ (0, a)` at every stage. -/
noncomputable def proInr (A : Type) [AddCommGroup A] :
    TauCeti.Pro.const.obj (AddCommGrpCat.of A) ⟶ proPadicIntProd p A :=
  TauCeti.Pro.lift
    { pt := TauCeti.Pro.const.obj (AddCommGrpCat.of A)
      π :=
        { app := fun j ↦ TauCeti.Pro.const.map (stageInr p A j.unop)
          naturality := fun {j₂ j₁} f ↦ by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
              Functor.comp_map, ← Functor.map_comp]
            congr 1; apply AddCommGrpCat.hom_ext; ext a
            exact Prod.ext
              (map_zero (ZMod.castHom (pow_dvd_pow p (leOfHom f.unop)) (ZMod (p ^ j₁.unop)))).symm
              rfl } }

omit hp in
@[simp]
theorem proInr_comp_π (A : Type) [AddCommGroup A] (j : ℕᵒᵖ) :
    proInr p A ≫ TauCeti.Pro.π (zmodPowProdDiagram p A) j =
      TauCeti.Pro.const.map (stageInr p A j.unop) :=
  TauCeti.Pro.lift_π _ j

omit hp in
@[simp]
theorem proInr_comp_proSnd (A : Type) [AddCommGroup A] :
    proInr p A ≫ proSnd p A = 𝟙 (TauCeti.Pro.const.obj (AddCommGrpCat.of A)) := by
  rw [proSnd, ← Category.assoc, proInr_comp_π, ← Functor.map_comp]
  have hid : stageInr p A 0 ≫ stageSnd p A 0 = 𝟙 (AddCommGrpCat.of A) := by
    apply AddCommGrpCat.hom_ext; ext a; rfl
  rw [show stageInr p A (op 0).unop ≫ stageSnd p A 0 = 𝟙 (AddCommGrpCat.of A) from hid,
    TauCeti.Pro.const.map_id]

omit hp in
@[simp]
theorem proInr_comp_proMulPFst (A : Type) [AddCommGroup A] :
    proInr p A ≫ proMulPFst p A = proInr p A := by
  apply TauCeti.Pro.hom_ext; intro j
  rw [Category.assoc, proMulPFst, TauCeti.Pro.lim_map_π, ← Category.assoc, proInr_comp_π,
    ← Functor.map_comp]
  congr 1; apply AddCommGrpCat.hom_ext; ext a
  exact Prod.ext (smul_zero p) rfl

omit hp in
@[simp]
theorem proMulPFst_comp_proSnd (A : Type) [AddCommGroup A] :
    proMulPFst p A ≫ proSnd p A = proSnd p A := by
  rw [proSnd, ← Category.assoc, proMulPFst, TauCeti.Pro.lim_map_π, Category.assoc,
    ← Functor.map_comp]
  rfl

/-- Iterated `proMulPFst p A` morphism `n` times. -/
@[expose]
noncomputable def proMulPFstPow (A : Type) [AddCommGroup A] :
    ℕ → (proPadicIntProd p A ⟶ proPadicIntProd p A)
  | 0 => 𝟙 (proPadicIntProd p A)
  | n + 1 => proMulPFstPow A n ≫ proMulPFst p A

omit hp in
private lemma proMulPFstPow_zero (A : Type) [AddCommGroup A] :
    proMulPFstPow p A 0 = 𝟙 _ := rfl

omit hp in
private lemma proMulPFstPow_add (A : Type) [AddCommGroup A] (m n : ℕ) :
    proMulPFstPow p A (m + n) = proMulPFstPow p A m ≫ proMulPFstPow p A n := by
  induction n with
  | zero => rw [Nat.add_zero, proMulPFstPow_zero, Category.comp_id]
  | succ n ih => rw [← Nat.add_assoc, proMulPFstPow, ih, proMulPFstPow, Category.assoc]

private noncomputable def nsmulProdHom (A : Type) [AddCommGroup A] (j m : ℕ) :
    (zmodPowProdDiagram p A).obj (op j) ⟶ (zmodPowProdDiagram p A).obj (op j) :=
  AddCommGrpCat.ofHom ((nsmulAddMonoidHom (α := ZMod (p ^ j)) m).prodMap (AddMonoidHom.id A))

omit hp in
private lemma proMulPFstPow_comp_π (A : Type) [AddCommGroup A] (n : ℕ) (j : ℕᵒᵖ) :
    proMulPFstPow p A n ≫ TauCeti.Pro.π (zmodPowProdDiagram p A) j =
      TauCeti.Pro.π (zmodPowProdDiagram p A) j ≫
        TauCeti.Pro.const.map (nsmulProdHom p A j.unop (p ^ n)) := by
  induction n with
  | zero =>
    rw [proMulPFstPow_zero, Category.id_comp, pow_zero]
    have h1 : nsmulProdHom p A j.unop 1 = 𝟙 ((zmodPowProdDiagram p A).obj j) := by
      apply AddCommGrpCat.hom_ext; ext ⟨z, a⟩
      exact Prod.ext (one_smul ℕ z) rfl
    rw [h1, TauCeti.Pro.const.map_id, Category.comp_id]
  | succ n ih =>
    rw [proMulPFstPow, Category.assoc, proMulPFst, TauCeti.Pro.lim_map_π,
      ← Category.assoc, ih, Category.assoc, ← Functor.map_comp]
    congr 2; apply AddCommGrpCat.hom_ext; ext ⟨z, a⟩
    exact Prod.ext (by change p • (p ^ n • z) = p ^ (n + 1) • z; rw [smul_smul, ← pow_succ']) rfl

omit hp in
private lemma proInr_comp_proMulPFstPow (A : Type) [AddCommGroup A] (n : ℕ) :
    proInr p A ≫ proMulPFstPow p A n = proInr p A := by
  induction n with
  | zero => rw [proMulPFstPow_zero, Category.comp_id]
  | succ n ih => rw [proMulPFstPow, ← Category.assoc, ih, proInr_comp_proMulPFst]

omit hp in
private lemma proMulPFstPow_comp_proSnd (A : Type) [AddCommGroup A] (n : ℕ) :
    proMulPFstPow p A n ≫ proSnd p A = proSnd p A := by
  induction n with
  | zero => rw [proMulPFstPow_zero, Category.id_comp]
  | succ n ih => rw [proMulPFstPow, Category.assoc, proMulPFst_comp_proSnd, ih]

/-- The directed system `k ↦ Pro.mk (j ↦ ZMod (p^j) × A)` under multiplication by `p` on the
first factor in `TauCeti.Pro AddCommGrpCat`. -/
@[expose]
noncomputable def proMulPFstDiagram (A : Type) [AddCommGroup A] :
    ℕ ⥤ TauCeti.Pro AddCommGrpCat.{0} where
  obj _ := proPadicIntProd p A
  map {k₁ k₂} _ := proMulPFstPow p A (k₂ - k₁)
  map_id k := by rw [Nat.sub_self, proMulPFstPow_zero]
  map_comp {k₁ k₂ k₃} f g := by
    have h12 : k₁ ≤ k₂ := leOfHom f
    have h23 : k₂ ≤ k₃ := leOfHom g
    rw [show k₃ - k₁ = (k₂ - k₁) + (k₃ - k₂) by omega, proMulPFstPow_add]

/-- The canonical cocone over `proMulPFstDiagram p A` with vertex `Pro.const A` and legs
`proSnd p A`. -/
@[expose]
noncomputable def proSndCocone (A : Type) [AddCommGroup A] :
    Cocone (proMulPFstDiagram p A) where
  pt := TauCeti.Pro.const.obj (AddCommGrpCat.of A)
  ι :=
    { app := fun _ ↦ proSnd p A
      naturality := fun {k₁ k₂} _ ↦ by
        simp only [Functor.const_obj_obj, Functor.const_obj_map]
        exact (proMulPFstPow_comp_proSnd p A (k₂ - k₁)).trans (Category.comp_id _).symm }

private lemma pow_card_nsmul_eq_zero_of_zmod_pow {B : Type} [AddCommGroup B] [Finite B]
    (m : ℕ) (g : ZMod (p ^ m) →+ B) (z : ZMod (p ^ m)) :
    p ^ Nat.card B • g z = 0 := by
  have hpm : p ^ m • g z = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow hp.out).mp (addOrderOf_dvd_of_nsmul_eq_zero hpm)
  have hle_card : p ^ t ≤ Nat.card B := ht ▸ Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard _)
  have hlt_pow : Nat.card B < p ^ Nat.card B :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.out.two_le _)
  have ht_le : t ≤ Nat.card B :=
    (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (hle_card.trans hlt_pow.le)
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (ht ▸ pow_dvd_pow p ht_le)

/-- **Pro-abelian colimit for finite targets**: for every finite abelian group `B` and every
cocone `c` over `proMulPFstDiagram p A` with vertex `Pro.const B`, there is a unique morphism
`h : Pro.const A ⟶ Pro.const B` satisfying `proSnd p A ≫ h = c.ι.app k` for all `k`. -/
theorem existsUnique_desc_proSndCocone_of_finite (A B : Type) [AddCommGroup A] [AddCommGroup B]
    [Finite B] (c : Cocone (proMulPFstDiagram p A))
    (hc : c.pt = TauCeti.Pro.const.obj (AddCommGrpCat.of B)) :
    ∃! h : TauCeti.Pro.const.obj (AddCommGrpCat.of A) ⟶ c.pt,
      ∀ k : ℕ, (proSndCocone p A).ι.app k ≫ h = c.ι.app k := by
  rcases c with ⟨pt, ι⟩; dsimp only at hc ⊢; subst hc
  let c : Cocone (proMulPFstDiagram p A) := ⟨TauCeti.Pro.const.obj (AddCommGrpCat.of B), ι⟩
  let app : ∀ m : ℕ, proPadicIntProd p A ⟶ TauCeti.Pro.const.obj (AddCommGrpCat.of B) :=
    fun m ↦ c.ι.app m
  let N := Nat.card B
  refine ⟨proInr p A ≫ app 0, fun k ↦ ?_, fun h' hh' ↦ ?_⟩
  · have hstep : app k = proMulPFstPow p A N ≫ app (k + N) := by
      have hw := c.w (homOfLE (Nat.le_add_right k N))
      dsimp only [proMulPFstDiagram] at hw
      rw [Nat.add_sub_cancel_left] at hw
      exact hw.symm
    obtain ⟨j, g, hg⟩ := TauCeti.Pro.exists_eq_π_comp_const_map (zmodPowProdDiagram p A)
      (AddCommGrpCat.of B) (app (k + N))
    have hkill : nsmulProdHom p A j.unop (p ^ N) ≫ g =
        stageSnd p A j.unop ≫ (stageInr p A j.unop ≫ g) := by
      apply AddCommGrpCat.hom_ext; ext ⟨z, a⟩
      let g' : ZMod (p ^ j.unop) × A →+ B := g.hom
      change g' (p ^ N • z, a) = g' (0, a)
      have hdecomp : (p ^ N • z, a) = (p ^ N • z, (0 : A)) + (0, a) := by ext <;> simp
      have h0 : g' (p ^ N • z, (0 : A)) = 0 := by
        have hpc := pow_card_nsmul_eq_zero_of_zmod_pow p j.unop
          (g'.comp (AddMonoidHom.inl (ZMod (p ^ j.unop)) A)) z
        change p ^ N • g' (z, (0 : A)) = 0 at hpc
        rw [← map_nsmul, Prod.smul_mk, smul_zero] at hpc; exact hpc
      rw [hdecomp, map_add, h0, zero_add]
    have hc_eq : app k = proSnd p A ≫ (proInr p A ≫ app (k + N)) := by
      rw [hstep, hg, ← Category.assoc, proMulPFstPow_comp_π, Category.assoc, ← Functor.map_comp,
        hkill, Functor.map_comp, ← Category.assoc, ← proSnd_eq_π_comp_snd,
        Functor.map_comp, ← proInr_comp_π p A j]
      simp only [Category.assoc]
    have h0k : proInr p A ≫ app (k + N) = proInr p A ≫ app 0 := by
      have hw := c.w (homOfLE (Nat.zero_le (k + N)))
      dsimp only [proMulPFstDiagram] at hw; rw [Nat.sub_zero] at hw
      have h1 := congrArg (proInr p A ≫ ·) hw.symm
      rw [← Category.assoc, proInr_comp_proMulPFstPow] at h1; exact h1.symm
    change proSnd p A ≫ (proInr p A ≫ app 0) = app k; rw [hc_eq, h0k]
  · calc h' = (proInr p A ≫ proSnd p A) ≫ h' := by rw [proInr_comp_proSnd, Category.id_comp]
      _ = proInr p A ≫ (proSnd p A ≫ h') := Category.assoc _ _ _
      _ = proInr p A ≫ app 0 := by have h0 : proSnd p A ≫ h' = app 0 := hh' 0; rw [h0]

/-! #### Pr\"ufer Counterexample in Full `TauCeti.Pro AddCommGrpCat` -/

private noncomputable def pruferStageHom (k : ℕ) :
    ZMod (p ^ k) →+ ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup where
  toFun z := QuotientAddGroup.mk ((z.val : ℚ_[p]) / (p : ℚ_[p]) ^ k)
  map_zero' := by simp
  map_add' x y := by
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
    have hadd := ZMod.val_add x y
    have hdiv := Nat.div_add_mod (x.val + y.val) (p ^ k)
    have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hdiff : -((x + y).val : ℚ_[p]) / (p : ℚ_[p]) ^ k +
        ((x.val : ℚ_[p]) / (p : ℚ_[p]) ^ k + (y.val : ℚ_[p]) / (p : ℚ_[p]) ^ k) =
        (((x.val + y.val) / p ^ k : ℕ) : ℚ_[p]) := by
      have hcast : ((x.val : ℚ_[p]) + (y.val : ℚ_[p])) - ((x + y).val : ℚ_[p]) =
          (((x.val + y.val) / p ^ k : ℕ) : ℚ_[p]) * (p : ℚ_[p]) ^ k := by
        rw [hadd]
        have hq : ((x.val + y.val : ℕ) : ℚ_[p]) =
            ((p ^ k * ((x.val + y.val) / p ^ k) + (x.val + y.val) % p ^ k : ℕ) : ℚ_[p]) := by
          rw [hdiv]
        push_cast at hq; linear_combination hq
      field_simp [hpk]; linear_combination hcast
    rw [← neg_div, hdiff]; exact natCast_mem (PadicInt.subring p) _

private noncomputable def pruferMap (k : ℕ) (A : Type) [AddCommGroup A] :
    (zmodPowProdDiagram p A).obj (op k) ⟶
      AddCommGrpCat.of (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) :=
  AddCommGrpCat.ofHom ((pruferStageHom p k).comp (AddMonoidHom.fst (ZMod (p ^ k)) A))

/-- Explicit cocone over `proMulPFstDiagram p A` into the Pr\"ufer $p$-group
$\mathbb{Q}_p / \mathbb{Z}_p$. -/
noncomputable def pruferCocone (A : Type) [AddCommGroup A] :
    Cocone (proMulPFstDiagram p A) where
  pt := TauCeti.Pro.const.obj (AddCommGrpCat.of (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup))
  ι :=
    { app := fun k ↦ TauCeti.Pro.π (zmodPowProdDiagram p A) (op k) ≫
        TauCeti.Pro.const.map (pruferMap p k A)
      naturality := fun {k₁ k₂} f ↦ by
        have hle : k₁ ≤ k₂ := leOfHom f
        dsimp only [proMulPFstDiagram, Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.comp_id, ← Category.assoc, proMulPFstPow_comp_π, Category.assoc,
          ← Functor.map_comp,
          ← TauCeti.Pro.π_naturality (zmodPowProdDiagram p A) (op (homOfLE hle)),
          Category.assoc, ← Functor.map_comp]
        congr 2; apply AddCommGrpCat.hom_ext; ext ⟨z, a⟩
        change pruferStageHom p k₂ (p ^ (k₂ - k₁) • z) =
          pruferStageHom p k₁ (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) z)
        have hpow_nat : p ^ k₂ = p ^ (k₂ - k₁) * p ^ k₁ := by rw [← pow_add, Nat.sub_add_cancel hle]
        have hpow : (p : ℚ_[p]) ^ k₂ = (p : ℚ_[p]) ^ (k₂ - k₁) * (p : ℚ_[p]) ^ k₁ := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have : NeZero (p ^ k₂) := ⟨pow_ne_zero k₂ hp.out.ne_zero⟩
        have : NeZero (p ^ k₁) := ⟨pow_ne_zero k₁ hp.out.ne_zero⟩
        rw [pruferStageHom, pruferStageHom]
        dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [QuotientAddGroup.eq]
        have hzval : (p ^ (k₂ - k₁) • z).val = (p ^ (k₂ - k₁) * z.val) % p ^ k₂ := by
          rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
        have hmod : (p ^ (k₂ - k₁) • z).val = p ^ (k₂ - k₁) * (z.val % p ^ k₁) := by
          rw [hzval]; conv_lhs => rhs; rw [hpow_nat]
          exact Nat.mul_mod_mul_left (p ^ (k₂ - k₁)) z.val (p ^ k₁)
        have hcast_eq :
            (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ k₁)) z).val = z.val % p ^ k₁ := by
          conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.val_natCast]
        rw [hmod, hcast_eq, Nat.cast_mul, Nat.cast_pow, hpow,
          mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)),
          neg_add_cancel]; exact zero_mem _ }

/-- The Pr\"ufer cocone does not factor through `proSndCocone p A`. -/
theorem not_exists_desc_pruferCocone (A : Type) [AddCommGroup A] :
    ¬ ∃ h : TauCeti.Pro.const.obj (AddCommGrpCat.of A) ⟶ (pruferCocone p A).pt,
        ∀ k : ℕ, (proSndCocone p A).ι.app k ≫ h = (pruferCocone p A).ι.app k := by
  rintro ⟨h, hh⟩
  obtain ⟨gA, hgA⟩ : ∃ gA : AddCommGrpCat.of A ⟶
      AddCommGrpCat.of (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup),
      TauCeti.Pro.const.map gA = h :=
    ⟨TauCeti.Pro.const.preimage h, TauCeti.Pro.const.map_preimage h⟩
  have h1 : proSnd p A ≫ TauCeti.Pro.const.map gA = (pruferCocone p A).ι.app 1 := by
    rw [hgA]; exact hh 1
  have h1' : TauCeti.Pro.π (zmodPowProdDiagram p A) (op 1) ≫
      TauCeti.Pro.const.map (stageSnd p A 1 ≫ gA) =
      TauCeti.Pro.π (zmodPowProdDiagram p A) (op 1) ≫ TauCeti.Pro.const.map (pruferMap p 1 A) := by
    rw [Functor.map_comp, ← Category.assoc, ← proSnd_eq_π_comp_snd p A 1]; exact h1
  obtain ⟨j, u, hu⟩ :=
    TauCeti.Pro.exists_map_comp_eq_of_π_comp_const_map_eq (zmodPowProdDiagram p A) h1'
  have hle : 1 ≤ j.unop := leOfHom u.unop
  have heval := congrArg (fun f ↦ f.hom ((1 : ZMod (p ^ j.unop)), (0 : A))) hu
  change gA.hom (0 : A) =
    pruferStageHom p 1 (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ 1)) (1 : ZMod (p ^ j.unop)))
    at heval
  rw [map_zero, map_one, pruferStageHom] at heval
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at heval
  have : Fact (1 < p ^ 1) := ⟨by rw [pow_one]; exact hp.out.one_lt⟩
  rw [ZMod.val_one, Nat.cast_one, pow_one] at heval
  have hmem : (1 : ℚ_[p]) / (p : ℚ_[p]) ∈ (PadicInt.subring p).toAddSubgroup :=
    (QuotientAddGroup.eq_zero_iff _).mp heval.symm
  have hle1 : ‖(1 : ℚ_[p]) / (p : ℚ_[p])‖ ≤ 1 := hmem
  have hnorm : ‖(1 : ℚ_[p]) / (p : ℚ_[p])‖ = (p : ℝ) := by
    rw [one_div, norm_inv, Padic.norm_p, inv_inv]
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  linarith [hnorm ▸ hle1]

/-- **Failure of colimit in full `TauCeti.Pro AddCommGrpCat`**: `proSndCocone p A` is not a
colimit cocone in `TauCeti.Pro AddCommGrpCat`. -/
theorem not_nonempty_isColimit_proSndCocone (A : Type) [AddCommGroup A] :
    ¬ Nonempty (IsColimit (proSndCocone p A)) := by
  rintro ⟨hc⟩
  exact not_exists_desc_pruferCocone p A ⟨hc.desc (pruferCocone p A), fun k ↦ hc.fac _ k⟩

/-! #### Discrete Directed System $k \mapsto \mathbb{Z}_p \times A$ with Colimit
$\mathbb{Q}_p \times A$ -/

/-- The discrete directed system `ℕ ⥤ AddCommGrpCat` sending `k` to `ℤ_[p] × A` with transition
maps `(x, a) ↦ (p ^ (k₂ - k₁) * x, a)`. -/
@[expose]
noncomputable def discreteMulPFstDiagram (A : Type) [AddCommGroup A] :
    ℕ ⥤ AddCommGrpCat.{0} where
  obj _ := AddCommGrpCat.of (ℤ_[p] × A)
  map {k₁ k₂} _ :=
    AddCommGrpCat.ofHom <|
      (AddMonoidHom.mulLeft ((p : ℤ_[p]) ^ (k₂ - k₁))).prodMap (AddMonoidHom.id A)
  map_id k := by
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext fun ⟨x, a⟩ ↦ Prod.ext ?_ rfl
    simp
  map_comp {k₁ k₂ k₃} f g := by
    have h12 : k₁ ≤ k₂ := leOfHom f; have h23 : k₂ ≤ k₃ := leOfHom g
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext fun ⟨x, a⟩ ↦ Prod.ext ?_ rfl
    change (p : ℤ_[p]) ^ (k₃ - k₁) * x =
      (p : ℤ_[p]) ^ (k₃ - k₂) * ((p : ℤ_[p]) ^ (k₂ - k₁) * x)
    rw [← mul_assoc, ← pow_add, show k₃ - k₂ + (k₂ - k₁) = k₃ - k₁ by omega]

/-- The colimit cocone over `discreteMulPFstDiagram p A` with vertex $\mathbb{Q}_p \times A$ and
legs $(x, a) \mapsto (x / p^k, a)$. -/
@[expose]
noncomputable def discretePadicColimitCocone (A : Type) [AddCommGroup A] :
    Cocone (discreteMulPFstDiagram p A) where
  pt := AddCommGrpCat.of (ℚ_[p] × A)
  ι :=
    { app := fun k ↦ AddCommGrpCat.ofHom
        { toFun := fun (xa : ℤ_[p] × A) ↦ ((xa.1 : ℚ_[p]) / (p : ℚ_[p]) ^ k, xa.2)
          map_zero' := by simp
          map_add' := fun (x y : ℤ_[p] × A) ↦ Prod.ext (by
            change ((x.1 + y.1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ k =
              (x.1 : ℚ_[p]) / (p : ℚ_[p]) ^ k + (y.1 : ℚ_[p]) / (p : ℚ_[p]) ^ k
            rw [PadicInt.coe_add, add_div]) rfl }
      naturality := fun {k₁ k₂} f ↦ by
        have hle : k₁ ≤ k₂ := leOfHom f
        dsimp only [discreteMulPFstDiagram, Functor.const_obj_obj, Functor.const_obj_map]
        rw [Category.comp_id]; apply AddCommGrpCat.hom_ext
        refine AddMonoidHom.ext fun ⟨x, a⟩ ↦ Prod.ext ?_ rfl
        change (((p : ℤ_[p]) ^ (k₂ - k₁) * x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ k₂ =
          (x : ℚ_[p]) / (p : ℚ_[p]) ^ k₁
        have hpow : (p : ℚ_[p]) ^ k₂ = (p : ℚ_[p]) ^ (k₂ - k₁) * (p : ℚ_[p]) ^ k₁ := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, hpow,
          mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))] }

private lemma exists_padicInt_div_pow (q : ℚ_[p]) :
    ∃ (k : ℕ) (x : ℤ_[p]), (x : ℚ_[p]) / (p : ℚ_[p]) ^ k = q := by
  by_cases hq : q = 0
  · exact ⟨0, 0, by simp [hq]⟩
  · let k : ℕ := (-q.valuation).toNat
    have hnorm : ‖(p : ℚ_[p]) ^ k * q‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hq,
        ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
      exact zpow_le_one_of_nonpos₀ (Nat.one_le_cast.mpr hp.out.one_lt.le) (by dsimp [k]; omega)
    exact ⟨k, ⟨(p : ℚ_[p]) ^ k * q, hnorm⟩,
      mul_div_cancel_left₀ q (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero))⟩

private lemma div_pow_mul_pow_eq {k m : ℕ} (hkm : k ≤ m) (x : ℤ_[p]) :
    (x : ℚ_[p]) / (p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ m = (p : ℚ_[p]) ^ (m - k) * (x : ℚ_[p]) := by
  have hp0 : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [show (p : ℚ_[p]) ^ m = (p : ℚ_[p]) ^ (m - k) * (p : ℚ_[p]) ^ k by
    rw [← pow_add, Nat.sub_add_cancel hkm]]
  field_simp [hp0]

private noncomputable def coconeLeg {A : Type} [AddCommGroup A]
    (s : Cocone (discreteMulPFstDiagram p A)) (k : ℕ) :
    AddCommGrpCat.of (ℤ_[p] × A) ⟶ s.pt :=
  s.ι.app k

private lemma discrete_cocone_well_defined {A : Type} [AddCommGroup A]
    (s : Cocone (discreteMulPFstDiagram p A)) {k₁ k₂ : ℕ} {x₁ x₂ : ℤ_[p]} {a : A}
    (h : (x₁ : ℚ_[p]) / (p : ℚ_[p]) ^ k₁ = (x₂ : ℚ_[p]) / (p : ℚ_[p]) ^ k₂) :
    (coconeLeg p s k₁).hom (x₁, a) = (coconeLeg p s k₂).hom (x₂, a) := by
  let m := max k₁ k₂
  have hm₁ : k₁ ≤ m := le_max_left k₁ k₂
  have hm₂ : k₂ ≤ m := le_max_right k₁ k₂
  have hmul : (p : ℤ_[p]) ^ (m - k₁) * x₁ = (p : ℤ_[p]) ^ (m - k₂) * x₂ := by
    apply PadicInt.coe_inj.mp
    simpa [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] using
      (div_pow_mul_pow_eq p hm₁ x₁).symm.trans
        ((congrArg (· * (p : ℚ_[p]) ^ m) h).trans (div_pow_mul_pow_eq p hm₂ x₂))
  have hw₁ :
      (coconeLeg p s m).hom ((p : ℤ_[p]) ^ (m - k₁) * x₁, a) = (coconeLeg p s k₁).hom (x₁, a) :=
    congrArg (fun f ↦ f.hom (x₁, a)) (s.w (homOfLE hm₁))
  have hw₂ :
      (coconeLeg p s m).hom ((p : ℤ_[p]) ^ (m - k₂) * x₂, a) = (coconeLeg p s k₂).hom (x₂, a) :=
    congrArg (fun f ↦ f.hom (x₂, a)) (s.w (homOfLE hm₂))
  rw [← hw₁, ← hw₂, hmul]

private noncomputable def discreteColimitDescHom {A : Type} [AddCommGroup A]
    (s : Cocone (discreteMulPFstDiagram p A)) : ℚ_[p] × A →+ s.pt where
  toFun qa :=
    let k := (exists_padicInt_div_pow p qa.1).choose
    let x := (exists_padicInt_div_pow p qa.1).choose_spec.choose
    (coconeLeg p s k).hom (x, qa.2)
  map_zero' := by
    have h0 : ((exists_padicInt_div_pow p (0 : ℚ_[p])).choose_spec.choose : ℚ_[p]) /
        (p : ℚ_[p]) ^ (exists_padicInt_div_pow p (0 : ℚ_[p])).choose =
        ((0 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ 0 := by
      simpa using (exists_padicInt_div_pow p (0 : ℚ_[p])).choose_spec.choose_spec
    exact (discrete_cocone_well_defined p s (a := (0 : A)) h0).trans
      (map_zero (coconeLeg p s 0).hom)
  map_add' q₁a₁ q₂a₂ := by
    rcases q₁a₁ with ⟨q₁, a₁⟩; rcases q₂a₂ with ⟨q₂, a₂⟩
    set k₁ := (exists_padicInt_div_pow p q₁).choose
    set x₁ := (exists_padicInt_div_pow p q₁).choose_spec.choose
    have hx₁ : (x₁ : ℚ_[p]) / (p : ℚ_[p]) ^ k₁ = q₁ :=
      (exists_padicInt_div_pow p q₁).choose_spec.choose_spec
    set k₂ := (exists_padicInt_div_pow p q₂).choose
    set x₂ := (exists_padicInt_div_pow p q₂).choose_spec.choose
    have hx₂ : (x₂ : ℚ_[p]) / (p : ℚ_[p]) ^ k₂ = q₂ :=
      (exists_padicInt_div_pow p q₂).choose_spec.choose_spec
    set m := max k₁ k₂
    have hdiv : ∀ {k : ℕ} (hk : k ≤ m) (x : ℤ_[p]) {q : ℚ_[p]}, (x : ℚ_[p]) / (p : ℚ_[p]) ^ k = q →
        (((p : ℤ_[p]) ^ (m - k) * x : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ m = q := by
      intro k hk x q hxq
      rw [← hxq, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
        show (p : ℚ_[p]) ^ m = (p : ℚ_[p]) ^ (m - k) * (p : ℚ_[p]) ^ k by
          rw [← pow_add, Nat.sub_add_cancel hk]]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    have hy₁ := hdiv (le_max_left k₁ k₂) x₁ hx₁; have hy₂ := hdiv (le_max_right k₁ k₂) x₂ hx₂
    have hsum : (((p : ℤ_[p]) ^ (m - k₁) * x₁ + (p : ℤ_[p]) ^ (m - k₂) * x₂ : ℤ_[p]) : ℚ_[p]) /
        (p : ℚ_[p]) ^ m = q₁ + q₂ := by rw [PadicInt.coe_add, add_div, hy₁, hy₂]
    have hLHS := discrete_cocone_well_defined p s (a := a₁ + a₂)
      ((exists_padicInt_div_pow p (q₁ + q₂)).choose_spec.choose_spec.trans hsum.symm)
    have h1 := discrete_cocone_well_defined p s (a := a₁) (hx₁.trans hy₁.symm)
    have h2 := discrete_cocone_well_defined p s (a := a₂) (hx₂.trans hy₂.symm)
    have hadd : (coconeLeg p s k₁).hom (x₁, a₁) + (coconeLeg p s k₂).hom (x₂, a₂) =
        (coconeLeg p s m).hom
          ((p : ℤ_[p]) ^ (m - k₁) * x₁ + (p : ℤ_[p]) ^ (m - k₂) * x₂, a₁ + a₂) := by
      rw [h1, h2, ← map_add]; rfl
    exact hLHS.trans hadd.symm

/-- **Discrete filtered colimit**: $\mathbb{Q}_p \times A$ is the colimit of the directed system
$k \mapsto \mathbb{Z}_p \times A$ in `AddCommGrpCat`. -/
noncomputable def discretePadicColimitCoconeIsColimit (A : Type) [AddCommGroup A] :
    IsColimit (discretePadicColimitCocone p A) where
  desc s := (AddCommGrpCat.ofHom (discreteColimitDescHom p s) :
    (discretePadicColimitCocone p A).pt ⟶ s.pt)
  fac s k := by
    apply AddCommGrpCat.hom_ext; ext ⟨x, a⟩
    exact discrete_cocone_well_defined p s
      (exists_padicInt_div_pow p ((x : ℚ_[p]) / (p : ℚ_[p]) ^ k)).choose_spec.choose_spec
  uniq s m hm := by
    apply AddCommGrpCat.hom_ext; ext ⟨q, a⟩
    set k := (exists_padicInt_div_pow p q).choose
    set x := (exists_padicInt_div_pow p q).choose_spec.choose
    have hx := (exists_padicInt_div_pow p q).choose_spec.choose_spec
    have hmk : m.hom ((x : ℚ_[p]) / (p : ℚ_[p]) ^ k, a) = (s.ι.app k).hom (x, a) :=
      congrArg (fun f ↦ f.hom (x, a)) (hm k)
    rwa [hx] at hmk

/-! #### Separation and Concrete `[Nontrivial]` Finite Witnesses (`ZMod 2`, `ZMod 8`) -/

/-- For every finite abelian group $A$, the discrete colimit $\mathbb{Q}_p \times A$ is not
isomorphic to the finite-target pro-colimit $A$ (either in `AddCommGrpCat` or via `Pro.const`). -/
theorem isEmpty_iso_discreteColimit_proColimit_of_finite (A : Type) [AddCommGroup A] [Finite A] :
    IsEmpty (AddCommGrpCat.of (ℚ_[p] × A) ≅ AddCommGrpCat.of A) ∧
      IsEmpty (TauCeti.Pro.const.obj (AddCommGrpCat.of (ℚ_[p] × A)) ≅
        TauCeti.Pro.const.obj (AddCommGrpCat.of A)) := by
  have : Infinite ℚ_[p] := Infinite.of_injective (fun n : ℕ ↦ (n : ℚ_[p])) Nat.cast_injective
  have : Infinite (ℚ_[p] × A) := Prod.infinite_of_left
  have h1 : IsEmpty (AddCommGrpCat.of (ℚ_[p] × A) ≅ AddCommGrpCat.of A) := ⟨fun e ↦ by
    have : Finite (ℚ_[p] × A) := Finite.of_equiv A
      { toFun := fun a ↦ e.inv.hom a
        invFun := fun qa ↦ e.hom.hom qa
        left_inv := fun a ↦ congrArg (fun f ↦ f.hom a) e.inv_hom_id
        right_inv := fun qa ↦ congrArg (fun f ↦ f.hom qa) e.hom_inv_id }
    exact not_finite (ℚ_[p] × A)⟩
  exact ⟨h1, ⟨fun e ↦ h1.false (TauCeti.Pro.const.preimageIso e)⟩⟩

/-- Concrete nontrivial separation witness for $A = \mathbb{Z}/2\mathbb{Z}$ at any prime $p$. -/
theorem pro_vs_discrete_colimit_separation_zmod_two :
    Nontrivial (ZMod 2) ∧
      (∀ (B : Type) [AddCommGroup B] [Finite B] (c : Cocone (proMulPFstDiagram p (ZMod 2))),
        c.pt = TauCeti.Pro.const.obj (AddCommGrpCat.of B) →
        ∃! h : TauCeti.Pro.const.obj (AddCommGrpCat.of (ZMod 2)) ⟶ c.pt,
          ∀ k : ℕ, (proSndCocone p (ZMod 2)).ι.app k ≫ h = c.ι.app k) ∧
      ¬ Nonempty (IsColimit (proSndCocone p (ZMod 2))) ∧
      Nonempty (IsColimit (discretePadicColimitCocone p (ZMod 2))) ∧
      IsEmpty (AddCommGrpCat.of (ℚ_[p] × ZMod 2) ≅ AddCommGrpCat.of (ZMod 2)) :=
  ⟨⟨⟨0, 1, by decide⟩⟩,
   fun B _ _ c hc ↦ existsUnique_desc_proSndCocone_of_finite p (ZMod 2) B c hc,
   not_nonempty_isColimit_proSndCocone p (ZMod 2),
   ⟨discretePadicColimitCoconeIsColimit p (ZMod 2)⟩,
   (isEmpty_iso_discreteColimit_proColimit_of_finite p (ZMod 2)).1⟩

/-- Concrete nontrivial separation witness for $A = \mathbb{Z}/8\mathbb{Z}$ at $p = 2$. -/
theorem pro_vs_discrete_colimit_separation_zmod_eight :
    Nontrivial (ZMod 8) ∧
      (∀ (B : Type) [AddCommGroup B] [Finite B] (c : Cocone (proMulPFstDiagram 2 (ZMod 8))),
        c.pt = TauCeti.Pro.const.obj (AddCommGrpCat.of B) →
        ∃! h : TauCeti.Pro.const.obj (AddCommGrpCat.of (ZMod 8)) ⟶ c.pt,
          ∀ k : ℕ, (proSndCocone 2 (ZMod 8)).ι.app k ≫ h = c.ι.app k) ∧
      ¬ Nonempty (IsColimit (proSndCocone 2 (ZMod 8))) ∧
      Nonempty (IsColimit (discretePadicColimitCocone 2 (ZMod 8))) ∧
      IsEmpty (AddCommGrpCat.of (ℚ_[2] × ZMod 8) ≅ AddCommGrpCat.of (ZMod 8)) :=
  ⟨⟨⟨0, 1, by decide⟩⟩,
   fun B _ _ c hc ↦ existsUnique_desc_proSndCocone_of_finite 2 (ZMod 8) B c hc,
   not_nonempty_isColimit_proSndCocone 2 (ZMod 8),
   ⟨discretePadicColimitCoconeIsColimit 2 (ZMod 8)⟩,
   (isEmpty_iso_discreteColimit_proColimit_of_finite 2 (ZMod 8)).1⟩

end ProVsDiscreteColimit
end PadicInt
