module

public import PaperLib.GroupTheory.GroupAction.RepresentationLinearization
public import PaperLib.RepresentationTheory.BurnsideRing.ArtinBasis
public import PaperLib.RepresentationTheory.BurnsideRing.Multiplication
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.RepresentationTheory.RepresentationRing.Mackey
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Relative Burnside Modules, Functorial Operations, and Relative Brauer Relations

This module develops the functorial operations on the Burnside ring $B(\Gamma)$, the Brauer
relations $K(\Gamma) = \ker(f_\Gamma : B(\Gamma) \to+* R_{\mathbb{Q}}(\Gamma))$, the relative
Burnside module $B(G, H) \le B(G \times H)$ spanned by graphs of subgroup homomorphisms
$\rho : K \to^* H$ ($K \le G$), the relative rational representation module
$R(G, H) \le R_{\mathbb{Q}}(G \times H)$, the restricted map $f_{G, H} : B(G, H) \to R(G, H)$
with kernel $K(G, H)$, the primitive Brauer relation $\Theta_P$ on $P \simeq C_p \times C_p$, and
the relative Brauer relation conjecture for finite $p$-groups.

## Main declarations

- `BurnsideRing.brauerRelations`, `BurnsideRing.mem_brauerRelations_iff`,
  `BurnsideRing.mem_brauerRelations_iff_mark_zpowers`,
  `BurnsideRing.brauerRelations_eq_bot_of_isCyclic`, `BurnsideRing.finrank_brauerRelations`:
  the submodule $K(\Gamma) \le B(\Gamma)$ of Brauer relations, its cyclic-mark characterization,
  triviality for cyclic groups, and $\mathbb{Z}$-rank $|\Phi_{\mathrm{noncyc}}(\Gamma)|$.
- `BurnsideRing.ind`, `BurnsideRing.res`, `BurnsideRing.inf`, `BurnsideRing.deflate`,
  `BurnsideRing.induf`, `BurnsideRing.toRepRing_ind`, `BurnsideRing.toRepRing_res`,
  `BurnsideRing.toRepRing_inf`, `BurnsideRing.induf_mem_brauerRelations`: induction, restriction,
  inflation, deflation, and induf operations on $B(\Gamma)$ with naturality into
  $R_{\mathbb{Q}}(\Gamma)$.
- `Subgroup.IsRightFreeProd`, `Subgroup.graphHom`, `Subgroup.isRightFreeProd_graphHom`,
  `Subgroup.exists_graphHom_eq_of_isRightFreeProd`: right-free subgroups of $G \times H$ and
  their classification as graphs $K \times \rho$ of homomorphisms $\rho : K \to^* H$.
- `BurnsideRing.IsRightFreeOrbitType`, `BurnsideRing.relativeSubmodule`,
  `BurnsideRing.relativeBasis`, `TauCeti.IsRightFreeFDRep`, `TauCeti.relativeRepSubmodule`,
  `BurnsideRing.relativeToRepRing`, `BurnsideRing.relativeBrauerRelations`: relative Burnside
  and representation modules $B(G, H)$, $R(G, H)$, the restricted map $f_{G, H}$, and the
  relative Brauer relations $K(G, H)$.
- `BurnsideRing.elementaryAbelianRelation`,
  `BurnsideRing.elementaryAbelianRelation_mem_brauerRelations`,
  `BurnsideRing.RelativeBrauerConjecture`: the primitive relation
  $\Theta_P = 1 - \sum_C C + p P$ on $C_p \times C_p$ and the relative Brauer relation
  conjecture for finite $p$-groups.
-/

@[expose] public section
open CategoryTheory MonoidalCategory
open PaperLib.BurnsideRing (toRepRing toRepRing_ofMulAction
  repRingCharacter_burnsideToRepRing_apply burnsideToRepRing_injective_of_isCyclic)
open scoped MonoidAlgebra Pointwise BurnsideRing
namespace BurnsideRing
section BrauerRelations
variable (Γ : Type*) [Group Γ] [Finite Γ]
/-- The $\mathbb{Z}$-submodule $K(\Gamma) = \ker(f_\Gamma : B(\Gamma) \to+* R_{\mathbb{Q}}(\Gamma))$
of Brauer relations of a finite group $\Gamma$. -/
noncomputable def brauerRelations : Submodule ℤ (BurnsideRing Γ) :=
  LinearMap.ker (toRepRing ℚ Γ).toIntLinearMap

/-- Definitional unfolding of `BurnsideRing.brauerRelations`. -/
lemma brauerRelations_def :
    brauerRelations Γ = LinearMap.ker (toRepRing ℚ Γ).toIntLinearMap := rfl
variable {Γ}
/-- An element $a \in B(\Gamma)$ is a Brauer relation if and only if its image in
$R_{\mathbb{Q}}(\Gamma)$ is zero. -/
@[simp, grind =]
lemma mem_brauerRelations_iff {a : BurnsideRing Γ} :
    a ∈ brauerRelations Γ ↔ toRepRing ℚ Γ a = 0 := Iff.rfl

/-- An element $a \in B(\Gamma)$ is a Brauer relation if and only if its mark vanishes on every
cyclic subgroup $\langle g \rangle \le \Gamma$. -/
theorem mem_brauerRelations_iff_mark_zpowers {a : BurnsideRing Γ} :
    a ∈ brauerRelations Γ ↔ ∀ g : Γ, mark (OrbitType.mk (Subgroup.zpowers g)) a = 0 := by
  rw [mem_brauerRelations_iff]
  refine ⟨fun h g ↦ ?_, fun h ↦ ?_⟩
  · have hc := congrFun (congrArg (TauCeti.repRingCharacter ℚ Γ) h) g
    rw [repRingCharacter_burnsideToRepRing_apply, markRingHom_apply, map_zero,
      Pi.zero_apply] at hc
    exact Int.cast_eq_zero.mp hc
  · apply TauCeti.repRingCharacter_injective
    ext g
    rw [repRingCharacter_burnsideToRepRing_apply, markRingHom_apply, map_zero, Pi.zero_apply,
      h g, Int.cast_zero]

/-- For a finite cyclic group $\Gamma$, the submodule of Brauer relations $K(\Gamma)$ is trivial.
-/
theorem brauerRelations_eq_bot_of_isCyclic [IsCyclic Γ] :
    brauerRelations Γ = ⊥ := by
  ext a
  rw [mem_brauerRelations_iff, Submodule.mem_bot]
  exact ⟨fun h ↦ burnsideToRepRing_injective_of_isCyclic ℚ Γ (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

private lemma toRepRing_basis_mk (H : Subgroup Γ) :
    toRepRing ℚ Γ (basis (OrbitType.mk H)) = TauCeti.repRingInd ℚ H 1 := by
  apply TauCeti.repRingCharacter_injective
  ext g
  rw [repRingCharacter_burnsideToRepRing_apply, markRingHom_apply, mark_basis,
    ← Nat.cast_mul, ← MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard,
    TauCeti.SplitK0.one_def, TauCeti.repRingInd_of, TauCeti.repRingCharacter_of,
    TauCeti.character_indFDRep]
  have hunit : (𝟙_ (FDRep ℚ H)).ρ = Representation.trivial ℚ H ℚ :=
    MonoidHom.ext fun h ↦ FDRep.tensorUnit_ρ h
  rw [hunit, TauCeti.char_ind_trivial]
  congr 1
  have heq_fix : MulAction.fixedPointsSet (Subgroup.zpowers g) (Γ ⧸ H) ≃
      {q : Γ ⧸ H // g • q = q} :=
    Equiv.subtypeEquivRight fun q ↦ by
      rw [MulAction.mem_fixedPointsSet_iff]
      exact ⟨fun h ↦ h g (Subgroup.mem_zpowers g), fun h k hk ↦ by
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
        exact MulAction.mem_fixedBy_zpow h j⟩
  rw [Nat.card_congr heq_fix]

/-- **Rank of the Brauer relations**: for any finite group $\Gamma$, the $\mathbb{Z}$-rank of
$K(\Gamma)$ equals the number of non-cyclic orbit types $|\Phi_{\mathrm{noncyc}}(\Gamma)|$. -/
theorem finrank_brauerRelations :
    Module.finrank ℤ (brauerRelations Γ) = Nat.card (OrbitType.NonCyclicOrbitType Γ) := by
  classical
  let _ : Fintype (OrbitType Γ) := Fintype.ofFinite _
  let _ : Fintype (OrbitType.CyclicOrbitType Γ) := Fintype.ofFinite _
  let _ : Module.Finite ℤ (BurnsideRing Γ) :=
    Module.Finite.equiv (toFinsuppAddEquiv (G := Γ)).toIntLinearEquiv.symm
  let φ : BurnsideRing Γ →ₗ[ℤ] TauCeti.repRing ℚ Γ := (toRepRing ℚ Γ).toIntLinearMap
  have hrank_eq : Module.finrank ℤ (LinearMap.range φ) =
      Nat.card (OrbitType.CyclicOrbitType Γ) := by
    apply le_antisymm
    · rw [← finrank_repRing_rat Γ]
      exact Submodule.finrank_le (LinearMap.range φ)
    · rw [← Module.finrank_baseChange (R := ℚ) (S := ℤ) (M' := LinearMap.range φ),
        ← finrank_repRing_rat Γ,
        ← Module.finrank_baseChange (R := ℚ) (S := ℤ) (M' := TauCeti.repRing ℚ Γ)]
      have hsurj : Function.Surjective ((LinearMap.range φ).subtype.baseChange ℚ) := by
        rw [← LinearMap.range_eq_top, eq_top_iff,
          ← (artinCyclicBasis Γ).span_eq, Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        rw [artinCyclicBasis_apply, artinGenerator_def]
        have hmem : TauCeti.repRingInd ℚ c.1.out 1 ∈ LinearMap.range φ := by
          refine ⟨basis c.1, ?_⟩
          have hc : OrbitType.mk c.1.out = c.1 := OrbitType.mk_out c.1
          conv_lhs => rw [← hc]
          exact toRepRing_basis_mk c.1.out
        exact ⟨(1 : ℚ) ⊗ₜ[ℤ] ⟨TauCeti.repRingInd ℚ c.1.out 1, hmem⟩, rfl⟩
      exact LinearMap.finrank_le_finrank_of_surjective hsurj
  have hsum := LinearMap.finrank_range_add_finrank_ker φ
  have hburn : Module.finrank ℤ (BurnsideRing Γ) = Nat.card (OrbitType Γ) := by
    rw [LinearEquiv.finrank_eq (toFinsuppAddEquiv (G := Γ)).toIntLinearEquiv,
      Module.finrank_finsupp_self, Nat.card_eq_fintype_card]
  have hpart := OrbitType.card_cyclicOrbitType_add_nonCyclicOrbitType Γ
  change Module.finrank ℤ (LinearMap.range φ) + Module.finrank ℤ (brauerRelations Γ) =
    Module.finrank ℤ (BurnsideRing Γ) at hsum
  omega

end BrauerRelations

/-! ### Functorial Operations on Burnside Rings -/

section FunctorialOperations

variable {Γ : Type*} [Group Γ] [Finite Γ]

/-- Induction $\mathrm{Ind}_H^\Gamma : B(H) \to+ B(\Gamma)$ from a subgroup $H \le \Gamma$,
sending the orbit type $(K) \in \Phi(H)$ to $(K) \in \Phi(\Gamma)$. -/
noncomputable def ind (H : Subgroup Γ) : BurnsideRing H →+ BurnsideRing Γ :=
  (Finsupp.linearCombination ℤ fun o : OrbitType H ↦
    basis (OrbitType.mk (o.out.map H.subtype))).toAddMonoidHom.comp
    (toFinsuppAddEquiv (G := H)).toAddMonoidHom

/-- Definitional unfolding of `BurnsideRing.ind` on a basis generator. -/
lemma ind_def (H : Subgroup Γ) (o : OrbitType H) :
    ind H (basis o) = basis (OrbitType.mk (o.out.map H.subtype)) := by
  simp [ind, toFinsupp_basis]

/-- Induction on `OrbitType.mk K` ($K \le H$) yields `OrbitType.mk (K.map H.subtype)`. -/
@[simp, grind =]
theorem ind_basis_mk (H : Subgroup Γ) (K : Subgroup H) :
    ind H (basis (OrbitType.mk K)) = basis (OrbitType.mk (K.map H.subtype)) := by
  rw [ind_def]
  apply congrArg basis
  rcases Subgroup.isConjugate_iff.mp
    (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk K))) with ⟨h, hh⟩
  refine OrbitType.mk_eq_mk_iff.mpr (Subgroup.isConjugate_iff.mpr ⟨(h : Γ), ?_⟩)
  ext x
  simp only [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map, Subgroup.coe_subtype,
    MulAut.smul_def, MulAut.conj_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
    have hmem : h * k * h⁻¹ ∈ K := by
      rw [← hh, Subgroup.mem_smul_pointwise_iff_exists]
      exact ⟨k, hk, rfl⟩
    exact ⟨h * k * h⁻¹, hmem, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    have hmem : k ∈ MulAut.conj h • (OrbitType.mk K).out := by rwa [hh]
    rw [Subgroup.mem_smul_pointwise_iff_exists] at hmem
    rcases hmem with ⟨k₀, hk₀, hkeq⟩
    exact ⟨(k₀ : Γ), ⟨k₀, hk₀, rfl⟩, congrArg Subtype.val hkeq⟩

/-- Naturality of `BurnsideRing.ind` with `TauCeti.repRingInd` under `BurnsideRing.toRepRing`. -/
theorem toRepRing_ind (H : Subgroup Γ) (a : BurnsideRing H) :
    toRepRing ℚ Γ (ind H a) = TauCeti.repRingInd ℚ H (toRepRing ℚ H a) := by
  rw [← sum_coeff_smul_basis a]
  simp_rw [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun (o : OrbitType H) _ ↦ ?_
  congr 1
  induction o using OrbitType.ind with | h K =>
    rw [ind_basis_mk, toRepRing_basis_mk, toRepRing_basis_mk, TauCeti.repRingInd_map_subtype]
    exact congrArg _ (map_one _).symm

/-- Induction preserves Brauer relations: if $a \in K(H)$, then
$\mathrm{Ind}_H^\Gamma(a) \in K(\Gamma)$. -/
theorem ind_mem_brauerRelations (H : Subgroup Γ) {a : BurnsideRing H}
    (ha : a ∈ brauerRelations H) :
    ind H a ∈ brauerRelations Γ := by
  rw [mem_brauerRelations_iff] at ha ⊢
  rw [toRepRing_ind, ha, map_zero]

/-- Restriction $\mathrm{Res}_H^\Gamma : B(\Gamma) \to+ B(H)$ along a subgroup $H \le \Gamma$,
sending each basis element $(M)$ to the Burnside class of $\Gamma / M$ restricted to $H$. -/
noncomputable def res (H : Subgroup Γ) : BurnsideRing Γ →+ BurnsideRing H :=
  (Finsupp.linearCombination ℤ fun o : OrbitType Γ ↦
    let _ : MulAction H (Γ ⧸ o.out) := MulAction.compHom (Γ ⧸ o.out) H.subtype
    ofMulAction (G := H) (Γ ⧸ o.out)).toAddMonoidHom.comp
    (toFinsuppAddEquiv (G := Γ)).toAddMonoidHom

/-- Definitional unfolding of `BurnsideRing.res` on a basis generator. -/
lemma res_def (H : Subgroup Γ) (o : OrbitType Γ) :
    res H (basis o) =
      let _ : MulAction H (Γ ⧸ o.out) := MulAction.compHom (Γ ⧸ o.out) H.subtype
      ofMulAction (G := H) (Γ ⧸ o.out) := by
  simp [res, toFinsupp_basis]

/-- Evaluating `BurnsideRing.res` on a basis generator `OrbitType.mk M`. -/
theorem res_basis_mk (H M : Subgroup Γ) :
    res H (basis (OrbitType.mk M)) =
      let _ : MulAction H (Γ ⧸ M) := MulAction.compHom (Γ ⧸ M) H.subtype
      ofMulAction (G := H) (Γ ⧸ M) := by
  rw [res_def]
  rcases Subgroup.isConjugate_iff.mp
    (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk M))) with ⟨g, hg⟩
  let _ : MulAction H (Γ ⧸ (OrbitType.mk M).out) :=
    MulAction.compHom (Γ ⧸ (OrbitType.mk M).out) H.subtype
  let _ : MulAction H (Γ ⧸ M) := MulAction.compHom (Γ ⧸ M) H.subtype
  let e : (Γ ⧸ (OrbitType.mk M).out) ≃ (Γ ⧸ M) :=
    { toFun := fun q ↦ Quotient.liftOn' q
        (fun x : Γ ↦ (QuotientGroup.mk (x * g⁻¹) : Γ ⧸ M))
        fun a b hab ↦ QuotientGroup.eq.mpr <| by
          have hab' : a⁻¹ * b ∈ (OrbitType.mk M).out := QuotientGroup.leftRel_apply.mp hab
          have hconj : g * (a⁻¹ * b) * g⁻¹ ∈ M := by
            rw [← hg, Subgroup.mem_smul_pointwise_iff_exists]
            exact ⟨a⁻¹ * b, hab', rfl⟩
          have heq : (a * g⁻¹)⁻¹ * (b * g⁻¹) = g * (a⁻¹ * b) * g⁻¹ := by group
          rwa [heq]
      invFun := fun q ↦ Quotient.liftOn' q
        (fun y : Γ ↦ (QuotientGroup.mk (y * g) : Γ ⧸ (OrbitType.mk M).out))
        fun a b hab ↦ QuotientGroup.eq.mpr <| by
          have hab' : a⁻¹ * b ∈ M := QuotientGroup.leftRel_apply.mp hab
          have hconj : g⁻¹ * (a⁻¹ * b) * g ∈ (OrbitType.mk M).out := by
            rw [← hg, Subgroup.mem_smul_pointwise_iff_exists] at hab'
            rcases hab' with ⟨z, hz, hzeq⟩
            have hz' : z = g⁻¹ * (a⁻¹ * b) * g := by
              have : g * z * g⁻¹ = a⁻¹ * b := hzeq
              calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
                _ = g⁻¹ * (a⁻¹ * b) * g := by rw [this]
            rwa [← hz']
          have heq : (a * g)⁻¹ * (b * g) = g⁻¹ * (a⁻¹ * b) * g := by group
          rwa [heq]
      left_inv := fun q ↦ Quotient.inductionOn' q fun a ↦ by
        change (QuotientGroup.mk (a * g⁻¹ * g) : Γ ⧸ (OrbitType.mk M).out) = QuotientGroup.mk a
        rw [mul_assoc, inv_mul_cancel, mul_one]
      right_inv := fun q ↦ Quotient.inductionOn' q fun b ↦ by
        change (QuotientGroup.mk (b * g * g⁻¹) : Γ ⧸ M) = QuotientGroup.mk b
        rw [mul_assoc, mul_inv_cancel, mul_one] }
  refine ofMulAction_congr e fun h q ↦ Quotient.inductionOn' q fun a ↦ ?_
  change (QuotientGroup.mk (((h : Γ) * a) * g⁻¹) : Γ ⧸ M) =
    (QuotientGroup.mk ((h : Γ) * (a * g⁻¹)) : Γ ⧸ M)
  rw [mul_assoc]

/-- Naturality of `BurnsideRing.res` with `TauCeti.repRingRes` under `BurnsideRing.toRepRing`. -/
theorem toRepRing_res (H : Subgroup Γ) (a : BurnsideRing Γ) :
    toRepRing ℚ H (res H a) = TauCeti.repRingRes ℚ H.subtype (toRepRing ℚ Γ a) := by
  apply TauCeti.repRingCharacter_injective
  ext h
  rw [repRingCharacter_burnsideToRepRing_apply, TauCeti.repRingCharacter_repRingRes,
    Function.comp_apply, repRingCharacter_burnsideToRepRing_apply]
  congr 1
  rw [← sum_coeff_smul_basis a, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [map_zsmul, map_zsmul, map_zsmul]
  congr 1
  induction o using OrbitType.ind with | h M =>
    rw [res_basis_mk]
    let _ : MulAction H (Γ ⧸ M) := MulAction.compHom (Γ ⧸ M) H.subtype
    rw [markRingHom_apply, markRingHom_apply, mark_ofMulAction_eq_mulAction_mark, mark_basis,
      ← Nat.cast_mul, ← MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard]
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ ?_)
    rw [MulAction.mem_fixedPoints, MulAction.mem_fixedPointsSet_iff]
    refine ⟨fun hq x hx ↦ ?_, fun hq ⟨x, hx⟩ ↦ ?_⟩
    · rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
      exact hq ⟨h ^ k, Subgroup.zpow_mem_zpowers h k⟩
    · rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
      exact hq (H.subtype h ^ k) (Subgroup.zpow_mem_zpowers (H.subtype h) k)

/-- Restriction preserves Brauer relations: if $a \in K(\Gamma)$, then
$\mathrm{Res}_H^\Gamma(a) \in K(H)$. -/
theorem res_mem_brauerRelations (H : Subgroup Γ) {a : BurnsideRing Γ}
    (ha : a ∈ brauerRelations Γ) :
    res H a ∈ brauerRelations H := by
  rw [mem_brauerRelations_iff] at ha ⊢
  rw [toRepRing_res, ha, map_zero]

/-- Inflation $\mathrm{Inf}_{\Gamma/N}^\Gamma : B(\Gamma / N) \to+ B(\Gamma)$ along a normal
subgroup $N \trianglelefteq \Gamma$, sending $(Q) \in \Phi(\Gamma / N)$ to $(\pi^{-1}(Q))$. -/
noncomputable def inf (N : Subgroup Γ) [N.Normal] :
    BurnsideRing (Γ ⧸ N) →+ BurnsideRing Γ :=
  (Finsupp.linearCombination ℤ fun o : OrbitType (Γ ⧸ N) ↦
    basis (OrbitType.mk (o.out.comap (QuotientGroup.mk' N)))).toAddMonoidHom.comp
    (toFinsuppAddEquiv (G := Γ ⧸ N)).toAddMonoidHom

/-- Definitional unfolding of `BurnsideRing.inf` on a basis generator. -/
lemma inf_def (N : Subgroup Γ) [N.Normal] (o : OrbitType (Γ ⧸ N)) :
    inf N (basis o) = basis (OrbitType.mk (o.out.comap (QuotientGroup.mk' N))) := by
  simp [inf, toFinsupp_basis]

/-- Inflation on a basis element `OrbitType.mk Q` ($Q \le \Gamma/N$) yields
`OrbitType.mk (Q.comap (QuotientGroup.mk' N))`. -/
@[simp, grind =]
theorem inf_basis_comap (N : Subgroup Γ) [N.Normal] (Q : Subgroup (Γ ⧸ N)) :
    inf N (basis (OrbitType.mk Q)) = basis (OrbitType.mk (Q.comap (QuotientGroup.mk' N))) := by
  rw [inf_def]
  apply congrArg basis
  rcases Subgroup.isConjugate_iff.mp
    (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk Q))) with ⟨q, hq⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine OrbitType.mk_eq_mk_iff.mpr (Subgroup.isConjugate_iff.mpr ⟨g, ?_⟩)
  have hq' : MulAut.conj (QuotientGroup.mk' N g) • (OrbitType.mk Q).out = Q := hq
  ext x
  simp only [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_comap, QuotientGroup.mk'_apply,
    MulAut.smul_def, MulAut.conj_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    have hmem : QuotientGroup.mk' N g * (y : Γ ⧸ N) * (QuotientGroup.mk' N g)⁻¹ ∈ Q := by
      rw [← hq', Subgroup.mem_smul_pointwise_iff_exists]
      exact ⟨(y : Γ ⧸ N), hy, rfl⟩
    exact hmem
  · intro hx
    rw [← hq', Subgroup.mem_smul_pointwise_iff_exists] at hx
    rcases hx with ⟨z, hz, hzeq⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
    have hzeq' : QuotientGroup.mk' N g * QuotientGroup.mk' N y * (QuotientGroup.mk' N g)⁻¹ =
        QuotientGroup.mk' N x := hzeq
    have hy : g⁻¹ * x * g ∈ (OrbitType.mk Q).out.comap (QuotientGroup.mk' N) := by
      rw [Subgroup.mem_comap]
      have heq : QuotientGroup.mk' N (g⁻¹ * x * g) = QuotientGroup.mk' N y := by
        calc QuotientGroup.mk' N (g⁻¹ * x * g)
            = (QuotientGroup.mk' N g)⁻¹ * QuotientGroup.mk' N x * QuotientGroup.mk' N g := by
                simp [map_mul, map_inv]
          _ = (QuotientGroup.mk' N g)⁻¹ *
                (QuotientGroup.mk' N g * QuotientGroup.mk' N y * (QuotientGroup.mk' N g)⁻¹) *
                QuotientGroup.mk' N g := by rw [← hzeq']
          _ = QuotientGroup.mk' N y := by group
      rw [heq]; exact hz
    exact ⟨g⁻¹ * x * g, hy, by group⟩

/-- Naturality of `BurnsideRing.inf` with `TauCeti.repRingRes` under `BurnsideRing.toRepRing`. -/
theorem toRepRing_inf (N : Subgroup Γ) [N.Normal] (a : BurnsideRing (Γ ⧸ N)) :
    toRepRing ℚ Γ (inf N a) =
      TauCeti.repRingRes ℚ (QuotientGroup.mk' N) (toRepRing ℚ (Γ ⧸ N) a) := by
  apply TauCeti.repRingCharacter_injective
  ext g
  rw [repRingCharacter_burnsideToRepRing_apply, TauCeti.repRingCharacter_repRingRes,
    Function.comp_apply, repRingCharacter_burnsideToRepRing_apply]
  congr 1
  rw [← sum_coeff_smul_basis a, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [map_zsmul, map_zsmul, map_zsmul]
  congr 1
  induction o using OrbitType.ind with | h Q =>
    rw [inf_basis_comap, markRingHom_apply, markRingHom_apply, mark_basis, mark_basis,
      ← Nat.cast_mul, ← Nat.cast_mul,
      ← MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard,
      ← MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard]
    let invAux : (Γ ⧸ N) → (Γ ⧸ Q.comap (QuotientGroup.mk' N)) := fun q ↦
      Quotient.liftOn' q (fun x : Γ ↦ (QuotientGroup.mk x : Γ ⧸ Q.comap (QuotientGroup.mk' N)))
        fun a b hab ↦ QuotientGroup.eq.mpr <| by
          have hab' : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.mp hab
          change a⁻¹ * b ∈ Q.comap (QuotientGroup.mk' N)
          rw [Subgroup.mem_comap, QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff (a⁻¹ * b)).mpr hab']
          exact Q.one_mem
    let e : (Γ ⧸ Q.comap (QuotientGroup.mk' N)) ≃ ((Γ ⧸ N) ⧸ Q) :=
      { toFun := fun q ↦ Quotient.liftOn' q
          (fun x : Γ ↦ (QuotientGroup.mk (QuotientGroup.mk x) : (Γ ⧸ N) ⧸ Q))
          fun a b hab ↦ QuotientGroup.eq.mpr
            (Subgroup.mem_comap.mp (QuotientGroup.leftRel_apply.mp hab))
        invFun := fun q ↦ Quotient.liftOn' q invAux
          fun q₁ q₂ ↦ Quotient.inductionOn' q₁ fun a ↦ Quotient.inductionOn' q₂ fun b hq ↦
            QuotientGroup.eq.mpr (Subgroup.mem_comap.mpr (QuotientGroup.leftRel_apply.mp hq))
        left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
        right_inv := fun q ↦ Quotient.inductionOn' q fun q' ↦
          Quotient.inductionOn' q' fun _ ↦ rfl }
    have heq_fix :
        MulAction.fixedPointsSet (Subgroup.zpowers g) (Γ ⧸ Q.comap (QuotientGroup.mk' N)) ≃
        MulAction.fixedPointsSet (Subgroup.zpowers (QuotientGroup.mk' N g)) ((Γ ⧸ N) ⧸ Q) :=
      Equiv.subtypeEquiv e fun q ↦ Quotient.inductionOn' q fun x ↦ by
        rw [MulAction.mem_fixedPointsSet_iff, MulAction.mem_fixedPointsSet_iff]
        refine ⟨fun hq y hy ↦ ?_, fun hq y hy ↦ ?_⟩
        · rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
          exact congrArg e (hq (g ^ k) (Subgroup.zpow_mem_zpowers g k))
        · rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
          exact e.injective
            (hq (QuotientGroup.mk' N g ^ k) (Subgroup.zpow_mem_zpowers (QuotientGroup.mk' N g) k))
    rw [Nat.card_congr heq_fix]

/-- Inflation preserves Brauer relations: if $a \in K(\Gamma / N)$, then
$\mathrm{Inf}_{\Gamma/N}^\Gamma(a) \in K(\Gamma)$. -/
theorem inf_mem_brauerRelations (N : Subgroup Γ) [N.Normal] {a : BurnsideRing (Γ ⧸ N)}
    (ha : a ∈ brauerRelations (Γ ⧸ N)) :
    inf N a ∈ brauerRelations Γ := by
  rw [mem_brauerRelations_iff] at ha ⊢
  rw [toRepRing_inf, ha, map_zero]

/-- Deflation $\mathrm{Def}_{\Gamma/N}^\Gamma : B(\Gamma) \to+ B(\Gamma / N)$ along a normal
subgroup $N \trianglelefteq \Gamma$, sending $(M) \in \Phi(\Gamma)$ to $(M N / N)$. -/
noncomputable def deflate (N : Subgroup Γ) [N.Normal] :
    BurnsideRing Γ →+ BurnsideRing (Γ ⧸ N) :=
  (Finsupp.linearCombination ℤ fun o : OrbitType Γ ↦
    basis (OrbitType.mk (o.out.map (QuotientGroup.mk' N)))).toAddMonoidHom.comp
    (toFinsuppAddEquiv (G := Γ)).toAddMonoidHom

/-- Definitional unfolding of `BurnsideRing.deflate` on a basis generator. -/
lemma deflate_def (N : Subgroup Γ) [N.Normal] (o : OrbitType Γ) :
    deflate N (basis o) = basis (OrbitType.mk (o.out.map (QuotientGroup.mk' N))) := by
  simp [deflate, toFinsupp_basis]

/-- Deflation on a basis element `OrbitType.mk M` yields
`OrbitType.mk (M.map (QuotientGroup.mk' N))`. -/
@[simp, grind =]
theorem deflate_basis_mk (N : Subgroup Γ) [N.Normal] (M : Subgroup Γ) :
    deflate N (basis (OrbitType.mk M)) =
      basis (OrbitType.mk (M.map (QuotientGroup.mk' N))) := by
  rw [deflate_def]
  apply congrArg basis
  rcases Subgroup.isConjugate_iff.mp
    (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk M))) with ⟨g, hg⟩
  refine OrbitType.mk_eq_mk_iff.mpr (Subgroup.isConjugate_iff.mpr ⟨QuotientGroup.mk g, ?_⟩)
  ext q
  simp only [Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map, QuotientGroup.mk'_apply,
    MulAut.smul_def, MulAut.conj_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    have hmem : g * m * g⁻¹ ∈ M := by
      rw [← hg, Subgroup.mem_smul_pointwise_iff_exists]
      exact ⟨m, hm, rfl⟩
    exact ⟨g * m * g⁻¹, hmem, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    have hmem : m ∈ MulAut.conj g • (OrbitType.mk M).out := by rwa [hg]
    rw [Subgroup.mem_smul_pointwise_iff_exists] at hmem
    rcases hmem with ⟨m₀, hm₀, hmeq⟩
    exact ⟨QuotientGroup.mk m₀, ⟨m₀, hm₀, rfl⟩, congrArg QuotientGroup.mk hmeq⟩

/-- Deflation preserves Brauer relations: if $a \in K(\Gamma)$, then
$\mathrm{Def}_{\Gamma/N}^\Gamma(a) \in K(\Gamma / N)$. -/
theorem deflate_mem_brauerRelations (N : Subgroup Γ) [N.Normal] {a : BurnsideRing Γ}
    (ha : a ∈ brauerRelations Γ) :
    deflate N a ∈ brauerRelations (Γ ⧸ N) := by
  classical
  rw [mem_brauerRelations_iff_mark_zpowers]
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  let _ : Fintype N := Fintype.ofFinite N
  have hsum : ∑ n : N, mark (OrbitType.mk (Subgroup.zpowers (g * n.1))) a = 0 :=
    Finset.sum_eq_zero fun n _ ↦ (mem_brauerRelations_iff_mark_zpowers.mp ha) (g * n.1)
  suffices hrel :
      (Nat.card N : ℤ) * mark (OrbitType.mk (Subgroup.zpowers (QuotientGroup.mk g))) (deflate N a) =
        ∑ n : N, mark (OrbitType.mk (Subgroup.zpowers (g * n.1))) a by
    rw [hsum, mul_eq_zero] at hrel
    exact hrel.resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  conv_lhs => rw [← sum_coeff_smul_basis a, map_sum, map_sum, Finset.mul_sum]
  conv_rhs => rw [← sum_coeff_smul_basis a]
  simp_rw [map_sum, map_zsmul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  conv_rhs => rw [← Finset.mul_sum]
  rw [← mul_assoc, mul_comm (Nat.card N : ℤ) (a.coeff o), mul_assoc]
  congr 1
  induction o using OrbitType.ind with | h M =>
    rw [deflate_basis_mk]; simp_rw [mark_basis]; norm_cast
    rw [← MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard]
    simp_rw [← MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard]
    let Q := M.map (QuotientGroup.mk' N)
    let π : (Γ ⧸ M) → ((Γ ⧸ N) ⧸ Q) := fun q ↦
      Quotient.liftOn' q (fun y : Γ ↦ (QuotientGroup.mk (QuotientGroup.mk y) : (Γ ⧸ N) ⧸ Q))
        fun a b hab ↦ (@QuotientGroup.eq (Γ ⧸ N) _ Q _ _).mpr <|
          Subgroup.mem_map_of_mem (QuotientGroup.mk' N)
            ((@QuotientGroup.leftRel_apply Γ _ M a b).mp hab)
    let FixQ :=
      MulAction.fixedPointsSet (Subgroup.zpowers (QuotientGroup.mk g : Γ ⧸ N)) ((Γ ⧸ N) ⧸ Q)
    let : Fintype FixQ := Fintype.ofFinite FixQ
    let U := {q : N × (Γ ⧸ M) // (g * q.1.1) • q.2 = q.2}
    have hU_rhs : Nat.card U =
        ∑ n : N, Nat.card (MulAction.fixedPointsSet (Subgroup.zpowers (g * n.1)) (Γ ⧸ M)) := by
      rw [← Nat.card_sigma]
      refine Nat.card_congr
        { toFun := fun ⟨⟨n, x⟩, hx⟩ ↦ ⟨n, ⟨x, by
            rw [MulAction.mem_fixedPointsSet_iff]
            intro z hz
            rcases Subgroup.mem_zpowers_iff.mp hz with ⟨k, rfl⟩
            exact MulAction.mem_fixedBy_zpow hx k⟩⟩
          invFun := fun ⟨n, ⟨x, hx⟩⟩ ↦ ⟨⟨n, x⟩,
            (MulAction.mem_fixedPointsSet_iff.mp hx) (g * n.1) (Subgroup.mem_zpowers _)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hproj_mem : ∀ u : U, π u.1.2 ∈ FixQ := by
      rintro ⟨⟨n, x⟩, hx⟩
      rw [MulAction.mem_fixedPointsSet_iff]
      intro z hz
      rcases Subgroup.mem_zpowers_iff.mp hz with ⟨k, rfl⟩
      refine MulAction.mem_fixedBy_zpow (g := QuotientGroup.mk g) ?_ k
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
      have hm : y⁻¹ * (g * n.1) * y ∈ M := by
        simpa [mul_assoc] using QuotientGroup.eq.mp (by simpa [mul_assoc] using hx.symm)
      have hn : (QuotientGroup.mk (n.1 : Γ) : Γ ⧸ N) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr n.2
      refine QuotientGroup.eq.mpr ?_
      have hq : (QuotientGroup.mk (y⁻¹ * (g * n.1) * y) : Γ ⧸ N) ∈ Q :=
        Subgroup.mem_map.mpr ⟨_, hm, rfl⟩
      have hqeq : (QuotientGroup.mk (y⁻¹ * (g * n.1) * y) : Γ ⧸ N) =
          (QuotientGroup.mk y : Γ ⧸ N)⁻¹ * ((QuotientGroup.mk g : Γ ⧸ N) *
            (QuotientGroup.mk y : Γ ⧸ N)) := by
        change (QuotientGroup.mk y : Γ ⧸ N)⁻¹ * ((QuotientGroup.mk g : Γ ⧸ N) *
          (QuotientGroup.mk (n.1 : Γ) : Γ ⧸ N)) * (QuotientGroup.mk y : Γ ⧸ N) = _
        rw [hn, mul_one, mul_assoc]
      rw [hqeq] at hq
      simpa [mul_assoc] using Q.inv_mem hq
    have hfiber : ∀ p : FixQ, Nat.card {u : U // π u.1.2 = p.1} = Nat.card N := by
      rintro ⟨p, hp⟩
      obtain ⟨q₀, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₀
      have hfix : (QuotientGroup.mk (y⁻¹ * g * y) : Γ ⧸ N) ∈ Q := by
        have h1 : (QuotientGroup.mk y : Γ ⧸ N)⁻¹ * ((QuotientGroup.mk g : Γ ⧸ N) *
            (QuotientGroup.mk y : Γ ⧸ N)) ∈ Q :=
          QuotientGroup.eq.mp ((MulAction.mem_fixedPointsSet_iff.mp hp) (QuotientGroup.mk g)
            (Subgroup.mem_zpowers _)).symm
        simpa [← map_inv, ← map_mul, mul_assoc] using h1
      rcases Subgroup.mem_map.mp hfix with ⟨m₀, hm₀, hm₀eq⟩
      have hn₀ : y⁻¹ * g * y * m₀⁻¹ ∈ N := by
        rw [← QuotientGroup.eq_one_iff]
        change (QuotientGroup.mk (y⁻¹ * g * y) : Γ ⧸ N) * (QuotientGroup.mk m₀ : Γ ⧸ N)⁻¹ = 1
        rw [show (QuotientGroup.mk m₀ : Γ ⧸ N) = QuotientGroup.mk' N m₀ from rfl, hm₀eq,
          mul_inv_cancel]
      let K := M.subgroupOf N
      let Fib := {u : U // π u.1.2 = (QuotientGroup.mk (QuotientGroup.mk y) : (Γ ⧸ N) ⧸ Q)}
      let : Fintype Fib := Fintype.ofFinite Fib
      let Φ : N × K → Fib := fun ⟨u, k⟩ ↦
        have hn : g⁻¹ * u.1 * y * m₀ * (k : Γ) * y⁻¹ * u.1⁻¹ ∈ N := by
          have h1 : g⁻¹ * u.1 * g ∈ N := ‹N.Normal›.conj_mem' u.1 u.2 g
          have h2 : y * (m₀⁻¹ * (y⁻¹ * g * y * m₀⁻¹) * m₀)⁻¹ * y⁻¹ ∈ N :=
            ‹N.Normal›.conj_mem _ (N.inv_mem (‹N.Normal›.conj_mem' _ hn₀ m₀)) y
          have h3 : y * (k : Γ) * y⁻¹ ∈ N := ‹N.Normal›.conj_mem (k : Γ) k.1.2 y
          have hid : g⁻¹ * u.1 * y * m₀ * (k : Γ) * y⁻¹ * u.1⁻¹ =
              (g⁻¹ * u.1 * g) * (y * (m₀⁻¹ * (y⁻¹ * g * y * m₀⁻¹) * m₀)⁻¹ * y⁻¹) *
                (y * (k : Γ) * y⁻¹) * u.1⁻¹ := by group
          rw [hid]; exact N.mul_mem (N.mul_mem (N.mul_mem h1 h2) h3) (N.inv_mem u.2)
        ⟨⟨⟨⟨g⁻¹ * u.1 * y * m₀ * (k : Γ) * y⁻¹ * u.1⁻¹, hn⟩, (QuotientGroup.mk (u.1 * y) : Γ ⧸ M)⟩,
          by
            simpa using QuotientGroup.eq.mpr (by
              have heq : (g * (g⁻¹ * u.1 * y * m₀ * (k : Γ) * y⁻¹ * u.1⁻¹) *
                  ((u.1 : Γ) * y))⁻¹ * ((u.1 : Γ) * y) = (k : Γ)⁻¹ * m₀⁻¹ := by group
              rw [heq]; exact M.mul_mem (M.inv_mem k.2) (M.inv_mem hm₀))⟩,
          QuotientGroup.eq.mpr (by
            have hu : (QuotientGroup.mk' N (u.1 : Γ)) = 1 :=
              (QuotientGroup.eq_one_iff _).mpr u.2
            have heq : (QuotientGroup.mk' N (u.1 * y))⁻¹ * QuotientGroup.mk' N y = 1 := by
              rw [map_mul, hu, one_mul, inv_mul_cancel]
            change (QuotientGroup.mk' N (u.1 * y))⁻¹ * QuotientGroup.mk' N y ∈ Q
            rw [heq]; exact Q.one_mem)⟩
      have hΦ_fiber : ∀ z : Fib, Nat.card {pair : N × K // Φ pair = z} = Nat.card K := by
        rintro ⟨⟨⟨n, x⟩, hx⟩, hπ⟩
        obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
        have hw_mem : (QuotientGroup.mk (y⁻¹ * w) : Γ ⧸ N) ∈ Q := by
          simpa using Q.inv_mem (QuotientGroup.eq.mp hπ)
        rcases Subgroup.mem_map.mp hw_mem with ⟨m₁, hm₁, hm₁eq⟩
        have hu_base : m₁⁻¹ * y⁻¹ * w ∈ N := by
          rw [← QuotientGroup.eq_one_iff]
          change QuotientGroup.mk' N (m₁⁻¹ * y⁻¹ * w) = 1
          rw [map_mul, map_mul, map_inv, map_inv, hm₁eq]
          change ((QuotientGroup.mk y : Γ ⧸ N)⁻¹ * (QuotientGroup.mk w : Γ ⧸ N))⁻¹ *
            (QuotientGroup.mk y : Γ ⧸ N)⁻¹ * (QuotientGroup.mk w : Γ ⧸ N) = 1
          group
        let u₀ : N := ⟨y * m₁ * (m₁⁻¹ * y⁻¹ * w) * m₁⁻¹ * y⁻¹, by
          convert ‹N.Normal›.conj_mem _ (‹N.Normal›.conj_mem _ hu_base m₁) y using 1; group⟩
        refine Nat.card_congr
          { toFun := fun ⟨⟨u, _⟩, hu⟩ ↦ by
              have hcos : (QuotientGroup.mk (u.1 * y) : Γ ⧸ M) = QuotientGroup.mk w :=
                congrArg (fun a : Fib ↦ a.1.1.2) hu
              have hm : (u.1 * y)⁻¹ * w ∈ M := QuotientGroup.eq.mp hcos
              have hkM : m₁ * ((u.1 * y)⁻¹ * w)⁻¹ ∈ M := M.mul_mem hm₁ (M.inv_mem hm)
              have hkN : m₁ * ((u.1 * y)⁻¹ * w)⁻¹ ∈ N := by
                have heq : m₁ * ((u.1 * y)⁻¹ * w)⁻¹ = y⁻¹ * (u₀.1⁻¹ * u.1) * y := by
                  change m₁ * ((u.1 * y)⁻¹ * w)⁻¹ =
                    y⁻¹ * ((y * m₁ * (m₁⁻¹ * y⁻¹ * w) * m₁⁻¹ * y⁻¹)⁻¹ * u.1) * y; group
                rw [heq]; exact ‹N.Normal›.conj_mem' _ (N.mul_mem (N.inv_mem u₀.2) u.2) y
              exact ⟨⟨m₁ * ((u.1 * y)⁻¹ * w)⁻¹, hkN⟩, hkM⟩
            invFun := fun k : K ↦
              let u : N := ⟨u₀.1 * (y * (k : Γ) * y⁻¹),
                N.mul_mem u₀.2 (‹N.Normal›.conj_mem (k : Γ) k.1.2 y)⟩
              have hk'M : m₀⁻¹ * (y⁻¹ * u.1⁻¹ * g * n.1 * u.1 * y) ∈ M := by
                refine M.mul_mem (M.inv_mem hm₀) ?_
                have hxw : ((u.1 : Γ) * y)⁻¹ * (g * n.1 * (u.1 * y)) ∈ M := by
                  have hcos : (QuotientGroup.mk (u.1 * y) : Γ ⧸ M) = QuotientGroup.mk w := by
                    refine QuotientGroup.eq.mpr ?_
                    have heq : ((u.1 : Γ) * y)⁻¹ * w = (k : Γ)⁻¹ * m₁ := by
                      change (y * m₁ * (m₁⁻¹ * y⁻¹ * w) * m₁⁻¹ * y⁻¹ *
                        (y * (k : Γ) * y⁻¹) * y)⁻¹ * w = (k : Γ)⁻¹ * m₁; group
                    rw [heq]; exact M.mul_mem (M.inv_mem k.2) hm₁
                  have hwx : w⁻¹ * (g * n.1 * w) ∈ M := QuotientGroup.eq.mp (by simpa using hx.symm)
                  have hcos' : w⁻¹ * ((u.1 : Γ) * y) ∈ M := QuotientGroup.eq.mp hcos.symm
                  have hid : ((u.1 : Γ) * y)⁻¹ * (g * n.1 * (u.1 * y)) =
                      (w⁻¹ * ((u.1 : Γ) * y))⁻¹ * (w⁻¹ * (g * n.1 * w)) *
                        (w⁻¹ * ((u.1 : Γ) * y)) := by group
                  rw [hid]; exact M.mul_mem (M.mul_mem (M.inv_mem hcos') hwx) hcos'
                simpa [mul_inv_rev, mul_assoc] using hxw
              have hk'N : m₀⁻¹ * (y⁻¹ * u.1⁻¹ * g * n.1 * u.1 * y) ∈ N := by
                have h1 : m₀⁻¹ * y⁻¹ * g * y ∈ N := by
                  have hc : m₀⁻¹ * (y⁻¹ * g * y * m₀⁻¹) * m₀ ∈ N :=
                    ‹N.Normal›.conj_mem' _ hn₀ m₀
                  have heq0 : m₀⁻¹ * y⁻¹ * g * y = m₀⁻¹ * (y⁻¹ * g * y * m₀⁻¹) * m₀ := by group
                  rwa [heq0]
                have h2 : y⁻¹ * (g⁻¹ * u.1⁻¹ * g * n.1 * u.1) * y ∈ N :=
                  ‹N.Normal›.conj_mem' _
                    (N.mul_mem (N.mul_mem (‹N.Normal›.conj_mem' u.1⁻¹ (N.inv_mem u.2) g) n.2) u.2) y
                have heq : m₀⁻¹ * (y⁻¹ * u.1⁻¹ * g * n.1 * u.1 * y) =
                    (m₀⁻¹ * y⁻¹ * g * y) * (y⁻¹ * (g⁻¹ * u.1⁻¹ * g * n.1 * u.1) * y) := by group
                rw [heq]; exact N.mul_mem h1 h2
              ⟨(u, ⟨⟨m₀⁻¹ * (y⁻¹ * u.1⁻¹ * g * n.1 * u.1 * y), hk'N⟩, hk'M⟩),
                Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext (by
                  change g⁻¹ * u.1 * y * m₀ * (m₀⁻¹ * (y⁻¹ * u.1⁻¹ * g * n.1 * u.1 * y)) *
                    y⁻¹ * u.1⁻¹ = n.1; group)) (QuotientGroup.eq.mpr (by
                  have heq : ((u.1 : Γ) * y)⁻¹ * w = (k : Γ)⁻¹ * m₁ := by
                    change (y * m₁ * (m₁⁻¹ * y⁻¹ * w) * m₁⁻¹ * y⁻¹ *
                      (y * (k : Γ) * y⁻¹) * y)⁻¹ * w = (k : Γ)⁻¹ * m₁; group
                  rw [heq]; exact M.mul_mem (M.inv_mem k.2) hm₁))))⟩
            left_inv := fun ⟨⟨u, k'⟩, hu⟩ ↦ by
              have hcos : (QuotientGroup.mk (u.1 * y) : Γ ⧸ M) = QuotientGroup.mk w :=
                congrArg (fun a : Fib ↦ a.1.1.2) hu
              have hn_eq : g⁻¹ * u.1 * y * m₀ * (k' : Γ) * y⁻¹ * u.1⁻¹ = n.1 :=
                congrArg (fun a : Fib ↦ a.1.1.1.1) hu
              refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext (Subtype.ext ?_)))
              · change y * m₁ * (m₁⁻¹ * y⁻¹ * w) * m₁⁻¹ * y⁻¹ *
                  (y * (m₁ * ((u.1 * y)⁻¹ * w)⁻¹) * y⁻¹) = u.1; group
              · have hu_eq : y * m₁ * (m₁⁻¹ * y⁻¹ * w) * m₁⁻¹ * y⁻¹ *
                    (y * (m₁ * ((u.1 * y)⁻¹ * w)⁻¹) * y⁻¹) = u.1 := by group
                calc m₀⁻¹ * (y⁻¹ * (y * m₁ * (m₁⁻¹ * y⁻¹ * w) * m₁⁻¹ * y⁻¹ *
                      (y * (m₁ * ((u.1 * y)⁻¹ * w)⁻¹) * y⁻¹))⁻¹ * g * n.1 *
                      (y * m₁ * (m₁⁻¹ * y⁻¹ * w) * m₁⁻¹ * y⁻¹ *
                        (y * (m₁ * ((u.1 * y)⁻¹ * w)⁻¹) * y⁻¹)) * y)
                    = m₀⁻¹ * (y⁻¹ * u.1⁻¹ * g * n.1 * u.1 * y) := by rw [hu_eq]
                  _ = m₀⁻¹ * (y⁻¹ * u.1⁻¹ * g *
                        (g⁻¹ * u.1 * y * m₀ * (k' : Γ) * y⁻¹ * u.1⁻¹) * u.1 * y) := by rw [hn_eq]
                  _ = (k' : Γ) := by group
            right_inv := fun k : K ↦ Subtype.ext (Subtype.ext (by
              change m₁ * ((y * m₁ * (m₁⁻¹ * y⁻¹ * w) * m₁⁻¹ * y⁻¹ *
                (y * (k : Γ) * y⁻¹) * y)⁻¹ * w)⁻¹ = (k : Γ); group)) }
      have htot : Nat.card (N × K) = Nat.card Fib * Nat.card K := by
        rw [Nat.card_congr (Equiv.sigmaFiberEquiv Φ).symm, Nat.card_sigma]
        simp_rw [hΦ_fiber]
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      rw [Nat.card_prod] at htot
      exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos htot).symm
    rw [← hU_rhs,
      Nat.card_congr (Equiv.sigmaFiberEquiv (fun u : U ↦ (⟨π u.1.2, hproj_mem u⟩ : FixQ))).symm,
      Nat.card_sigma]
    simp only [Subtype.ext_iff, hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]

/-- Combined induction-inflation map
$\mathrm{Ind}_K^\Gamma \circ \mathrm{Inf}_{K/N}^K : B(K / N) \to+ B(\Gamma)$ attached to a
normal pair $N \trianglelefteq K \le \Gamma$. -/
noncomputable def induf (K : Subgroup Γ) (N : Subgroup K) [N.Normal] :
    BurnsideRing (K ⧸ N) →+ BurnsideRing Γ := (ind K).comp (inf N)

/-- Definitional unfolding of `BurnsideRing.induf`. -/
lemma induf_def (K : Subgroup Γ) (N : Subgroup K) [N.Normal] :
    induf K N = (ind K).comp (inf N) := rfl

/-- Evaluating `BurnsideRing.induf` on a basis element `OrbitType.mk Q` ($Q \le K/N$) produces
`OrbitType.mk ((Q.comap (QuotientGroup.mk' N)).map K.subtype)`. -/
@[simp, grind =]
theorem induf_basis_comap (K : Subgroup Γ) (N : Subgroup K) [N.Normal] (Q : Subgroup (K ⧸ N)) :
    induf K N (basis (OrbitType.mk Q)) =
      basis (OrbitType.mk ((Q.comap (QuotientGroup.mk' N)).map K.subtype)) := by
  rw [induf_def, AddMonoidHom.comp_apply, inf_basis_comap, ind_basis_mk]

/-- `BurnsideRing.induf` preserves Brauer relations: if $a \in K(K / N)$, then
$\mathrm{Ind}_K^\Gamma \mathrm{Inf}_{K/N}^K(a) \in K(\Gamma)$. -/
theorem induf_mem_brauerRelations (K : Subgroup Γ) (N : Subgroup K) [N.Normal]
    {a : BurnsideRing (K ⧸ N)} (ha : a ∈ brauerRelations (K ⧸ N)) :
    induf K N a ∈ brauerRelations Γ :=
  ind_mem_brauerRelations K (inf_mem_brauerRelations N ha)
end FunctorialOperations
end BurnsideRing
/-! ### Right-Free Subgroups and Graph Classification -/
namespace Subgroup

section RightFreeSubgroups

variable {G H : Type*} [Group G] [Group H]

/-- A subgroup $S \le G \times H$ is *right-free* if $S \cap (\{1\} \times H) = \{(1, 1)\}$,
equivalently if $1 \times H$ acts freely on $(G \times H) / S$. -/
@[mk_iff]
class IsRightFreeProd (S : Subgroup (G × H)) : Prop where
  /-- Triviality of the right factor slice $S \cap (\{1\} \times H)$. -/
  snd_eq_one_of_mem : ∀ ⦃h : H⦄, ((1 : G), h) ∈ S → h = 1

attribute [simp, grind =] isRightFreeProd_iff

/-- Definitional unfolding of `Subgroup.IsRightFreeProd`. -/
lemma isRightFreeProd_def (S : Subgroup (G × H)) :
    IsRightFreeProd S ↔ ∀ ⦃h : H⦄, ((1 : G), h) ∈ S → h = 1 := isRightFreeProd_iff S

/-- The graph subgroup $K \times \rho = \{(k, \rho(k)) \mid k \in K\} \le G \times H$ of a
group homomorphism $\rho : K \to^* H$ from a subgroup $K \le G$. -/
def graphHom {K : Subgroup G} (ρ : K →* H) : Subgroup (G × H) where
  carrier := {p : G × H | ∃ hk : p.1 ∈ K, ρ ⟨p.1, hk⟩ = p.2}
  mul_mem' := by
    rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ⟨hk₁, hh₁⟩ ⟨hk₂, hh₂⟩
    dsimp only at hk₁ hh₁ hk₂ hh₂; subst hh₁; subst hh₂
    exact ⟨K.mul_mem hk₁ hk₂, map_mul ρ ⟨g₁, hk₁⟩ ⟨g₂, hk₂⟩⟩
  one_mem' := ⟨K.one_mem, map_one ρ⟩
  inv_mem' := by
    rintro ⟨g, h⟩ ⟨hk, hh⟩
    dsimp only at hk hh; subst hh
    exact ⟨K.inv_mem hk, map_inv ρ ⟨g, hk⟩⟩

/-- Definitional unfolding of `Subgroup.graphHom`. -/
lemma graphHom_def {K : Subgroup G} (ρ : K →* H) :
    (graphHom ρ : Set (G × H)) = {p : G × H | ∃ hk : p.1 ∈ K, ρ ⟨p.1, hk⟩ = p.2} := rfl

/-- Membership criterion for `Subgroup.graphHom ρ`. -/
@[simp, grind =]
lemma mem_graphHom_iff {K : Subgroup G} (ρ : K →* H) {p : G × H} :
    p ∈ graphHom ρ ↔ ∃ hk : p.1 ∈ K, ρ ⟨p.1, hk⟩ = p.2 := Iff.rfl

/-- Every graph subgroup $K \times \rho \le G \times H$ is right-free. -/
instance isRightFreeProd_graphHom {K : Subgroup G} (ρ : K →* H) :
    IsRightFreeProd (graphHom ρ) where
  snd_eq_one_of_mem := by
    rintro h ⟨hk, hρ⟩; have hk1 : (⟨1, hk⟩ : K) = 1 := rfl; rw [hk1, map_one] at hρ; exact hρ.symm

/-- Every right-free subgroup $S \le G \times H$ is the graph $K \times \rho$ of a unique
homomorphism $\rho : K \to^* H$ from $K = \mathrm{pr}_1(S) \le G$. -/
theorem exists_graphHom_eq_of_isRightFreeProd (S : Subgroup (G × H)) [hS : IsRightFreeProd S] :
    ∃ (K : Subgroup G) (ρ : K →* H), S = graphHom ρ := by
  let K : Subgroup G := S.map (MonoidHom.fst G H)
  have hex : ∀ k : K, ∃ h : H, (k.1, h) ∈ S := by
    rintro ⟨g, hg⟩
    rcases Subgroup.mem_map.mp hg with ⟨⟨g', h⟩, hmem, rfl⟩
    exact ⟨h, hmem⟩
  have huniq : ∀ k : K, ∀ {h₁ h₂ : H}, (k.1, h₁) ∈ S → (k.1, h₂) ∈ S → h₁ = h₂ := by
    intro k h₁ h₂ h1 h2
    have hprod : ((k.1, h₁)⁻¹ * (k.1, h₂)) ∈ S := S.mul_mem (S.inv_mem h1) h2
    have h1eq : ((k.1, h₁)⁻¹ * (k.1, h₂)) = (1, h₁⁻¹ * h₂) := by simp
    rw [h1eq] at hprod; exact inv_mul_eq_one.mp (hS.snd_eq_one_of_mem hprod)
  let ρ : K →* H :=
    { toFun := fun k ↦ Classical.choose (hex k)
      map_one' := huniq 1 (Classical.choose_spec (hex 1)) S.one_mem
      map_mul' := fun k₁ k₂ ↦ huniq (k₁ * k₂) (Classical.choose_spec (hex (k₁ * k₂)))
        (S.mul_mem (Classical.choose_spec (hex k₁)) (Classical.choose_spec (hex k₂))) }
  refine ⟨K, ρ, ?_⟩
  ext ⟨g, h⟩; rw [mem_graphHom_iff]
  refine ⟨fun hgh ↦ ?_, fun ⟨hk, hρ⟩ ↦ ?_⟩
  · have hk : g ∈ K := Subgroup.mem_map.mpr ⟨(g, h), hgh, rfl⟩
    exact ⟨hk, huniq ⟨g, hk⟩ (Classical.choose_spec (hex ⟨g, hk⟩)) hgh⟩
  · dsimp only at hk hρ; rw [← hρ]; exact Classical.choose_spec (hex ⟨g, hk⟩)

end RightFreeSubgroups
end Subgroup

/-! ### Relative Burnside Module, Relative Representation Module, and Conjecture -/

namespace BurnsideRing

section RelativeRepresentationModule

variable (G H : Type*) [Group G] [Group H]

/-- Predicate asserting that a finite-dimensional rational $(G \times H)$-representation $V$ is
right $\mathbb{Q}H$-free, equivalently that its restriction along $h \mapsto (1, h)$ is a free
$\mathbb{Q}H$-module. -/
def IsRightFreeFDRep (V : FDRep ℚ (G × H)) : Prop :=
  Module.Free ℚ[H] (Representation.asModule (V.ρ.comp (MonoidHom.inr G H)))

/-- Definitional unfolding of `BurnsideRing.IsRightFreeFDRep`. -/
lemma isRightFreeFDRep_def (V : FDRep ℚ (G × H)) :
    IsRightFreeFDRep G H V =
      Module.Free ℚ[H] (Representation.asModule (V.ρ.comp (MonoidHom.inr G H))) := rfl

/-- The relative rational representation module $R(G, H) \le R_{\mathbb{Q}}(G \times H)$ spanned
over $\mathbb{Z}$ by isomorphism classes of right-$\mathbb{Q}H$-free $(G, H)$-bimodules. -/
noncomputable def relativeRepSubmodule :
    Submodule ℤ (TauCeti.repRing ℚ (G × H)) :=
  Submodule.span ℤ {x : TauCeti.repRing ℚ (G × H) | ∃ V : FDRep ℚ (G × H),
    IsRightFreeFDRep G H V ∧ TauCeti.SplitK0.of V = x}

/-- Definitional unfolding of `BurnsideRing.relativeRepSubmodule`. -/
lemma relativeRepSubmodule_def :
    relativeRepSubmodule G H =
      Submodule.span ℤ {x : TauCeti.repRing ℚ (G × H) | ∃ V : FDRep ℚ (G × H),
        IsRightFreeFDRep G H V ∧ TauCeti.SplitK0.of V = x} := rfl

end RelativeRepresentationModule

section RelativeBurnsideModule

variable {G H : Type*} [Group G] [Group H]

/-- An orbit type $o \in \Phi(G \times H)$ is *right-free* if its representative subgroup
$o.\mathrm{out} \le G \times H$ satisfies `Subgroup.IsRightFreeProd`. -/
def IsRightFreeOrbitType (o : OrbitType (G × H)) : Prop :=
  o.out.IsRightFreeProd

/-- Definitional unfolding of `BurnsideRing.IsRightFreeOrbitType`. -/
lemma isRightFreeOrbitType_def (o : OrbitType (G × H)) :
    IsRightFreeOrbitType o = o.out.IsRightFreeProd := rfl

/-- An orbit type $(S) \in \Phi(G \times H)$ is right-free if and only if $S$ is right-free. -/
@[simp, grind =]
theorem isRightFreeOrbitType_mk_iff (S : Subgroup (G × H)) :
    IsRightFreeOrbitType (OrbitType.mk S) ↔ S.IsRightFreeProd := by
  rcases Subgroup.isConjugate_iff.mp
    (OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk S))) with ⟨⟨g, k⟩, hgk⟩
  rw [isRightFreeOrbitType_def, Subgroup.isRightFreeProd_iff, Subgroup.isRightFreeProd_iff]
  refine ⟨fun h h' hh' ↦ ?_, fun h h' hh' ↦ ?_⟩
  · have hmem : ((1 : G), k⁻¹ * h' * k) ∈ (OrbitType.mk S).out := by
      rw [← hgk] at hh'
      rcases (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp hh' with ⟨p, hp, hpeq⟩
      have hp1 : p.1 = 1 := by
        have := congrArg Prod.fst hpeq
        simpa [MulAut.smul_def, MulAut.conj_apply] using this
      have hp2 : p.2 = k⁻¹ * h' * k := by
        have := congrArg Prod.snd hpeq
        simp only [MulAut.smul_def, MulAut.conj_apply, Prod.snd_mul, Prod.snd_inv] at this
        calc p.2 = k⁻¹ * (k * p.2 * k⁻¹) * k := by group
          _ = k⁻¹ * h' * k := by rw [this]
      have hp_eq : p = ((1 : G), k⁻¹ * h' * k) := Prod.ext hp1 hp2
      rwa [← hp_eq]
    have hk := h hmem
    calc h' = k * (k⁻¹ * h' * k) * k⁻¹ := by group
      _ = k * 1 * k⁻¹ := by rw [hk]
      _ = 1 := by group
  · have hmem : ((1 : G), k * h' * k⁻¹) ∈ S := by
      rw [← hgk]
      refine (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨((1 : G), h'), hh', ?_⟩
      ext <;> simp [MulAut.smul_def, MulAut.conj_apply]
    have hk := h hmem
    calc h' = k⁻¹ * (k * h' * k⁻¹) * k := by group
      _ = k⁻¹ * 1 * k := by rw [hk]
      _ = 1 := by group

variable (G H)

/-- The relative Burnside module $B(G, H) \le B(G \times H)$ spanned over $\mathbb{Z}$ by
right-free orbit types $(K \times \rho) \in \Phi(G \times H)$. -/
noncomputable def relativeSubmodule [Finite G] [Finite H] :
    Submodule ℤ (BurnsideRing (G × H)) :=
  Submodule.span ℤ {a : BurnsideRing (G × H) | ∃ o : OrbitType (G × H),
    IsRightFreeOrbitType o ∧ basis o = a}

/-- Definitional unfolding of `BurnsideRing.relativeSubmodule`. -/
lemma relativeSubmodule_def [Finite G] [Finite H] :
    relativeSubmodule G H = Submodule.span ℤ {a : BurnsideRing (G × H) |
      ∃ o : OrbitType (G × H), IsRightFreeOrbitType o ∧ basis o = a} := rfl

variable {G H}

/-- An element $a \in B(G \times H)$ belongs to $B(G, H)$ if and only if every orbit type in its
support is right-free. -/
theorem mem_relativeSubmodule_iff [Finite G] [Finite H] {a : BurnsideRing (G × H)} :
    a ∈ relativeSubmodule G H ↔
      ∀ o : OrbitType (G × H), a.coeff o ≠ 0 → IsRightFreeOrbitType o := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · induction ha using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨o', ho', rfl⟩
      intro o ho
      by_cases hoo' : o = o'
      · exact hoo' ▸ ho'
      · exact absurd (coeff_basis_of_ne (Ne.symm hoo')) ho
    | zero => intro o ho; simp at ho
    | add x y _ _ ihx ihy =>
      intro o ho
      rw [coeff_add] at ho
      by_cases hx : x.coeff o = 0
      · rw [hx, zero_add] at ho
        exact ihy o ho
      · exact ihx o hx
    | smul c x _ ih =>
      intro o ho
      rw [coeff_zsmul] at ho
      exact ih o (right_ne_zero_of_mul ho)
  · rw [← sum_coeff_smul_basis a]
    refine Submodule.sum_mem _ fun o _ ↦ ?_
    by_cases ho : a.coeff o = 0
    · simp [ho]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, ha o ho, rfl⟩)

/-- A basis element `BurnsideRing.basis o` belongs to `BurnsideRing.relativeSubmodule G H` if and
only if `IsRightFreeOrbitType o`. -/
@[simp, grind =]
theorem basis_mem_relativeSubmodule_iff [Finite G] [Finite H] (o : OrbitType (G × H)) :
    basis o ∈ relativeSubmodule G H ↔ IsRightFreeOrbitType o := by
  rw [mem_relativeSubmodule_iff]
  refine ⟨fun h ↦ h o (by simp), fun ho o' ho' ↦ ?_⟩
  by_cases hoo' : o = o'
  · exact hoo' ▸ ho
  · exact absurd (coeff_basis_of_ne hoo') ho'

section RelativeBasis
variable (G H)
/-- Canonical $\mathbb{Z}$-basis of the relative Burnside module $B(G, H)$ indexed by right-free
orbit types $\{o \in \Phi(G \times H) \mid o \text{ is right-free}\}$. -/
noncomputable def relativeBasis [Finite G] [Finite H] :
    Module.Basis {o : OrbitType (G × H) // IsRightFreeOrbitType o} ℤ (relativeSubmodule G H) :=
  Module.Basis.mk
    (v := fun o ↦ ⟨basis o.1, (basis_mem_relativeSubmodule_iff o.1).mpr o.2⟩)
    (by
      classical
      let _ : Fintype {o : OrbitType (G × H) // IsRightFreeOrbitType o} := Fintype.ofFinite _
      rw [Fintype.linearIndependent_iff]
      intro c hc o
      have hval := congrArg (fun x : relativeSubmodule G H ↦ x.1.coeff o.1) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, coeff_sum, coeff_zsmul] at hval
      rw [Finset.sum_eq_single o (fun o' _ ho' ↦ by
        rw [coeff_basis_of_ne (Subtype.coe_ne_coe.mpr ho'), mul_zero])
        (fun hnot ↦ absurd (Finset.mem_univ o) hnot), coeff_basis_self, mul_one] at hval
      exact hval)
    (by
      rintro ⟨a, ha⟩ _
      have hsum : (⟨a, ha⟩ : relativeSubmodule G H) =
          ∑ o ∈ a.support.attach,
            a.coeff o.1 • ⟨basis o.1, (basis_mem_relativeSubmodule_iff o.1).mpr
              ((mem_relativeSubmodule_iff.mp ha) o.1 (Finsupp.mem_support_iff.mp o.2))⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul]
        rw [Finset.sum_attach a.support (fun o ↦ a.coeff o • basis o)]
        conv_lhs => rw [← sum_coeff_smul_basis a]
        exact (Finset.sum_subset (Finset.subset_univ a.support) fun o _ ho ↦ by
          change a.toFinsupp o • basis o = 0
          rw [Finsupp.notMem_support_iff.mp ho, zero_smul]).symm
      rw [hsum]
      refine Submodule.sum_mem _ fun o _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨o.1, (mem_relativeSubmodule_iff.mp ha) o.1 (Finsupp.mem_support_iff.mp o.2)⟩, rfl⟩)
end RelativeBasis

private lemma free_asModule_ofMulAction_of_free_action {Y : Type*} [Finite H]
    [MulAction H Y] [Finite Y] (hfree : ∀ (h : H) (y : Y), h • y = y → h = 1) :
    Module.Free ℚ[H] (Representation.asModule (Representation.ofMulAction ℚ H Y)) := by
  classical
  let Q := MulAction.orbitRel.Quotient H Y
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype Y := Fintype.ofFinite Y
  have horb_of : ∀ y : Y,
      ∃ h : H, h • (Quotient.mk (MulAction.orbitRel H Y) y : Q).out = y := fun y ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel H Y) y)).symm
  let e : (Q × H) ≃ Y :=
    { toFun := fun p ↦ p.2 • p.1.out
      invFun := fun y ↦
        Prod.mk (Quotient.mk (MulAction.orbitRel H Y) y : Q) (Classical.choose (horb_of y))
      left_inv := fun p ↦ by
        rcases p with ⟨q, h⟩
        let q' : Q := Quotient.mk (MulAction.orbitRel H Y) (h • q.out)
        have hq : q' = q :=
          (Quotient.sound (⟨h, rfl⟩ : (MulAction.orbitRel H Y).r (h • q.out) q.out)).trans
            (Quotient.out_eq q)
        refine Prod.ext hq ?_
        have hspec : Classical.choose (horb_of (h • q.out)) • q'.out = h • q.out :=
          Classical.choose_spec (horb_of (h • q.out))
        have hout : Classical.choose (horb_of (h • q.out)) • q'.out =
            Classical.choose (horb_of (h • q.out)) • q.out :=
          congrArg (fun r : Q ↦ Classical.choose (horb_of (h • q.out)) • r.out) hq
        rw [hout] at hspec
        have h1 : ((h⁻¹ * Classical.choose (horb_of (h • q.out))) • q.out) = q.out := by
          rw [mul_smul, hspec, inv_smul_smul]
        exact (inv_mul_eq_one.mp
          (hfree (h⁻¹ * Classical.choose (horb_of (h • q.out))) q.out h1)).symm
      right_inv := fun y ↦ Classical.choose_spec (horb_of y) }
  let toFunY (v : (Representation.ofMulAction ℚ H Y).asModule) (y : Y) : ℚ :=
    ((Representation.ofMulAction ℚ H Y).asModuleEquiv v).coeff y
  let mkAlg (r : H →₀ ℚ) : ℚ[H] :=
    Finsupp.linearCombination ℚ (fun h : H ↦ MonoidAlgebra.single h (1 : ℚ)) r
  have hmkAlg_coeff : ∀ (r : H →₀ ℚ) (h : H), (mkAlg r).coeff h = r h := by
    intro r h
    induction r using Finsupp.induction with
    | zero => simp [mkAlg]
    | single_add h₀ c s _ _ ih =>
      simp only [mkAlg, map_add, Finsupp.linearCombination_single, MonoidAlgebra.coeff_add,
        MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.add_apply] at ih ⊢
      rw [Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, ih]
  have hact_single : ∀ (h₀ : H) (c : ℚ) (q₀ : Q),
      (Representation.ofMulAction ℚ H Y).asModuleEquiv
        (MonoidAlgebra.single h₀ c •
          (Representation.ofMulAction ℚ H Y).asModuleEquiv.symm
            (MonoidAlgebra.single q₀.out 1)) =
      MonoidAlgebra.single (h₀ • q₀.out) c := by
    intro h₀ c q₀
    have h1 : (Representation.ofMulAction ℚ H Y).asModuleEquiv
        (MonoidAlgebra.single h₀ c •
          (Representation.ofMulAction ℚ H Y).asModuleEquiv.symm
            (MonoidAlgebra.single q₀.out 1)) =
        c • Representation.ofMulAction ℚ H Y h₀ (MonoidAlgebra.single q₀.out 1) := by
      change (Representation.ofMulAction ℚ H Y).asAlgebraHom (MonoidAlgebra.single h₀ c)
        ((Representation.ofMulAction ℚ H Y).asModuleEquiv
          ((Representation.ofMulAction ℚ H Y).asModuleEquiv.symm
            (MonoidAlgebra.single q₀.out 1))) = _
      rw [LinearEquiv.apply_symm_apply, Representation.asAlgebraHom_single, LinearMap.smul_apply]
    ext y
    rw [h1, Representation.ofMulAction_single, MonoidAlgebra.coeff_smul,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.smul_apply,
      Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  let φ : (Q →₀ ℚ[H]) ≃ₗ[ℚ[H]] (Representation.ofMulAction ℚ H Y).asModule :=
    { toFun := Finsupp.linearCombination ℚ[H] fun q : Q ↦
        (Representation.ofMulAction ℚ H Y).asModuleEquiv.symm (MonoidAlgebra.single q.out 1)
      invFun := fun v ↦
        Finsupp.equivFunOnFinite.symm fun q : Q ↦
          mkAlg (Finsupp.equivFunOnFinite.symm fun h : H ↦ toFunY v (e (q, h)))
      left_inv := fun f ↦ by
        ext q h
        change ((Finsupp.equivFunOnFinite.symm fun q' : Q ↦
          mkAlg (Finsupp.equivFunOnFinite.symm fun h' : H ↦
            toFunY (Finsupp.linearCombination ℚ[H] (fun q'' : Q ↦
              (Representation.ofMulAction ℚ H Y).asModuleEquiv.symm
                (MonoidAlgebra.single q''.out 1)) f) (e (q', h')))) q).coeff h =
          (f q).coeff h
        rw [Finsupp.equivFunOnFinite_symm_apply_apply, hmkAlg_coeff,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        induction f using Finsupp.induction with
        | zero => simp [toFunY]
        | single_add q₀ r g _ _ ih =>
          dsimp only [toFunY] at ih ⊢
          rw [map_add, map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
            Finsupp.add_apply, MonoidAlgebra.coeff_add, Finsupp.linearCombination_single]
          congr 1
          induction r using MonoidAlgebra.induction_on with
          | of h₀ =>
            rw [MonoidAlgebra.of_apply, hact_single, MonoidAlgebra.coeff_single,
              Finsupp.single_apply]
            by_cases hqq₀ : q₀ = q
            · subst hqq₀
              simp only [↓reduceIte, MonoidAlgebra.coeff_single, Finsupp.single_apply]
              by_cases hhh₀ : h₀ = h
              · subst hhh₀; simp [e]
              · have hne : h₀ • q₀.out ≠ e (q₀, h) := fun heq ↦
                  hhh₀ (inv_mul_eq_one.mp (hfree _ _ (by
                    have heq' : h₀ • q₀.out = h • q₀.out := heq
                    change (h₀⁻¹ * h) • q₀.out = q₀.out
                    rw [mul_smul, ← heq', inv_smul_smul])))
                simp [hhh₀, hne]
            · have hne : h₀ • q₀.out ≠ e (q, h) := fun heq ↦ hqq₀ <| by
                have h1 : Quotient.mk (MulAction.orbitRel H Y) (h₀ • q₀.out) =
                    Quotient.mk (MulAction.orbitRel H Y) (h • q.out) := congrArg _ heq
                have h2 : Quotient.mk (MulAction.orbitRel H Y) (h₀ • q₀.out) = q₀ :=
                  (Quotient.sound (⟨h₀, rfl⟩ :
                    (MulAction.orbitRel H Y).r (h₀ • q₀.out) q₀.out)).trans (Quotient.out_eq q₀)
                have h3 : Quotient.mk (MulAction.orbitRel H Y) (h • q.out) = q :=
                  (Quotient.sound (⟨h, rfl⟩ :
                    (MulAction.orbitRel H Y).r (h • q.out) q.out)).trans (Quotient.out_eq q)
                exact h2.symm.trans (h1.trans h3)
              simp [hqq₀, hne]
          | add r₁ r₂ ihr₁ ihr₂ =>
            by_cases hr₁ : r₁ = 0
            · subst hr₁
              by_cases hr₂ : r₂ = 0
              · subst hr₂; simp
              · simp only [zero_add]; exact ihr₂ hr₂
            · by_cases hr₂ : r₂ = 0
              · subst hr₂; simp only [add_zero]; exact ihr₁ hr₁
              · rw [add_smul, LinearEquiv.map_add, MonoidAlgebra.coeff_add,
                  Finsupp.add_apply, ihr₁ hr₁, ihr₂ hr₂, Finsupp.single_add, Finsupp.add_apply]
                rfl
          | smul c r ihr =>
            by_cases hr : r = 0
            · subst hr; simp
            · rw [smul_assoc, LinearEquiv.map_smul, MonoidAlgebra.coeff_smul,
                Finsupp.smul_apply, ihr hr]
              by_cases hqq₀ : q₀ = q <;> simp [hqq₀]
      right_inv := fun v ↦ by
        apply (Representation.ofMulAction ℚ H Y).asModuleEquiv.injective
        ext y
        simp only [map_sum, Finsupp.linearCombination_apply, Finsupp.sum]
        obtain ⟨⟨q₀, h₀⟩, rfl⟩ := e.surjective y
        let coeffQ : Q → ℚ[H] := fun q' ↦
          mkAlg (Finsupp.equivFunOnFinite.symm fun h' : H ↦ toFunY v (e (q', h')))
        have hterm : ∀ q : Q, (Finsupp.equivFunOnFinite.symm coeffQ q) •
              (Representation.ofMulAction ℚ H Y).asModuleEquiv.symm
                (MonoidAlgebra.single q.out 1) =
            ∑ h' : H, toFunY v (e (q, h')) •
              (Representation.ofMulAction ℚ H Y).asModuleEquiv.symm
                (MonoidAlgebra.single (h' • q.out) 1) := by
          intro q
          rw [Finsupp.equivFunOnFinite_symm_apply_apply coeffQ q]
          let r : H →₀ ℚ := Finsupp.equivFunOnFinite.symm fun h' : H ↦ toFunY v (e (q, h'))
          change mkAlg r • _ = _
          conv_lhs => rw [← Finsupp.sum_single r, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          dsimp only [mkAlg]; rw [map_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun h' _ ↦ ?_
          apply (Representation.ofMulAction ℚ H Y).asModuleEquiv.injective
          have hr : r h' = toFunY v (e (q, h')) := Finsupp.equivFunOnFinite_symm_apply_apply _ h'
          rw [Finsupp.linearCombination_single, smul_assoc, hr, LinearEquiv.map_smul,
            hact_single, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply]
        have hsum_all : (∑ q : Q, (Finsupp.equivFunOnFinite.symm coeffQ q) •
              (Representation.ofMulAction ℚ H Y).asModuleEquiv.symm
                (MonoidAlgebra.single q.out 1)) =
            ∑ p : Q × H, toFunY v (e p) • (Representation.ofMulAction ℚ H Y).asModuleEquiv.symm
              (MonoidAlgebra.single (e p) 1) := by
          rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun q _ ↦ hterm q
        have hsub : (∑ q ∈ (Finsupp.equivFunOnFinite.symm coeffQ).support,
              (Finsupp.equivFunOnFinite.symm coeffQ q) •
              (Representation.ofMulAction ℚ H Y).asModuleEquiv.symm
                (MonoidAlgebra.single q.out 1)) =
            ∑ q : Q, (Finsupp.equivFunOnFinite.symm coeffQ q) •
              (Representation.ofMulAction ℚ H Y).asModuleEquiv.symm
                (MonoidAlgebra.single q.out 1) :=
          Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ by
            rw [Finsupp.notMem_support_iff.mp hq, zero_smul]
        have hsum_eval : ∀ (s : Finset (Q × H)) (g : Q × H → (Y →₀ ℚ)),
            (∑ i ∈ s, g i) (e (q₀, h₀)) = ∑ i ∈ s, g i (e (q₀, h₀)) := fun s g ↦ by
          induction s using Finset.induction_on with
          | empty => simp | insert a s ha _ => simp [Finset.sum_insert ha]
        change ((Representation.ofMulAction ℚ H Y).asModuleEquiv
          (∑ q ∈ (Finsupp.equivFunOnFinite.symm coeffQ).support,
            (Finsupp.equivFunOnFinite.symm coeffQ q) •
              (Representation.ofMulAction ℚ H Y).asModuleEquiv.symm
                (MonoidAlgebra.single q.out 1))).coeff (e (q₀, h₀)) = _
        rw [hsub, hsum_all, map_sum, MonoidAlgebra.coeff_sum, hsum_eval]
        rw [Finset.sum_eq_single (q₀, h₀) (fun p _ hp ↦ by
          rw [map_smul, LinearEquiv.apply_symm_apply, MonoidAlgebra.coeff_smul,
            MonoidAlgebra.coeff_single, Finsupp.smul_apply,
            Finsupp.single_eq_of_ne (fun heq ↦ absurd (e.injective heq).symm hp), smul_zero])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        simp [toFunY]
      map_add' := fun f g ↦ map_add _ f g
      map_smul' := fun r f ↦ map_smul _ r f }
  exact Module.Free.of_equiv φ

/-- For any finite groups $G, H$, `BurnsideRing.toRepRing ℚ (G × H)` maps the relative Burnside
module $B(G, H)$ into the relative rational representation module $R(G, H)$. -/
theorem toRepRing_mem_relativeRepSubmodule [Finite G] [Finite H] {a : BurnsideRing (G × H)}
    (ha : a ∈ relativeSubmodule G H) :
    toRepRing ℚ (G × H) a ∈ relativeRepSubmodule G H := by
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨o, ho, rfl⟩
    apply Submodule.subset_span
    let n := Nat.card ((G × H) ⧸ o.out)
    let eY : ((G × H) ⧸ o.out) ≃ Fin n := Finite.equivFin _
    let _ : MulAction (G × H) (Fin n) :=
      { smul := fun p i ↦ eY (p • eY.symm i)
        one_smul := fun i ↦ by change eY ((1 : G × H) • eY.symm i) = i; simp
        mul_smul := fun p q i ↦ by
          change eY ((p * q) • eY.symm i) = eY (p • eY.symm (eY (q • eY.symm i)))
          simp [mul_smul] }
    let _ : MulAction H (Fin n) := MulAction.compHom (Fin n) (MonoidHom.inr G H)
    refine ⟨FDRep.of (Representation.ofMulAction ℚ (G × H) (Fin n)), ?_, ?_⟩
    · rw [isRightFreeFDRep_def]
      have hact : ((FDRep.of (Representation.ofMulAction ℚ (G × H) (Fin n))).ρ.comp
          (MonoidHom.inr G H)) = Representation.ofMulAction ℚ H (Fin n) := rfl
      rw [hact]
      refine free_asModule_ofMulAction_of_free_action fun h i hi ↦ ?_
      have hi' : ((1 : G), h) • eY.symm i = eY.symm i :=
        eY.injective (hi.trans (eY.apply_symm_apply i).symm)
      obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (eY.symm i)
      rw [← hp] at hi'
      have hrel : p⁻¹ * (((1 : G), h) * p) ∈ o.out := QuotientGroup.eq.mp hi'.symm
      have heq : p⁻¹ * (((1 : G), h) * p) = ((1 : G), p.2⁻¹ * h * p.2) := by
        ext <;> simp [mul_assoc]
      rw [heq] at hrel
      have hconj := ho.snd_eq_one_of_mem hrel
      calc h = p.2 * (p.2⁻¹ * h * p.2) * p.2⁻¹ := by group
        _ = p.2 * 1 * p.2⁻¹ := by rw [hconj]
        _ = 1 := by group
    · have heq : basis o = ofMulAction (G := G × H) (Fin n) := by
        rw [← OrbitType.mk_out o, ← ofMulAction_quotient]
        exact ofMulAction_congr eY fun p x ↦ by
          change eY (p • x) = eY (p • eY.symm (eY x))
          rw [eY.symm_apply_apply]
      rw [heq, toRepRing_ofMulAction]
  | zero => simp
  | add _ _ _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c _ _ ih => rw [map_zsmul]; exact Submodule.smul_mem _ c ih

variable (G H)

/-- The restricted linearization homomorphism $f_{G, H} : B(G, H) \to_{\mathbb{Z}} R(G, H)$ from
the relative Burnside module to the relative rational representation module. -/
noncomputable def relativeToRepRing [Finite G] [Finite H] :
    relativeSubmodule G H →ₗ[ℤ] relativeRepSubmodule G H :=
  ((toRepRing ℚ (G × H)).toIntLinearMap.comp (relativeSubmodule G H).subtype).codRestrict
    (relativeRepSubmodule G H) fun x ↦ toRepRing_mem_relativeRepSubmodule x.2

/-- Definitional unfolding of `BurnsideRing.relativeToRepRing`. -/
lemma relativeToRepRing_def [Finite G] [Finite H] :
    relativeToRepRing G H =
      ((toRepRing ℚ (G × H)).toIntLinearMap.comp (relativeSubmodule G H).subtype).codRestrict
        (relativeRepSubmodule G H) fun x ↦ toRepRing_mem_relativeRepSubmodule x.2 := rfl

/-- The $\mathbb{Z}$-submodule $K(G, H) = \ker(f_{G, H} : B(G, H) \to R(G, H))$ of relative
Brauer relations of a pair of finite groups $(G, H)$. -/
noncomputable def relativeBrauerRelations [Finite G] [Finite H] :
    Submodule ℤ (relativeSubmodule G H) :=
  LinearMap.ker (relativeToRepRing G H)

/-- Definitional unfolding of `BurnsideRing.relativeBrauerRelations`. -/
lemma relativeBrauerRelations_def [Finite G] [Finite H] :
    relativeBrauerRelations G H = LinearMap.ker (relativeToRepRing G H) := rfl

variable {G H}

/-- An element $x \in B(G, H)$ is a relative Brauer relation if and only if its ambient element
$x.1 \in B(G \times H)$ is a Brauer relation of $G \times H$. -/
@[simp, grind =]
theorem mem_relativeBrauerRelations_iff [Finite G] [Finite H] {x : relativeSubmodule G H} :
    x ∈ relativeBrauerRelations G H ↔ x.1 ∈ brauerRelations (G × H) := by
  rw [relativeBrauerRelations_def, LinearMap.mem_ker, Subtype.ext_iff]
  rfl

end RelativeBurnsideModule

section ElementaryAbelianAndConjecture

/-- The primitive Brauer relation $\Theta_P = 1 - \sum_{C} C + p P \in B(P)$ of an elementary
abelian group $P$ of order $p^2$ ($p$ prime), where $C$ ranges over the $p + 1$ subgroups of order
$p$. -/
noncomputable def elementaryAbelianRelation (p : ℕ) (P : Type*) [CommGroup P] [Finite P] :
    BurnsideRing P :=
  let _ := Classical.decEq (Subgroup P)
  let _ : Fintype (Subgroup P) := Fintype.ofFinite _
  basis (⊥ : OrbitType P) -
    (∑ C ∈ Finset.univ.filter (fun C : Subgroup P ↦ Nat.card C = p), basis (OrbitType.mk C)) +
    (p : ℤ) • basis (⊤ : OrbitType P)

/-- Definitional unfolding of `BurnsideRing.elementaryAbelianRelation`. -/
lemma elementaryAbelianRelation_def (p : ℕ) (P : Type*) [CommGroup P] [Finite P] :
    elementaryAbelianRelation p P =
      let _ := Classical.decEq (Subgroup P)
      let _ : Fintype (Subgroup P) := Fintype.ofFinite _
      basis (⊥ : OrbitType P) -
        (∑ C ∈ Finset.univ.filter (fun C : Subgroup P ↦ Nat.card C = p), basis (OrbitType.mk C)) +
        (p : ℤ) • basis (⊤ : OrbitType P) := rfl

/-- For any prime $p$ and group $P \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z} \times
\mathbb{Z}/p\mathbb{Z})$, the primitive relation $\Theta_P$ belongs to $K(P)$. -/
theorem elementaryAbelianRelation_mem_brauerRelations {p : ℕ} [Fact p.Prime]
    {P : Type*} [CommGroup P] [Finite P]
    (e : P ≃* Multiplicative (ZMod p × ZMod p)) :
    elementaryAbelianRelation p P ∈ brauerRelations P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype (Subgroup P) := Fintype.ofFinite _
  have hp : p.Prime := Fact.out
  have hcardP : Nat.card P = p * p := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      Fintype.card_prod, ZMod.card]
  have hpow : ∀ x : P, x ^ p = 1 := fun x ↦ e.injective <| by
    rw [map_pow, map_one]
    obtain ⟨v, hv⟩ : ∃ v : ZMod p × ZMod p, Multiplicative.ofAdd v = e x := ⟨(e x).toAdd, rfl⟩
    have hpv : p • v = 0 :=
      Prod.ext (by simp [nsmul_eq_mul]) (by simp [nsmul_eq_mul])
    rw [← hv, ← ofAdd_nsmul, hpv, ofAdd_zero]
  have hcount_sub :
      (Finset.univ.filter (fun C : Subgroup P ↦ Nat.card C = p)).card = p + 1 := by
    let S := Finset.univ.filter (fun x : P ↦ x ≠ 1)
    have hScard : S.card = p * p - 1 := by
      have h1 : S = Finset.univ.erase (1 : P) := by ext x; simp [S]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hcardP]
    have hfib : ∀ C ∈ Finset.univ.filter (fun C : Subgroup P ↦ Nat.card C = p),
        (S.filter fun x : P ↦ Subgroup.zpowers x = C).card = p - 1 := by
      intro C hC
      have hCcard : Nat.card C = p := (Finset.mem_filter.mp hC).2
      have hCcyc : IsCyclic C := isCyclic_of_prime_card (p := p) hCcard
      have heq_set : S.filter (fun x : P ↦ Subgroup.zpowers x = C) =
          Finset.univ.filter (fun x : P ↦ x ∈ C ∧ x ≠ 1) := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hx1, hzx⟩ ↦ ⟨hzx ▸ Subgroup.mem_zpowers x, hx1⟩, fun ⟨hxC, hx1⟩ ↦ ⟨hx1, ?_⟩⟩
        apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxC)
        rw [hCcard]
        have hne_bot : (Subgroup.zpowers x) ≠ ⊥ := by
          rw [ne_eq, Subgroup.zpowers_eq_bot]; exact hx1
        have hdvd : Nat.card (Subgroup.zpowers x) ∣ Nat.card C :=
          Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hxC)
        rw [hCcard] at hdvd
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
        · exfalso
          have : Subsingleton (Subgroup.zpowers x) := (Nat.card_eq_one_iff_unique.mp h1).1
          exact hne_bot (Subgroup.eq_bot_of_subsingleton _)
        · exact h2.ge
      rw [heq_set]
      let _ : Fintype C := Fintype.ofFinite C
      have hbij : (Finset.univ.filter (fun x : P ↦ x ∈ C ∧ x ≠ 1)).card =
          (Finset.univ.erase (1 : C)).card := by
        refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2.1⟩)
          (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h1 ↦ (Finset.mem_filter.mp hx).2.2
            (congrArg Subtype.val h1), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun y hy ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2,
            fun h1 ↦ (Finset.mem_erase.mp hy).1 (Subtype.ext h1)⟩, rfl⟩)
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hCcard]
    have hpart : S.card = ∑ C ∈ Finset.univ.filter (fun C : Subgroup P ↦ Nat.card C = p),
        (S.filter fun x : P ↦ Subgroup.zpowers x = C).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        refine ⟨fun hx1 ↦ ⟨Subgroup.zpowers x, ?_, hx1, rfl⟩, fun ⟨C, _, hx⟩ ↦ hx.1⟩
        have horder : orderOf x = p := by
          rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one (hpow x)) with h1 | h2
          · exact absurd (orderOf_eq_one_iff.mp h1) hx1
          · exact h2
        rw [Nat.card_zpowers, horder]
      · exact fun C₁ _ C₂ _ hne ↦ Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [hScard, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hpart
    have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
    have hmul : (p + 1) * (p - 1) = p * p - 1 := by
      calc (p + 1) * (p - 1) = p * (p - 1) + (p - 1) := Nat.add_one_mul p (p - 1)
        _ = (p * p - p) + (p - 1) := by rw [Nat.mul_sub_one]
        _ = p * p - 1 := by have := Nat.le_mul_self p; have := hp.one_lt.le; omega
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp1) (hpart.symm.trans hmul.symm)
  rw [mem_brauerRelations_iff_mark_zpowers]
  intro g
  simp only [elementaryAbelianRelation_def, map_add, map_sub, map_sum, map_zsmul, smul_eq_mul]
  have hmark_bot_of : ∀ H : Subgroup P,
      mark (OrbitType.mk (Subgroup.zpowers (1 : P))) (basis (OrbitType.mk H)) =
        (Nat.card (P ⧸ H) : ℤ) := fun H ↦ by
    rw [Subgroup.zpowers_one_eq_bot, mark_basis, ← Nat.cast_mul,
      ← MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard]
    congr 1
    refine Nat.card_congr (Equiv.ofBijective (fun x : MulAction.fixedPointsSet (⊥ : Subgroup P)
        (P ⧸ H) ↦ x.1) ⟨fun _ _ h ↦ Subtype.ext h, fun q ↦ ⟨⟨q, ?_⟩, rfl⟩⟩)
    rw [MulAction.mem_fixedPointsSet_iff]
    exact fun x hx ↦ by rw [Subgroup.mem_bot.mp hx, one_smul]
  by_cases hg1 : g = 1
  · subst hg1
    have hbot0 : mark (OrbitType.mk (Subgroup.zpowers (1 : P))) (basis (⊥ : OrbitType P)) =
        (Nat.card P : ℤ) := by
      rw [OrbitType.bot_def, hmark_bot_of, Nat.card_congr QuotientGroup.quotientBot.toEquiv]
    have htop0 : mark (OrbitType.mk (Subgroup.zpowers (1 : P))) (basis (⊤ : OrbitType P)) = 1 := by
      rw [OrbitType.top_def, hmark_bot_of]
      exact_mod_cast (show Nat.card (P ⧸ (⊤ : Subgroup P)) = 1 from Subgroup.index_top)
    have hsum : (∑ C ∈ Finset.univ.filter (fun C : Subgroup P ↦ Nat.card C = p),
        mark (OrbitType.mk (Subgroup.zpowers (1 : P))) (basis (OrbitType.mk C))) =
        (p + 1 : ℤ) * p := by
      have hterm : ∀ C ∈ Finset.univ.filter (fun C : Subgroup P ↦ Nat.card C = p),
          mark (OrbitType.mk (Subgroup.zpowers (1 : P))) (basis (OrbitType.mk C)) = p := by
        intro C hC; rw [hmark_bot_of]
        have hlag := Subgroup.card_mul_index C
        rw [hcardP, (Finset.mem_filter.mp hC).2] at hlag
        exact_mod_cast (show Nat.card (P ⧸ C) = p from Nat.mul_left_cancel hp.pos hlag)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcount_sub, nsmul_eq_mul]; push_cast; ring
    rw [hbot0, htop0, hcardP, hsum]; push_cast; ring
  · have hzcard : Nat.card (Subgroup.zpowers g) = p := by
      rw [Nat.card_zpowers]
      rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one (hpow g)) with h1 | h2
      · exact absurd (orderOf_eq_one_iff.mp h1) hg1
      · exact h2
    have hbot : mark (OrbitType.mk (Subgroup.zpowers g)) (basis (⊥ : OrbitType P)) = 0 := by
      rw [OrbitType.bot_def, mark_basis, OrbitType.subconjugateCount_eq_zero_of_not_le,
        Nat.cast_zero, zero_mul]
      intro hle
      rw [OrbitType.mk_le_mk_iff, ← Subgroup.isSubconjugate_iff] at hle
      rcases hle with ⟨s, hle⟩
      have hdvd := Subgroup.card_dvd_of_le hle
      rw [← Nat.card_congr (Subgroup.equivSMul (MulAut.conj s) (Subgroup.zpowers g)).toEquiv,
        hzcard, Nat.card_unique] at hdvd
      exact hp.ne_one (Nat.dvd_one.mp hdvd)
    have htop : mark (OrbitType.mk (Subgroup.zpowers g)) (basis (⊤ : OrbitType P)) = 1 := by
      rw [mark_basis, OrbitType.subconjugateCount_top, OrbitType.weylCard_top,
        Nat.cast_one, mul_one]
    have hsum : (∑ C ∈ Finset.univ.filter (fun C : Subgroup P ↦ Nat.card C = p),
        mark (OrbitType.mk (Subgroup.zpowers g)) (basis (OrbitType.mk C))) = p := by
      have hmem_z : Subgroup.zpowers g ∈
          Finset.univ.filter (fun C : Subgroup P ↦ Nat.card C = p) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzcard⟩
      rw [Finset.sum_eq_single (Subgroup.zpowers g)
        (fun C hC hne ↦ by
          rw [mark_basis, OrbitType.subconjugateCount_eq_zero_of_not_le, Nat.cast_zero, zero_mul]
          intro hs
          rw [OrbitType.mk_le_mk_iff, ← Subgroup.isSubconjugate_iff] at hs
          rcases hs with ⟨s, hs⟩
          have hconj_eq : MulAut.conj s • Subgroup.zpowers g = Subgroup.zpowers g := by
            ext y; simp only [Subgroup.mem_smul_pointwise_iff_exists, MulAut.smul_def,
              MulAut.conj_apply]
            exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ by simpa using hz, fun hy ↦ ⟨y, hy, by simp⟩⟩
          rw [hconj_eq] at hs
          exact hne (Subgroup.eq_of_le_of_card_ge hs
            (by rw [(Finset.mem_filter.mp hC).2, hzcard])).symm)
        (fun hnot ↦ absurd hmem_z hnot)]
      rw [mark_basis, OrbitType.subconjugateCount_self, Nat.cast_one, one_mul,
        OrbitType.weylCard_mk]
      let eWeyl : (Subgroup.zpowers g).WeylGroup ≃ P ⧸ Subgroup.zpowers g :=
        { toFun := Quotient.lift (fun n : Subgroup.normalizer ((Subgroup.zpowers g : Set P)) ↦
              (n.1 : P ⧸ Subgroup.zpowers g)) fun a b hab ↦
            QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab))
          invFun := Quotient.lift (fun x : P ↦
              Subgroup.WeylGroup.mk ⟨x, Subgroup.mem_normalizer_iff.mpr fun h ↦ by simp⟩)
            fun a b hab ↦ QuotientGroup.eq.mpr
              (Subgroup.mem_subgroupOf.mpr (QuotientGroup.leftRel_apply.mp hab))
          left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
          right_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl }
      rw [Nat.card_congr eWeyl]
      have hlag := Subgroup.card_mul_index (Subgroup.zpowers g)
      rw [hcardP, hzcard] at hlag
      exact_mod_cast (show Nat.card (P ⧸ Subgroup.zpowers g) = p from
        Nat.mul_left_cancel hp.pos hlag)
    rw [hbot, hsum, htop]; ring

/-- **Relative Brauer Relation Conjecture** (Anton 2021, Conjecture 3.3): for a prime $p$ and a
finite $p$-group $G$, every relative Brauer relation in $K(G, C_p)$ is a $\mathbb{Z}$-linear
combination of relative Brauer relations indufted from sub-quotients $P = K/N$ of $G \times C_p$
isomorphic to $C_p \times C_p \times C_p$, $H_{p^3} \times C_p$ (where $H_{p^3}$ is the
Heisenberg group of order $p^3$), or $D_{2^n} \times C_2$ ($n \ge 4$, where $D_{2^n}$ is the
dihedral group of order $2^n$). -/
def RelativeBrauerConjecture (p : ℕ) [NeZero p] (G : Type*) [Group G] [Finite G] : Prop :=
  let Cp := Multiplicative (ZMod p)
  relativeBrauerRelations G Cp ≤
    Submodule.span ℤ {x : relativeSubmodule G Cp |
      ∃ (K : Subgroup (G × Cp)) (N : Subgroup K) (_ : N.Normal) (θ : BurnsideRing (K ⧸ N)),
        θ ∈ brauerRelations (K ⧸ N) ∧ induf K N θ = x.1 ∧
        (Nonempty ((K ⧸ N) ≃* Multiplicative (ZMod p × ZMod p × ZMod p)) ∨
          (∃ (H : Type) (_ : Group H) (_ : Fintype H) (Z : Subgroup H),
            Fintype.card H = p ^ 3 ∧ Z = Subgroup.center H ∧ Nat.card Z = p ∧
            ¬ IsMulCommutative H ∧ Nonempty ((K ⧸ N) ≃* H × Cp)) ∨
          (p = 2 ∧ ∃ n : ℕ, 4 ≤ n ∧
            Nonempty ((K ⧸ N) ≃* DihedralGroup (2 ^ (n - 1)) × Cp)))}

lemma relativeBrauerConjecture_def (p : ℕ) [NeZero p] (G : Type*) [Group G] [Finite G] :
    RelativeBrauerConjecture p G = (let Cp := Multiplicative (ZMod p)
      relativeBrauerRelations G Cp ≤ Submodule.span ℤ {x : relativeSubmodule G Cp |
        ∃ (K : Subgroup (G × Cp)) (N : Subgroup K) (_ : N.Normal) (θ : BurnsideRing (K ⧸ N)),
          θ ∈ brauerRelations (K ⧸ N) ∧ induf K N θ = x.1 ∧
          (Nonempty ((K ⧸ N) ≃* Multiplicative (ZMod p × ZMod p × ZMod p)) ∨
            (∃ (H : Type) (_ : Group H) (_ : Fintype H) (Z : Subgroup H), Fintype.card H = p ^ 3 ∧
              Z = Subgroup.center H ∧ Nat.card Z = p ∧ ¬ IsMulCommutative H ∧
              Nonempty ((K ⧸ N) ≃* H × Cp)) ∨
            (p = 2 ∧ ∃ n : ℕ, 4 ≤ n ∧ Nonempty ((K ⧸ N) ≃* DihedralGroup (2 ^ (n - 1)) × Cp)))}) :=
  rfl
end ElementaryAbelianAndConjecture
end BurnsideRing
