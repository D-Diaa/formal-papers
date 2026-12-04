module

public import PaperLib.LinearAlgebra.GeneralLinearGroup.NonzeroVectors
public import PaperLib.LinearAlgebra.GeneralLinearGroup.ParabolicSubgroup

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Quotient-Fixing Parabolic Subgroups, Rank-Two Pair Bases, and Coset Intersections

Given an $R$-submodule $W \le M$ over an associative ring $R$, the *quotient-fixing subgroup*
$Q_R(M, W) \coloneqq \{g \in \mathrm{GL}_R(M) \mid \forall x \in M,\; g(x) - x \in W\}$ consists of
all linear automorphisms inducing the identity on the quotient module $M / W$:

- unconditionally (without finiteness or direct-summand hypotheses), `quotientFixingSubgroup W` is a
  subgroup of `GeneralLinearGroup R M` satisfying the normal filtration
  `unipotentRadical W ≤ quotientFixingSubgroup W ≤ submoduleStabilizer W`, equals the ambient image
  of `(quotientSubmoduleHom W).ker`, and transports naturally under linear isomorphisms
  (`conj_quotientFixingSubgroup`);
- on a two-dimensional vector space `V` over an arbitrary field `F`, any nonzero vector `v` and
  vector `w ∉ F ∙ v` form an ordered basis `pairBasis hV hv hw : Module.Basis (Fin 2) F V`, giving
  explicit $2 \times 2$ matrix characterizations of point stabilizers, line stabilizers, and
  `quotientFixingSubgroup (F ∙ w)`, from which any two elements `g₁, g₂ ∈ quotientFixingSubgroup
  (F ∙ w)` over *any* field `F` (finite or infinite) agree on a common nonzero vector
  (`exists_ne_zero_smul_eq_of_mem_quotientFixingSubgroup`);
- for any subgroup `slSubgroup F V ≤ G`, `(quotientFixingSubgroup (F ∙ w)).subgroupOf G` is in
  explicit bijection with `F × G.map det` (`quotientFixingSpanEquivProdDet`), yielding the exact
  cardinality identity `|F| * |G.map det|` (`natCard_quotientFixing_comap_span_fin_two`), together
  with a concrete rank-two witness over `ZMod 5` exhibiting strictness of both inclusions
  `(unipotentRadical W).map _ < quotientFixingSubgroup W < submoduleStabilizer W`.

## Main declarations

- `LinearMap.GeneralLinearGroup.quotientFixingSubgroup`,
  `LinearMap.GeneralLinearGroup.quotientFixingSubgroup_le_submoduleStabilizer`,
  `LinearMap.GeneralLinearGroup.map_ker_quotientSubmoduleHom_eq_quotientFixingSubgroup`,
  `LinearMap.GeneralLinearGroup.unipotentRadical_map_le_quotientFixingSubgroup`,
  `LinearMap.GeneralLinearGroup.conj_quotientFixingSubgroup`: unconditional quotient-fixing subgroup
  and its position between the unipotent radical and the parabolic stabilizer.
- `LinearMap.GeneralLinearGroup.linearIndependent_pair_of_notMem_span`,
  `LinearMap.GeneralLinearGroup.pairBasis`,
  `LinearMap.GeneralLinearGroup.mem_stabilizer_nonzeroVectors_iff_matrix`,
  `LinearMap.GeneralLinearGroup.mem_submoduleStabilizer_span_iff_matrix`,
  `LinearMap.GeneralLinearGroup.mem_quotientFixingSubgroup_span_iff_matrix`,
  `LinearMap.GeneralLinearGroup.smul_of_mem_quotientFixingSubgroup_span`: rank-two ordered pair
  basis and $2 \times 2$ matrix characterizations.
- `LinearMap.GeneralLinearGroup.exists_ne_zero_smul_eq_self_of_mem_quotientFixingSubgroup`,
  `LinearMap.GeneralLinearGroup.exists_ne_zero_smul_eq_of_mem_quotientFixingSubgroup`: common
  nonzero vector agreement for pairs in `quotientFixingSubgroup (F ∙ w)` over arbitrary fields.
- `LinearMap.GeneralLinearGroup.quotientFixingSpanEquivProdDet`,
  `LinearMap.GeneralLinearGroup.natCard_quotientFixing_comap_span_fin_two`: explicit product
  bijection with `F × G.map det` and exact finite-field cardinality when `slSubgroup F V ≤ G`.
- `LinearMap.GeneralLinearGroup.zmodFiveSecondLine`,
  `LinearMap.GeneralLinearGroup.unipotentRadical_map_lt_quotientFixingSubgroup_zmod_five`,
  `LinearMap.GeneralLinearGroup.quotientFixingSubgroup_lt_submoduleStabilizer_zmod_five`: strict
  three-step parabolic chain witness on `Fin 2 → ZMod 5`.
-/

public section

namespace LinearMap.GeneralLinearGroup

/-! ## 1. Arbitrary-Rank Quotient-Fixing Subgroup -/

section QuotientFixingRing

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The quotient-fixing subgroup $Q_R(M, W) \coloneqq \{g \in \mathrm{GL}_R(M) \mid \forall x \in M,
\; g(x) - x \in W\}$ of automorphisms inducing the identity on $M / W$. -/
@[expose]
def quotientFixingSubgroup (W : Submodule R M) : Subgroup (GeneralLinearGroup R M) where
  carrier := {g | ∀ x : M, (g : M →ₗ[R] M) x - x ∈ W}
  one_mem' _ := by simp
  mul_mem' {g h} hg hh x := by
    simpa [Units.val_mul, mul_apply_eq_comp, sub_add_sub_cancel] using
      W.add_mem (hg ((h : M →ₗ[R] M) x)) (hh x)
  inv_mem' {g} hg x := by
    have hcancel : (g : M →ₗ[R] M) ((↑g⁻¹ : M →ₗ[R] M) x) = x :=
      LinearMap.congr_fun g.val_inv x
    have hmem := W.neg_mem (hg ((↑g⁻¹ : M →ₗ[R] M) x))
    rwa [hcancel, neg_sub] at hmem

/-- Definitional carrier of `quotientFixingSubgroup W`. -/
theorem quotientFixingSubgroup_def (W : Submodule R M) :
    (quotientFixingSubgroup W : Set (GeneralLinearGroup R M)) =
      {g : GeneralLinearGroup R M | ∀ x : M, (g : M →ₗ[R] M) x - x ∈ W} :=
  rfl

/-- `g ∈ quotientFixingSubgroup W` iff `g x - x ∈ W` for every `x : M`. -/
@[simp, grind =]
theorem mem_quotientFixingSubgroup_iff {W : Submodule R M} {g : GeneralLinearGroup R M} :
    g ∈ quotientFixingSubgroup W ↔ ∀ x : M, (g : M →ₗ[R] M) x - x ∈ W :=
  Iff.rfl

/-- Fixing the quotient modulo `⊥` forces the identity automorphism. -/
@[simp]
theorem quotientFixingSubgroup_bot :
    quotientFixingSubgroup (⊥ : Submodule R M) = ⊥ := by
  ext g
  simp only [mem_quotientFixingSubgroup_iff, Submodule.mem_bot, sub_eq_zero, Subgroup.mem_bot]
  exact ⟨fun h ↦ Units.ext (LinearMap.ext h), fun h x ↦ by rw [h]; rfl⟩

/-- Every linear automorphism fixes the trivial quotient modulo `⊤`. -/
@[simp]
theorem quotientFixingSubgroup_top :
    quotientFixingSubgroup (⊤ : Submodule R M) = ⊤ := by
  ext g
  simp

/-- Every automorphism in `quotientFixingSubgroup W` stabilizes `W`. -/
theorem quotientFixingSubgroup_le_submoduleStabilizer (W : Submodule R M) :
    quotientFixingSubgroup W ≤ submoduleStabilizer W := by
  intro g hg
  refine mem_submoduleStabilizer_iff_mapsTo_and_inv_mapsTo.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [sub_add_cancel] using W.add_mem (mem_quotientFixingSubgroup_iff.mp hg x) hx
  · have hgi := (quotientFixingSubgroup W).inv_mem hg
    simpa [sub_add_cancel] using W.add_mem (mem_quotientFixingSubgroup_iff.mp hgi x) hx

/-- Under `(submoduleStabilizer W).subtype`, the kernel of `quotientSubmoduleHom W` maps onto
`quotientFixingSubgroup W`. -/
theorem map_ker_quotientSubmoduleHom_eq_quotientFixingSubgroup (W : Submodule R M) :
    (quotientSubmoduleHom W).ker.map (submoduleStabilizer W).subtype =
      quotientFixingSubgroup W := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype,
    mem_quotientFixingSubgroup_iff]
  refine ⟨fun ⟨p, hp, hpg⟩ x ↦ ?_, fun hg ↦ ?_⟩
  · subst hpg
    have hmk := congrArg (fun f : GeneralLinearGroup R (M ⧸ W) ↦
      (f : (M ⧸ W) →ₗ[R] (M ⧸ W)) (Submodule.Quotient.mk x)) hp
    rw [quotientSubmoduleHom_mk] at hmk
    exact (Submodule.Quotient.eq W).mp hmk
  · refine ⟨⟨g, quotientFixingSubgroup_le_submoduleStabilizer W hg⟩, ?_, rfl⟩
    refine Units.ext <| Submodule.quot_hom_ext W _ _ fun x ↦ ?_
    rw [quotientSubmoduleHom_mk]
    exact (Submodule.Quotient.eq W).mpr (hg x)

/-- The ambient image of `unipotentRadical W` is contained in `quotientFixingSubgroup W`. -/
theorem unipotentRadical_map_le_quotientFixingSubgroup (W : Submodule R M) :
    (unipotentRadical W).map (submoduleStabilizer W).subtype ≤ quotientFixingSubgroup W := by
  rintro g ⟨p, hp, rfl⟩
  exact mem_quotientFixingSubgroup_iff.mpr (mem_unipotentRadical_iff.mp hp).2

/-- Transport along an $R$-linear isomorphism `e : M ≃ₗ[R] N` carries `quotientFixingSubgroup W`
onto `quotientFixingSubgroup (W.map e)`. -/
theorem conj_quotientFixingSubgroup (e : M ≃ₗ[R] N) (W : Submodule R M) :
    (quotientFixingSubgroup W).map (congrLinearEquiv e : GeneralLinearGroup R M →* _) =
      quotientFixingSubgroup (W.map (e : M →ₗ[R] N)) := by
  ext h
  simp only [Subgroup.mem_map, mem_quotientFixingSubgroup_iff]
  refine ⟨fun ⟨g, hg, hgh⟩ y ↦ ?_,
    fun hh ↦ ⟨(congrLinearEquiv e).symm h, fun x ↦ ?_, (congrLinearEquiv e).apply_symm_apply h⟩⟩
  · subst hgh
    obtain ⟨x, rfl⟩ := e.surjective y
    have heq : (((congrLinearEquiv e : GeneralLinearGroup R M →* _) g :
        GeneralLinearGroup R N) : N →ₗ[R] N) (e x) - e x = e ((g : M →ₗ[R] M) x - x) := by
      rw [map_sub]
      simp [congrLinearEquiv_apply]
    rw [heq]
    exact Submodule.mem_map_of_mem (hg x)
  · have heq : e ((((congrLinearEquiv e).symm h : GeneralLinearGroup R M) :
        M →ₗ[R] M) x - x) = (h : N →ₗ[R] N) (e x) - e x := by
      rw [map_sub]
      simp [congrLinearEquiv_symm, congrLinearEquiv_apply]
    have hmem : e ((((congrLinearEquiv e).symm h : GeneralLinearGroup R M) :
        M →ₗ[R] M) x - x) ∈ W.map (e : M →ₗ[R] N) := heq ▸ hh (e x)
    simpa only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] using hmem

end QuotientFixingRing

/-! ## 2. Rank-Two Pair Basis, Matrix Criteria, and Fixed Nonzero Vectors -/

section RankTwoField

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Over a field `F`, if `v ≠ 0` and `w ∉ F ∙ v`, then the pair `![v, w]` is linearly
independent. -/
theorem linearIndependent_pair_of_notMem_span {v w : V} (hv : v ≠ 0) (hw : w ∉ F ∙ v) :
    LinearIndependent F ![v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    apply hw
    rw [Submodule.mem_span_singleton]
    refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
    have hw_eq : c 1 • w = -(c 0 • v) := eq_neg_of_add_eq_zero_right hc
    calc (-(c 1)⁻¹ * c 0) • v
        = (c 1)⁻¹ • -(c 0 • v) := by rw [mul_smul, neg_smul, smul_neg]
      _ = (c 1)⁻¹ • (c 1 • w) := by rw [hw_eq]
      _ = w := inv_smul_smul₀ h1 w
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right hv
  exact Fin.forall_fin_two.mpr ⟨hc0, hc1⟩

/-- Ordered `Fin 2`-basis `![v, w]` of a two-dimensional vector space `V` formed by `v ≠ 0` and
`w ∉ F ∙ v`. -/
noncomputable def pairBasis (hV : Module.finrank F V = 2) {v w : V} (hv : v ≠ 0)
    (hw : w ∉ F ∙ v) : Module.Basis (Fin 2) F V :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_pair_of_notMem_span hv hw) (by rw [Fintype.card_fin, hV])

@[simp, grind =]
theorem pairBasis_zero (hV : Module.finrank F V = 2) {v w : V} (hv : v ≠ 0) (hw : w ∉ F ∙ v) :
    pairBasis hV hv hw 0 = v := by
  rw [pairBasis, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_zero]

@[simp, grind =]
theorem pairBasis_one (hV : Module.finrank F V = 2) {v w : V} (hv : v ≠ 0) (hw : w ∉ F ∙ v) :
    pairBasis hV hv hw 1 = w := by
  rw [pairBasis, coe_basisOfLinearIndependentOfCardEqFinrank, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

private lemma smul_basis_zero (b : Module.Basis (Fin 2) F V) (g : GeneralLinearGroup F V) :
    g • b 0 =
      (equivMatrixGL b g : Matrix (Fin 2) (Fin 2) F) 0 0 • b 0 +
        (equivMatrixGL b g : Matrix (Fin 2) (Fin 2) F) 1 0 • b 1 := by
  apply b.equivFun.injective
  rw [equivFun_smul, map_add, map_smul, map_smul]
  change Matrix.mulVec (equivMatrixGL b g : Matrix (Fin 2) (Fin 2) F) (b.equivFun (b 0)) =
    (equivMatrixGL b g : Matrix (Fin 2) (Fin 2) F) 0 0 • b.equivFun (b 0) +
      (equivMatrixGL b g : Matrix (Fin 2) (Fin 2) F) 1 0 • b.equivFun (b 1)
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    b.equivFun_self, b.equivFun_self]
  fin_cases i <;> simp

private lemma smul_basis_one (b : Module.Basis (Fin 2) F V) (g : GeneralLinearGroup F V) :
    g • b 1 =
      (equivMatrixGL b g : Matrix (Fin 2) (Fin 2) F) 0 1 • b 0 +
        (equivMatrixGL b g : Matrix (Fin 2) (Fin 2) F) 1 1 • b 1 := by
  apply b.equivFun.injective
  rw [equivFun_smul, map_add, map_smul, map_smul]
  change Matrix.mulVec (equivMatrixGL b g : Matrix (Fin 2) (Fin 2) F) (b.equivFun (b 1)) =
    (equivMatrixGL b g : Matrix (Fin 2) (Fin 2) F) 0 1 • b.equivFun (b 0) +
      (equivMatrixGL b g : Matrix (Fin 2) (Fin 2) F) 1 1 • b.equivFun (b 1)
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    b.equivFun_self, b.equivFun_self]
  fin_cases i <;> simp

private lemma smul_pairBasis_zero (hV : Module.finrank F V = 2) {v w : V} (hv : v ≠ 0)
    (hw : w ∉ F ∙ v) (g : GeneralLinearGroup F V) :
    g • v = equivMatrixGL (pairBasis hV hv hw) g 0 0 • v +
      equivMatrixGL (pairBasis hV hv hw) g 1 0 • w := by
  simpa only [pairBasis_zero, pairBasis_one] using smul_basis_zero (pairBasis hV hv hw) g

private lemma smul_pairBasis_one (hV : Module.finrank F V = 2) {v w : V} (hv : v ≠ 0)
    (hw : w ∉ F ∙ v) (g : GeneralLinearGroup F V) :
    g • w = equivMatrixGL (pairBasis hV hv hw) g 0 1 • v +
      equivMatrixGL (pairBasis hV hv hw) g 1 1 • w := by
  simpa only [pairBasis_zero, pairBasis_one] using smul_basis_one (pairBasis hV hv hw) g

private lemma basis_linearCombination_eq_iff (b : Module.Basis (Fin 2) F V)
    {a c a' c' : F} :
    a • b 0 + c • b 1 = a' • b 0 + c' • b 1 ↔ a = a' ∧ c = c' := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hc⟩ ↦ by rw [ha, hc]⟩
  have h0 := congrFun (congrArg b.equivFun h) 0
  have h1 := congrFun (congrArg b.equivFun h) 1
  exact ⟨by simpa [Module.Basis.equivFun_self] using h0,
    by simpa [Module.Basis.equivFun_self] using h1⟩

private lemma pairBasis_linearCombination_eq_iff (hV : Module.finrank F V = 2) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) {a c a' c' : F} :
    a • v + c • w = a' • v + c' • w ↔ a = a' ∧ c = c' := by
  simpa only [pairBasis_zero, pairBasis_one] using
    basis_linearCombination_eq_iff (pairBasis hV hv hw) (a := a) (c := c) (a' := a') (c' := c')

private lemma pairBasis_mem_span_snd_iff (hV : Module.finrank F V = 2) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) {a c : F} :
    a • v + c • w ∈ (F ∙ w) ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
    have hcomb : a • v + c • w = (0 : F) • v + t • w := by rw [zero_smul, zero_add, ht]
    exact ((pairBasis_linearCombination_eq_iff hV hv hw).mp hcomb).1
  · rw [ha, zero_smul, zero_add]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self w)

private lemma pairBasis_mem_span_fst_iff (hV : Module.finrank F V = 2) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) {a c : F} :
    a • v + c • w ∈ (F ∙ v) ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
  · obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
    have hcomb : a • v + c • w = t • v + (0 : F) • w := by rw [zero_smul, add_zero, ht]
    exact ((pairBasis_linearCombination_eq_iff hV hv hw).mp hcomb).2
  · rw [hc, zero_smul, add_zero]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v)

/-- Matrix criterion for `g • v = v` in `pairBasis hV hv hw`: column `0` equals `(1, 0)`. -/
theorem smul_fst_eq_self_iff_matrix (hV : Module.finrank F V = 2) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) {g : GeneralLinearGroup F V} :
    g • v = v ↔
      equivMatrixGL (pairBasis hV hv hw) g 0 0 = 1 ∧
        equivMatrixGL (pairBasis hV hv hw) g 1 0 = 0 := by
  conv_lhs => rw [smul_pairBasis_zero hV hv hw g]
  conv_lhs => rhs; rw [← one_smul F v, ← add_zero ((1 : F) • v), ← zero_smul F w]
  exact pairBasis_linearCombination_eq_iff hV hv hw

/-- Matrix criterion for `g` stabilizing `⟨v, hv⟩` in `nonzeroVectors F V` along
`pairBasis hV hv hw`. -/
theorem mem_stabilizer_nonzeroVectors_iff_matrix (hV : Module.finrank F V = 2) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) {g : GeneralLinearGroup F V} :
    g ∈ MulAction.stabilizer (GeneralLinearGroup F V) (⟨v, hv⟩ : nonzeroVectors F V) ↔
      equivMatrixGL (pairBasis hV hv hw) g 0 0 = 1 ∧
        equivMatrixGL (pairBasis hV hv hw) g 1 0 = 0 := by
  rw [mem_stabilizer_nonzeroVectors_iff, smul_fst_eq_self_iff_matrix hV hv hw]

/-- Matrix criterion for `g • w = w` in `pairBasis hV hv hw`: column `1` equals `(0, 1)`. -/
theorem smul_snd_eq_self_iff_matrix (hV : Module.finrank F V = 2) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) {g : GeneralLinearGroup F V} :
    g • w = w ↔
      equivMatrixGL (pairBasis hV hv hw) g 0 1 = 0 ∧
        equivMatrixGL (pairBasis hV hv hw) g 1 1 = 1 := by
  conv_lhs => rw [smul_pairBasis_one hV hv hw g]
  conv_lhs => rhs; rw [← one_smul F w, ← zero_add ((1 : F) • w), ← zero_smul F v]
  exact pairBasis_linearCombination_eq_iff hV hv hw

/-- Matrix criterion for stabilizing `w` in `nonzeroVectors F V` along `pairBasis hV hv hw`. -/
theorem mem_stabilizer_nonzeroVectors_snd_iff_matrix (hV : Module.finrank F V = 2) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) {g : GeneralLinearGroup F V} :
    g ∈ MulAction.stabilizer (GeneralLinearGroup F V)
        (⟨w, fun hw0 ↦ hw (hw0 ▸ Submodule.zero_mem _)⟩ : nonzeroVectors F V) ↔
      equivMatrixGL (pairBasis hV hv hw) g 0 1 = 0 ∧
        equivMatrixGL (pairBasis hV hv hw) g 1 1 = 1 := by
  rw [mem_stabilizer_nonzeroVectors_iff, smul_snd_eq_self_iff_matrix hV hv hw]

/-- In `pairBasis hV hv hw`, `g` stabilizes the line `F ∙ w` iff its `(0, 1)` matrix entry
vanishes. -/
theorem mem_submoduleStabilizer_span_iff_matrix (hV : Module.finrank F V = 2) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) {g : GeneralLinearGroup F V} :
    g ∈ submoduleStabilizer (F ∙ w) ↔
      equivMatrixGL (pairBasis hV hv hw) g 0 1 = 0 := by
  rw [mem_submoduleStabilizer_iff_mapsTo]
  refine ⟨fun h ↦ ?_, fun h01 x hx ↦ ?_⟩
  · have hgw : g • w ∈ F ∙ w := h w (Submodule.mem_span_singleton_self w)
    rw [smul_pairBasis_one hV hv hw g] at hgw
    exact (pairBasis_mem_span_snd_iff hV hv hw).mp hgw
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change g • (c • w) ∈ F ∙ w
    rw [smul_comm, smul_pairBasis_one hV hv hw g, h01, zero_smul, zero_add]
    exact Submodule.smul_mem _ c (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))

/-- In `pairBasis hV hv hw`, `g` stabilizes the line `F ∙ v` iff its `(1, 0)` matrix entry
vanishes. -/
theorem mem_submoduleStabilizer_span_fst_iff_matrix (hV : Module.finrank F V = 2) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) {g : GeneralLinearGroup F V} :
    g ∈ submoduleStabilizer (F ∙ v) ↔
      equivMatrixGL (pairBasis hV hv hw) g 1 0 = 0 := by
  rw [mem_submoduleStabilizer_iff_mapsTo]
  refine ⟨fun h ↦ ?_, fun h10 x hx ↦ ?_⟩
  · have hgv : g • v ∈ F ∙ v := h v (Submodule.mem_span_singleton_self v)
    rw [smul_pairBasis_zero hV hv hw g] at hgv
    exact (pairBasis_mem_span_fst_iff hV hv hw).mp hgv
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change g • (c • v) ∈ F ∙ v
    rw [smul_comm, smul_pairBasis_zero hV hv hw g, h10, zero_smul, add_zero]
    exact Submodule.smul_mem _ c (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

/-- In `pairBasis hV hv hw`, `g` belongs to `quotientFixingSubgroup (F ∙ w)` iff row `0` of its
matrix equals `(1, 0)`. -/
theorem mem_quotientFixingSubgroup_span_iff_matrix (hV : Module.finrank F V = 2) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) {g : GeneralLinearGroup F V} :
    g ∈ quotientFixingSubgroup (F ∙ w) ↔
      equivMatrixGL (pairBasis hV hv hw) g 0 0 = 1 ∧
        equivMatrixGL (pairBasis hV hv hw) g 0 1 = 0 := by
  rw [mem_quotientFixingSubgroup_iff]
  refine ⟨fun hg ↦ ?_, fun ⟨h00, h01⟩ x ↦ ?_⟩
  · have hgv : (equivMatrixGL (pairBasis hV hv hw) g 0 0 - 1) • v +
        equivMatrixGL (pairBasis hV hv hw) g 1 0 • w ∈ F ∙ w := by
      have h1 : g • v - v ∈ F ∙ w := hg v
      rw [smul_pairBasis_zero hV hv hw g] at h1
      have h2 : equivMatrixGL (pairBasis hV hv hw) g 0 0 • v +
          equivMatrixGL (pairBasis hV hv hw) g 1 0 • w - v =
        (equivMatrixGL (pairBasis hV hv hw) g 0 0 - 1) • v +
          equivMatrixGL (pairBasis hV hv hw) g 1 0 • w := by module
      rwa [← h2]
    have hgw : equivMatrixGL (pairBasis hV hv hw) g 0 1 • v +
        (equivMatrixGL (pairBasis hV hv hw) g 1 1 - 1) • w ∈ F ∙ w := by
      have h1 : g • w - w ∈ F ∙ w := hg w
      rw [smul_pairBasis_one hV hv hw g] at h1
      have h2 : equivMatrixGL (pairBasis hV hv hw) g 0 1 • v +
          equivMatrixGL (pairBasis hV hv hw) g 1 1 • w - w =
        equivMatrixGL (pairBasis hV hv hw) g 0 1 • v +
          (equivMatrixGL (pairBasis hV hv hw) g 1 1 - 1) • w := by module
      rwa [← h2]
    exact ⟨sub_eq_zero.mp ((pairBasis_mem_span_snd_iff hV hv hw).mp hgv),
      (pairBasis_mem_span_snd_iff hV hv hw).mp hgw⟩
  · let b := pairBasis hV hv hw
    have hx := b.sum_repr x
    rw [Fin.sum_univ_two, pairBasis_zero, pairBasis_one] at hx
    rw [← hx, map_add, map_smul, map_smul]
    change b.repr x 0 • (g • v) + b.repr x 1 • (g • w) - (b.repr x 0 • v + b.repr x 1 • w) ∈ F ∙ w
    rw [smul_pairBasis_zero hV hv hw g, smul_pairBasis_one hV hv hw g, h00, h01, one_smul,
      zero_smul, zero_add]
    have hsimp : b.repr x 0 • (v + equivMatrixGL b g 1 0 • w) +
        b.repr x 1 • (equivMatrixGL b g 1 1 • w) - (b.repr x 0 • v + b.repr x 1 • w) =
        (b.repr x 0 * equivMatrixGL b g 1 0 +
          b.repr x 1 * (equivMatrixGL b g 1 1 - 1)) • w := by
      module
    rw [hsimp]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)

/-- Explicit action of `g ∈ quotientFixingSubgroup (F ∙ w)` on `pairBasis hV hv hw`:
`g • v = v + M 1 0 • w` and `g • w = (det g : F) • w`. -/
theorem smul_of_mem_quotientFixingSubgroup_span (hV : Module.finrank F V = 2) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) {g : GeneralLinearGroup F V}
    (hg : g ∈ quotientFixingSubgroup (F ∙ w)) :
    g • v = v + equivMatrixGL (pairBasis hV hv hw) g 1 0 • w ∧
      g • w = (det g : F) • w := by
  rcases (mem_quotientFixingSubgroup_span_iff_matrix hV hv hw).mp hg with ⟨h00, h01⟩
  have hdet : (det g : F) = equivMatrixGL (pairBasis hV hv hw) g 1 1 := by
    rw [← det_equivMatrixGL (pairBasis hV hv hw) g, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, h00, h01, one_mul, zero_mul, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [smul_pairBasis_zero hV hv hw g, h00, one_smul]
  · rw [smul_pairBasis_one hV hv hw g, h01, zero_smul, zero_add, hdet]

private lemma exists_ne_zero_and_notMem_span_of_finrank_two (hV : Module.finrank F V = 2)
    {w : V} (hw : w ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ w ∉ F ∙ v := by
  have : Module.Finite F V := Module.finite_of_finrank_pos (by omega)
  have hlt : (F ∙ w) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hfr : Module.finrank F ↥(F ∙ w) = Module.finrank F ↥(⊤ : Submodule F V) := by
      rw [htop]
    rw [finrank_span_singleton hw, finrank_top, hV] at hfr
    omega
  obtain ⟨v, -, hvw⟩ := IsConcreteLE.exists_of_lt hlt
  have hv : v ≠ 0 := fun hv0 ↦ hvw (hv0 ▸ Submodule.zero_mem _)
  refine ⟨v, hv, fun hwv ↦ hvw ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwv
  have hc0 : c ≠ 0 := fun hc0 ↦ hw (by rw [← hc, hc0, zero_smul])
  rw [Submodule.mem_span_singleton]
  exact ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc0]⟩

/-- Over any field `F` (finite or infinite), if `Module.finrank F V = 2` and `w ≠ 0`, every
automorphism `g ∈ quotientFixingSubgroup (F ∙ w)` fixes at least one nonzero vector `u ∈ V`. -/
theorem exists_ne_zero_smul_eq_self_of_mem_quotientFixingSubgroup (hV : Module.finrank F V = 2)
    {w : V} (hw : w ≠ 0) {g : GeneralLinearGroup F V}
    (hg : g ∈ quotientFixingSubgroup (F ∙ w)) :
    ∃ u : V, u ≠ 0 ∧ g • u = u := by
  obtain ⟨v, hv, hwv⟩ := exists_ne_zero_and_notMem_span_of_finrank_two hV hw
  rcases smul_of_mem_quotientFixingSubgroup_span hV hv hwv hg with ⟨hgv, hgw⟩
  by_cases hd : (det g : F) = 1
  · exact ⟨w, hw, by rw [hgw, hd, one_smul]⟩
  · have h1d : 1 - (det g : F) ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
    let c : F := equivMatrixGL (pairBasis hV hv hwv) g 1 0 / (1 - (det g : F))
    refine ⟨v + c • w, ?_, ?_⟩
    · intro h0
      have hcomb : (1 : F) • v + c • w = (0 : F) • v + (0 : F) • w := by
        simpa using h0
      exact one_ne_zero (((pairBasis_linearCombination_eq_iff hV hv hwv).mp hcomb).1)
    · change (g : V →ₗ[F] V) (v + c • w) = v + c • w
      rw [map_add, map_smul]
      change g • v + c • (g • w) = v + c • w
      rw [hgv, hgw, smul_smul, add_assoc, ← add_smul]
      congr 2
      have hmul : equivMatrixGL (pairBasis hV hv hwv) g 1 0 + c * (det g : F) = c := by
        dsimp only [c]
        field_simp [h1d]
        ring
      exact hmul

/-- Over any field `F` (finite or infinite), if `Module.finrank F V = 2` and `w ≠ 0`, any two
automorphisms `g₁, g₂ ∈ quotientFixingSubgroup (F ∙ w)` agree at some nonzero vector `u ∈ V`. -/
theorem exists_ne_zero_smul_eq_of_mem_quotientFixingSubgroup (hV : Module.finrank F V = 2)
    {w : V} (hw : w ≠ 0) {g₁ g₂ : GeneralLinearGroup F V}
    (hg₁ : g₁ ∈ quotientFixingSubgroup (F ∙ w))
    (hg₂ : g₂ ∈ quotientFixingSubgroup (F ∙ w)) :
    ∃ u : V, u ≠ 0 ∧ g₁ • u = g₂ • u := by
  have hg : g₂⁻¹ * g₁ ∈ quotientFixingSubgroup (F ∙ w) :=
    (quotientFixingSubgroup (F ∙ w)).mul_mem ((quotientFixingSubgroup (F ∙ w)).inv_mem hg₂) hg₁
  obtain ⟨u, hu0, hfix⟩ := exists_ne_zero_smul_eq_self_of_mem_quotientFixingSubgroup hV hw hg
  refine ⟨u, hu0, ?_⟩
  calc g₁ • u = (g₂ * (g₂⁻¹ * g₁)) • u := by rw [mul_inv_cancel_left]
    _ = g₂ • ((g₂⁻¹ * g₁) • u) := mul_smul _ _ _
    _ = g₂ • u := by rw [hfix]

/-! ## 3. Intermediate Subgroup Bijection and Finite-Field Cardinality -/

private def lowerTriangularRowZeroOneGL (a : F) (u : Fˣ) :
    Matrix.GeneralLinearGroup (Fin 2) F where
  val := !![1, 0; a, (u : F)]
  inv := !![1, 0; -((u⁻¹ : Fˣ) : F) * a, ((u⁻¹ : Fˣ) : F)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← mul_assoc]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma det_lowerTriangularRowZeroOneGL (a : F) (u : Fˣ) :
    Matrix.GeneralLinearGroup.det (lowerTriangularRowZeroOneGL a u) = u := by
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, lowerTriangularRowZeroOneGL, Matrix.det_fin_two]
  simp

/-- For `Module.finrank F V = 2` and `slSubgroup F V ≤ G`, the subgroup
`(quotientFixingSubgroup (F ∙ w)).subgroupOf G` is in bijection with
`F × G.map (det (R := F) (M := V))` via `g ↦ (M 1 0, det g)` in `pairBasis hV hv hw`. -/
noncomputable def quotientFixingSpanEquivProdDet (hV : Module.finrank F V = 2)
    {G : Subgroup (GeneralLinearGroup F V)} (hG : slSubgroup F V ≤ G) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) :
    (quotientFixingSubgroup (F ∙ w)).subgroupOf G ≃
      F × G.map (det (R := F) (M := V)) where
  toFun x := (equivMatrixGL (pairBasis hV hv hw) x.1.1 1 0,
    ⟨det x.1.1, Subgroup.mem_map_of_mem _ x.1.2⟩)
  invFun p :=
    let g := (equivMatrixGL (pairBasis hV hv hw)).symm
      (lowerTriangularRowZeroOneGL p.1 p.2.1)
    have hdet : det g = p.2.1 := by
      rw [← det_equivMatrixGL (pairBasis hV hv hw) g, MulEquiv.apply_symm_apply,
        det_lowerTriangularRowZeroOneGL]
    have hgG : g ∈ G := mem_of_det_mem_map_det hG (hdet ▸ p.2.2)
    have hgQ : g ∈ quotientFixingSubgroup (F ∙ w) := by
      rw [mem_quotientFixingSubgroup_span_iff_matrix hV hv hw, MulEquiv.apply_symm_apply]
      exact ⟨rfl, rfl⟩
    ⟨⟨g, hgG⟩, hgQ⟩
  left_inv x := by
    have hxQ : x.1.1 ∈ quotientFixingSubgroup (F ∙ w) := x.2
    rcases (mem_quotientFixingSubgroup_span_iff_matrix hV hv hw).mp hxQ with ⟨h00, h01⟩
    have h11 : (equivMatrixGL (pairBasis hV hv hw) x.1.1 : Matrix (Fin 2) (Fin 2) F) 1 1 =
        (det x.1.1 : F) := by
      rw [← det_equivMatrixGL (pairBasis hV hv hw) x.1.1,
        Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h00, h01]
      ring
    have hmat : lowerTriangularRowZeroOneGL
        (equivMatrixGL (pairBasis hV hv hw) x.1.1 1 0) (det x.1.1) =
        equivMatrixGL (pairBasis hV hv hw) x.1.1 := by
      ext i j
      fin_cases i <;> fin_cases j
      · exact h00.symm
      · exact h01.symm
      · rfl
      · exact h11.symm
    ext1
    ext1
    dsimp only
    rw [hmat, MulEquiv.symm_apply_apply]
  right_inv p := by
    ext1
    · dsimp only
      rw [MulEquiv.apply_symm_apply]
      rfl
    · ext1
      dsimp only
      rw [← det_equivMatrixGL (pairBasis hV hv hw), MulEquiv.apply_symm_apply,
        det_lowerTriangularRowZeroOneGL]

@[simp]
theorem fst_quotientFixingSpanEquivProdDet_apply (hV : Module.finrank F V = 2)
    {G : Subgroup (GeneralLinearGroup F V)} (hG : slSubgroup F V ≤ G) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) (x : (quotientFixingSubgroup (F ∙ w)).subgroupOf G) :
    (quotientFixingSpanEquivProdDet hV hG hv hw x).1 =
      equivMatrixGL (pairBasis hV hv hw) x.1.1 1 0 := by
  rfl

@[simp]
theorem snd_quotientFixingSpanEquivProdDet_apply (hV : Module.finrank F V = 2)
    {G : Subgroup (GeneralLinearGroup F V)} (hG : slSubgroup F V ≤ G) {v w : V}
    (hv : v ≠ 0) (hw : w ∉ F ∙ v) (x : (quotientFixingSubgroup (F ∙ w)).subgroupOf G) :
    ((quotientFixingSpanEquivProdDet hV hG hv hw x).2 : Fˣ) = det x.1.1 := by
  rfl

/-- Over any field `F` with `Module.finrank F V = 2`, `slSubgroup F V ≤ G`, and `w ≠ 0`, the
intersection `(quotientFixingSubgroup (F ∙ w)).subgroupOf G` has `Nat.card` equal to
`|F| * |G.map det|`. -/
theorem natCard_quotientFixing_comap_span_fin_two (hV : Module.finrank F V = 2)
    {G : Subgroup (GeneralLinearGroup F V)} (hG : slSubgroup F V ≤ G) {w : V} (hw : w ≠ 0) :
    Nat.card ((quotientFixingSubgroup (F ∙ w)).subgroupOf G) =
      Nat.card F * Nat.card (G.map (det (R := F) (M := V))) := by
  obtain ⟨v, hv, hwv⟩ := exists_ne_zero_and_notMem_span_of_finrank_two hV hw
  rw [Nat.card_congr (quotientFixingSpanEquivProdDet hV hG hv hwv), Nat.card_prod]

end RankTwoField

/-! ## 4. Concrete Strict Three-Step Chain Witness on `Fin 2 → ZMod 5` -/

section ZModFiveChainWitness

/-- The second coordinate line `(ZMod 5) ∙ e₁` inside `Fin 2 → ZMod 5`. -/
noncomputable def zmodFiveSecondLine : Submodule (ZMod 5) (Fin 2 → ZMod 5) :=
  (ZMod 5) ∙ (Pi.basisFun (ZMod 5) (Fin 2) 1)

/-- Definitional unfolding of `zmodFiveSecondLine`. -/
theorem zmodFiveSecondLine_def :
    zmodFiveSecondLine = (ZMod 5) ∙ (Pi.basisFun (ZMod 5) (Fin 2) 1) := by
  rfl

/-- On `Fin 2 → ZMod 5` with `W = zmodFiveSecondLine`, the ambient image of `unipotentRadical W` is
strictly contained in `quotientFixingSubgroup W`. -/
theorem unipotentRadical_map_lt_quotientFixingSubgroup_zmod_five :
    (unipotentRadical zmodFiveSecondLine).map (submoduleStabilizer zmodFiveSecondLine).subtype <
      quotientFixingSubgroup zmodFiveSecondLine := by
  refine lt_of_le_of_ne (unipotentRadical_map_le_quotientFixingSubgroup _) fun hEq ↦ ?_
  let b := Pi.basisFun (ZMod 5) (Fin 2)
  let u : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let g := detSection b 1 u
  have hgQ : g ∈ quotientFixingSubgroup zmodFiveSecondLine := by
    rw [mem_quotientFixingSubgroup_iff, zmodFiveSecondLine_def]
    intro x
    have hx : x = x 0 • b 0 + x 1 • b 1 := by
      ext i
      fin_cases i <;> simp [b]
    have hdiff : (g : (Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) x - x = x 1 • b 1 := by
      conv_lhs => rw [hx]
      rw [map_add, map_smul, map_smul]
      change x 0 • (detSection b 1 u : Module.End (ZMod 5) _) (b 0) +
        x 1 • (detSection b 1 u : Module.End (ZMod 5) _) (b 1) - (x 0 • b 0 + x 1 • b 1) = _
      rw [detSection_apply_basis_ne b 1 u (zero_ne_one' (Fin 2)),
        detSection_apply_basis_self b 1 u]
      change x 0 • b 0 + x 1 • ((2 : ZMod 5) • b 1) - (x 0 • b 0 + x 1 • b 1) = x 1 • b 1
      ext i
      fin_cases i
      · simp [b]
      · simp [b]; ring
    rw [hdiff]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hgU : g ∉ (unipotentRadical zmodFiveSecondLine).map
      (submoduleStabilizer zmodFiveSecondLine).subtype := by
    rintro ⟨p, hp, hpg⟩
    have hmem1 : b 1 ∈ zmodFiveSecondLine := by
      rw [zmodFiveSecondLine_def]
      exact Submodule.mem_span_singleton_self _
    have hfix := (mem_unipotentRadical_iff.mp hp).1 (b 1) hmem1
    rw [Subgroup.coe_subtype] at hpg
    rw [hpg] at hfix
    have h1 := congrFun (hfix.symm.trans (detSection_apply_basis_self b 1 u)) 1
    simp only [b, u, Pi.basisFun_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one] at h1
    exact absurd h1 (by decide)
  exact hgU (hEq ▸ hgQ)

/-- On `Fin 2 → ZMod 5` with `W = zmodFiveSecondLine`, `quotientFixingSubgroup W` is strictly
contained in `submoduleStabilizer W`. -/
theorem quotientFixingSubgroup_lt_submoduleStabilizer_zmod_five :
    quotientFixingSubgroup zmodFiveSecondLine < submoduleStabilizer zmodFiveSecondLine := by
  refine lt_of_le_of_ne (quotientFixingSubgroup_le_submoduleStabilizer _) fun hEq ↦ ?_
  let b := Pi.basisFun (ZMod 5) (Fin 2)
  let u : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let g := detSection b 0 u
  have hgP : g ∈ submoduleStabilizer zmodFiveSecondLine := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [mem_submoduleStabilizer_iff_mapsTo]
    intro x hx
    rw [zmodFiveSecondLine_def] at hx ⊢
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul]
    change c • (detSection b 0 u : Module.End (ZMod 5) _) (b 1) ∈ (ZMod 5) ∙ b 1
    rw [detSection_apply_basis_ne b 0 u (one_ne_zero' (Fin 2))]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  have hgQ : g ∉ quotientFixingSubgroup zmodFiveSecondLine := by
    rw [mem_quotientFixingSubgroup_iff, zmodFiveSecondLine_def]
    intro hall
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hall (b 0))
    have hc0 := congrFun hc 0
    have hself : (g : (Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 2 → ZMod 5)) (b 0) = (2 : ZMod 5) • b 0 :=
      detSection_apply_basis_self b 0 u
    rw [hself] at hc0
    simp only [b, Pi.basisFun_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (zero_ne_one' (Fin 2)), Pi.single_eq_same, smul_eq_mul, mul_zero,
      mul_one] at hc0
    exact absurd hc0 (by decide)
  exact hgQ (hEq.symm ▸ hgP)

/-- Existential witness on `Fin 2 → ZMod 5` exhibiting a one-dimensional subspace `W` for which
both inclusions `(unipotentRadical W).map _ < quotientFixingSubgroup W < submoduleStabilizer W`
are strict. -/
theorem exists_strict_parabolic_quotientFixing_chain_zmod_five :
    ∃ W : Submodule (ZMod 5) (Fin 2 → ZMod 5),
      (unipotentRadical W).map (submoduleStabilizer W).subtype < quotientFixingSubgroup W ∧
        quotientFixingSubgroup W < submoduleStabilizer W :=
  ⟨zmodFiveSecondLine, unipotentRadical_map_lt_quotientFixingSubgroup_zmod_five,
    quotientFixingSubgroup_lt_submoduleStabilizer_zmod_five⟩

end ZModFiveChainWitness

end LinearMap.GeneralLinearGroup
