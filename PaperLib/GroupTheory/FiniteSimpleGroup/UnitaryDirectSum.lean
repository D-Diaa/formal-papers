module

public import PaperLib.GroupTheory.FiniteSimpleGroup.UnitarySubspaces
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Isotropic Lines, Witt Transitivity on Lines, and Unitary Direct-Sum Proportion Bounds

Line enumeration, isotropic Witt transitivity, double-counting direct-sum bounds, and exact
rational proportion estimates for complementary nondegenerate subspace decompositions $V = U \oplus
U'$ in finite-dimensional nondegenerate Hermitian spaces $(V, \Phi)$ over a finite field $E$ with
quadratic involution $\sigma = \mathrm{star}$ of fixed field size $q$, proved under standard Lean
axioms:
- Isotropic 1-subspaces `SingerCycle.unitaryIsotropicLines`, bridge to
  `Aschbacher.IsTotallyIsotropicSubspace`, disjoint partition of 1-subspaces into
  `SingerCycle.unitaryNondegenerateSubspaces Φ 1` and `SingerCycle.unitaryIsotropicLines Φ`, and
  exact enumeration (`SingerCycle.natCard_unitaryNondegenerateSubspaces_one`,
  `SingerCycle.natCard_unitaryIsotropicLines`, and partition identity into `qBinom`).
- Isotropic Witt transitivity (`SingerCycle.exists_hermitianUnitary_map_eq_isotropic`) via
  hyperbolic 2-plane completion using `relTrace_surjective`.
- Union bound over 1-subspaces in `U` and transitive double counting
  (`SingerCycle.unitary_directSum_proportion_ge_bound`), yielding the explicit lower bound
  `1 - (T₁ + T₂) ≤ ρ` on the proportion `ρ` of nondegenerate `e'`-subspaces `U'` complementary to
  a fixed nondegenerate `e`-subspace `U` when `dim V = e + e'`.
- Sharp rational estimates `T₁ + T₂ ≤ 2 / q ^ 2` for all `q ≥ 2`, `e, e' ≥ 1` and
  `T₁ + T₂ ≤ 9 / (5 * q ^ 2)` whenever `(e, e', q) ≠ (1, 1, 2)`
  (`SingerCycle.unitary_directSum_proportion_ge_two`,
  `SingerCycle.unitary_directSum_proportion_ge_nine_fifths`, and sharpness witness
  `SingerCycle.unitaryDirectSumTerm_sum_one_one_two`).

## Main declarations

* `SingerCycle.unitaryIsotropicLines`,
  `SingerCycle.unitaryIsotropicLines_iff_isTotallyIsotropicSubspace`,
  `SingerCycle.disjoint_unitaryNondegenerateSubspaces_one_unitaryIsotropicLines`,
  `SingerCycle.mem_unitaryNondegenerateSubspaces_one_or_unitaryIsotropicLines`.
* `SingerCycle.unitaryNondegenerateLineCount`, `SingerCycle.unitaryIsotropicLineCount`,
  `SingerCycle.natCard_unitaryNondegenerateSubspaces_one`,
  `SingerCycle.natCard_unitaryIsotropicLines`,
  `SingerCycle.natCard_unitaryNondegenerateSubspaces_one_add_unitaryIsotropicLines`.
* `SingerCycle.exists_hermitianUnitary_map_eq_isotropic`.
* `SingerCycle.unitaryDirectSumNondegTerm`, `SingerCycle.unitaryDirectSumIsoTerm`,
  `SingerCycle.unitary_directSum_proportion_ge_bound`.
* `SingerCycle.unitaryDirectSumTerm_sum_le_two_div_sq`,
  `SingerCycle.unitaryDirectSumTerm_sum_le_nine_div_five_sq`,
  `SingerCycle.unitary_directSum_proportion_ge_two`,
  `SingerCycle.unitary_directSum_proportion_ge_nine_fifths`,
  `SingerCycle.unitaryDirectSumTerm_sum_one_one_two`.
-/

public section

namespace SingerCycle

/-! ### 1. Isotropic Lines, 1-Subspace Counts, and Isotropic Witt Transitivity -/

section LinesAndTransitivity

variable {E V : Type*} [Field E] [StarRing E] [AddCommGroup V] [Module E V]

/-- The set of isotropic 1-dimensional subspaces (lines `L` with `Φ u u = 0` for all `u ∈ L`). -/
def unitaryIsotropicLines (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) : Set (Submodule E V) :=
  {L | Module.finrank E L = 1 ∧ ∀ u ∈ L, Φ u u = 0}

/-- Definitional characterization of `SingerCycle.unitaryIsotropicLines`. -/
theorem unitaryIsotropicLines_def (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) :
    unitaryIsotropicLines Φ = {L : Submodule E V | Module.finrank E L = 1 ∧ ∀ u ∈ L, Φ u u = 0} :=
  by rfl

@[simp, grind =]
theorem mem_unitaryIsotropicLines_iff {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    {L : Submodule E V} :
    L ∈ unitaryIsotropicLines Φ ↔ Module.finrank E L = 1 ∧ ∀ u ∈ L, Φ u u = 0 := Iff.rfl

omit [StarRing E] in
private lemma mem_span_singleton_of_finrank_eq_one {L : Submodule E V}
    (hL : Module.finrank E L = 1) {u : V} (huL : u ∈ L) (hu0 : u ≠ 0) : E ∙ u = L :=
  let _ : Module.Finite E L := Module.finite_of_finrank_pos (R := E) (M := L) (by omega)
  Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem u L).mpr huL)
    (by rw [finrank_span_singleton hu0, hL])

/-- A 1-dimensional subspace is isotropic in `unitaryIsotropicLines Φ` if and only if it is
totally isotropic for `(u, v) ↦ Φ u v`. -/
theorem unitaryIsotropicLines_iff_isTotallyIsotropicSubspace
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} {L : Submodule E V} :
    L ∈ unitaryIsotropicLines Φ ↔
      Module.finrank E L = 1 ∧ Aschbacher.IsTotallyIsotropicSubspace (fun u v ↦ Φ u v) L := by
  constructor
  · rintro ⟨hdim, hiso⟩
    refine ⟨hdim, fun u hu v hv ↦ ?_⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hspan : E ∙ u = L := mem_span_singleton_of_finrank_eq_one hdim hu hu0
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hv)
      change Φ u (c • u) = 0
      rw [LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, hiso u hu, mul_zero]
  · exact fun ⟨hdim, htot⟩ ↦ ⟨hdim, fun u hu ↦ htot u hu u hu⟩

/-- A 1-dimensional subspace `L` is nondegenerate iff it contains a non-isotropic vector. -/
theorem mem_unitaryNondegenerateSubspaces_one_iff {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    {L : Submodule E V} :
    L ∈ unitaryNondegenerateSubspaces Φ 1 ↔ Module.finrank E L = 1 ∧ ∃ u ∈ L, Φ u u ≠ 0 := by
  rw [mem_unitaryNondegenerateSubspaces_iff]
  constructor
  · rintro ⟨hdim, hnd⟩
    refine ⟨hdim, ?_⟩
    have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := E) (M := L) (by omega)
    obtain ⟨⟨u, huL⟩, hu_ne⟩ := exists_ne (0 : L)
    have hu0 : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
    by_contra hall
    push Not at hall
    have hzero : (⟨u, huL⟩ : L) = 0 := hnd ⟨u, huL⟩ fun ⟨v, hvL⟩ ↦ by
      have hspan : E ∙ u = L := mem_span_singleton_of_finrank_eq_one hdim huL hu0
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hvL)
      rw [hermitianRestrict_apply, LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul,
        hall u huL, mul_zero]
    exact hu_ne hzero
  · rintro ⟨hdim, u, huL, huu⟩
    refine ⟨hdim, fun ⟨x, hxL⟩ hx ↦ Subtype.ext ?_⟩
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at huu
    have hspan : E ∙ u = L := mem_span_singleton_of_finrank_eq_one hdim huL hu0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hxL)
    have h0 := hx ⟨u, huL⟩
    rw [hermitianRestrict_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
    have hc : c = 0 := (mul_eq_zero.mp h0).resolve_right huu
    change c • u = 0
    rw [hc, zero_smul]

/-- Nondegenerate 1-subspaces and isotropic 1-subspaces are disjoint. -/
theorem disjoint_unitaryNondegenerateSubspaces_one_unitaryIsotropicLines
    (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) :
    Disjoint (unitaryNondegenerateSubspaces Φ 1) (unitaryIsotropicLines Φ) := by
  rw [Set.disjoint_left]
  intro L hnd hiso
  obtain ⟨_, u, huL, huu⟩ := mem_unitaryNondegenerateSubspaces_one_iff.mp hnd
  exact huu ((mem_unitaryIsotropicLines_iff.mp hiso).2 u huL)

/-- Every 1-dimensional subspace is either nondegenerate or isotropic. -/
theorem mem_unitaryNondegenerateSubspaces_one_or_unitaryIsotropicLines
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} {L : Submodule E V} (hL : Module.finrank E L = 1) :
    L ∈ unitaryNondegenerateSubspaces Φ 1 ∨ L ∈ unitaryIsotropicLines Φ := by
  by_cases h : ∃ u ∈ L, Φ u u ≠ 0
  · exact Or.inl (mem_unitaryNondegenerateSubspaces_one_iff.mpr ⟨hL, h⟩)
  · push Not at h
    exact Or.inr (mem_unitaryIsotropicLines_iff.mpr ⟨hL, h⟩)

private lemma hyperbolicPair_linearIndependent (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) {u v : V}
    (huu : Φ u u = 0) (huv : Φ u v = 1) (hvu : Φ v u = 1) (hvv : Φ v v = 0) :
    LinearIndependent E ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have h0 := congrArg (fun x ↦ Φ x v) hc
  have h1 := congrArg (fun x ↦ Φ x u) hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, huv, hvv, huu, hvu, map_zero, LinearMap.zero_apply,
    mul_zero, mul_one, add_zero, zero_add] at h0 h1
  intro i
  fin_cases i <;> assumption

private lemma hyperbolicPlane_separatingLeft (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) {u v : V}
    (huu : Φ u u = 0) (huv : Φ u v = 1) (hvu : Φ v u = 1) (hvv : Φ v v = 0) :
    (hermitianRestrict Φ (Submodule.span E (Set.range ![u, v]))).SeparatingLeft := by
  intro x hx
  refine Subtype.ext ?_
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp x.2
  rw [Fin.sum_univ_two] at hc
  have h0 := hx ⟨v, Submodule.subset_span ⟨1, rfl⟩⟩
  have h1 := hx ⟨u, Submodule.subset_span ⟨0, rfl⟩⟩
  rw [hermitianRestrict_apply, ← hc] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, huv, hvv, huu, hvu, mul_zero, mul_one, add_zero,
    zero_add] at h0 h1
  rw [← hc, h0, h1, zero_smul, zero_smul, add_zero]
  rfl

/-- **Witt transitivity on isotropic lines**: any two isotropic 1-subspaces lie in the same
`hermitianUnitarySubgroup Φ`-orbit. -/
theorem exists_hermitianUnitary_map_eq_isotropic [Finite E]
    [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)] [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {L₁ L₂ : Submodule E V} (hL₁ : L₁ ∈ unitaryIsotropicLines Φ)
    (hL₂ : L₂ ∈ unitaryIsotropicLines Φ) :
    ∃ g ∈ hermitianUnitarySubgroup Φ, L₁.map (g : V →ₗ[E] V) = L₂ := by
  have makePair (L : Submodule E V) (hL : L ∈ unitaryIsotropicLines Φ) :
      ∃ u v : V, E ∙ u = L ∧ Φ u u = 0 ∧ Φ u v = 1 ∧ Φ v u = 1 ∧ Φ v v = 0 := by
    obtain ⟨hdim, hiso⟩ := mem_unitaryIsotropicLines_iff.mp hL
    have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := E) (M := L) (by omega)
    obtain ⟨⟨u, huL⟩, hu_ne⟩ := exists_ne (0 : L)
    have hu0 : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
    have huu : Φ u u = 0 := hiso u huL
    have hex : ∃ w : V, Φ u w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu0 (hND u hall)
    obtain ⟨w, hwu⟩ := hex
    let z : V := (star (Φ u w))⁻¹ • w
    have huz : Φ u z = 1 := by
      simp only [z, LinearMap.map_smulₛₗ, smul_eq_mul]
      rw [map_inv₀ (starRingEnd E), starRingEnd_apply, star_star, inv_mul_cancel₀ hwu]
    have hzu : Φ z u = 1 := by
      have h := hHerm.eq z u
      simp only [LinearMap.flip_apply, starRingEnd_apply, huz, star_one] at h
      exact h.symm
    have hz_mem : Φ z z ∈ (starRingEnd E).eqLocusField (RingHom.id E) := by
      rw [RingHom.mem_eqLocusField, RingHom.id_apply]
      have h := hHerm.eq z z
      simpa only [LinearMap.flip_apply] using h
    obtain ⟨α, hα⟩ :=
      FiniteField.IsQuadraticInvolution.relTrace_surjective (σ := starRingEnd E) ⟨Φ z z, hz_mem⟩
    have hα_val : α + star α = Φ z z := by
      simpa [RingHom.coe_relTrace_apply, starRingEnd_apply] using congrArg Subtype.val hα
    let v : V := z - α • u
    have huv : Φ u v = 1 := by
      simp only [v, map_sub, LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, huz, huu,
        mul_zero, sub_zero]
    have hvu : Φ v u = 1 := by
      have h := hHerm.eq v u
      simp only [LinearMap.flip_apply, starRingEnd_apply, huv, star_one] at h
      exact h.symm
    have hvv : Φ v v = 0 := by
      simp only [v, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
        LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, hzu, huz, huu, mul_one, mul_zero,
        sub_zero]
      rw [← hα_val]
      ring
    exact ⟨u, v, mem_span_singleton_of_finrank_eq_one hdim huL hu0, huu, huv, hvu, hvv⟩
  obtain ⟨u₁, v₁, hspan₁, huu₁, huv₁, hvu₁, hvv₁⟩ := makePair L₁ hL₁
  obtain ⟨u₂, v₂, hspan₂, huu₂, huv₂, hvu₂, hvv₂⟩ := makePair L₂ hL₂
  let f₁ : Fin 2 → V := ![u₁, v₁]
  let f₂ : Fin 2 → V := ![u₂, v₂]
  let P₁ := Submodule.span E (Set.range f₁)
  let P₂ := Submodule.span E (Set.range f₂)
  have hli₁ := hyperbolicPair_linearIndependent Φ huu₁ huv₁ hvu₁ hvv₁
  have hli₂ := hyperbolicPair_linearIndependent Φ huu₂ huv₂ hvu₂ hvv₂
  let bP₁ : Module.Basis (Fin 2) E P₁ := Module.Basis.span hli₁
  let bP₂ : Module.Basis (Fin 2) E P₂ := Module.Basis.span hli₂
  have hP₁ := hyperbolicPlane_separatingLeft Φ huu₁ huv₁ hvu₁ hvv₁
  have hP₂ := hyperbolicPlane_separatingLeft Φ huu₂ huv₂ hvu₂ hvv₂
  have hb₁0 : (bP₁ 0 : V) = u₁ := congrArg Subtype.val (Module.Basis.span_apply hli₁ 0)
  have hb₁1 : (bP₁ 1 : V) = v₁ := congrArg Subtype.val (Module.Basis.span_apply hli₁ 1)
  have hb₂0 : (bP₂ 0 : V) = u₂ := congrArg Subtype.val (Module.Basis.span_apply hli₂ 0)
  have hb₂1 : (bP₂ 1 : V) = v₂ := congrArg Subtype.val (Module.Basis.span_apply hli₂ 1)
  let W₁ := hermitianOrthogonal Φ P₁
  let W₂ := hermitianOrthogonal Φ P₂
  have hc₁ := isCompl_hermitianOrthogonal_of_separatingLeft hND hP₁
  have hc₂ := isCompl_hermitianOrthogonal_of_separatingLeft hND hP₂
  have hW₁ := separatingLeft_hermitianRestrict_orthogonal hND hP₁
  have hW₂ := separatingLeft_hermitianRestrict_orthogonal hND hP₂
  obtain ⟨bW₁', hbW₁'⟩ := exists_orthonormal_basis_hermitian (isSymm_hermitianRestrict hHerm W₁)
    hW₁
  obtain ⟨bW₂', hbW₂'⟩ := exists_orthonormal_basis_hermitian (isSymm_hermitianRestrict hHerm W₂)
    hW₂
  have hdimP₁ : Module.finrank E P₁ = 2 := by
    rw [Module.finrank_eq_card_basis bP₁, Fintype.card_fin]
  have hdimP₂ : Module.finrank E P₂ = 2 := by
    rw [Module.finrank_eq_card_basis bP₂, Fintype.card_fin]
  let k := Module.finrank E V - 2
  have hdimW₁ : Module.finrank E W₁ = k := by rw [hermitianOrthogonal_finrank hND P₁, hdimP₁]
  have hdimW₂ : Module.finrank E W₂ = k := by rw [hermitianOrthogonal_finrank hND P₂, hdimP₂]
  let bW₁ : Module.Basis (Fin k) E W₁ := bW₁'.reindex (finCongr hdimW₁)
  let bW₂ : Module.Basis (Fin k) E W₂ := bW₂'.reindex (finCongr hdimW₂)
  let eP : P₁ ≃ₗ[E] P₂ := bP₁.equiv bP₂ (Equiv.refl (Fin 2))
  let eW : W₁ ≃ₗ[E] W₂ := bW₁.equiv bW₂ (Equiv.refl (Fin k))
  let e₁ := Submodule.prodEquivOfIsCompl P₁ W₁ hc₁
  let e₂ := Submodule.prodEquivOfIsCompl P₂ W₂ hc₂
  let g : V ≃ₗ[E] V := (e₁.symm.trans (eP.prodCongr eW)).trans e₂
  have heP_form : ∀ x y : P₁, Φ (eP x).1 (eP y).1 = Φ x.1 y.1 := fun x y ↦ by
    rw [← bP₁.sum_repr x, ← bP₁.sum_repr y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hi : eP (bP₁ i) = bP₂ i := by simp [eP]
    have hj : eP (bP₁ j) = bP₂ j := by simp [eP]
    refine congrArg ((bP₁.repr x) i * ·) ?_
    rw [hi, hj]
    fin_cases i <;> fin_cases j <;>
      simp [hb₁0, hb₁1, hb₂0, hb₂1, huu₁, huv₁, hvu₁, hvv₁, huu₂, huv₂, hvu₂, hvv₂]
  have heW_form : ∀ x y : W₁, Φ (eW x).1 (eW y).1 = Φ x.1 y.1 := fun x y ↦ by
    rw [← bW₁.sum_repr x, ← bW₁.sum_repr y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, starRingEnd_apply, smul_eq_mul, Submodule.coe_sum,
      Submodule.coe_smul_of_tower]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hi : eW (bW₁ i) = bW₂ i := by simp [eW]
    have hj : eW (bW₁ j) = bW₂ j := by simp [eW]
    rw [hi, hj]
    have hbi := hbW₁' ((finCongr hdimW₁).symm i) ((finCongr hdimW₁).symm j)
    have hbj := hbW₂' ((finCongr hdimW₂).symm i) ((finCongr hdimW₂).symm j)
    rw [hermitianRestrict_apply] at hbi hbj
    have heq1 : bW₁ i = bW₁' ((finCongr hdimW₁).symm i) := by simp [bW₁]
    have heq2 : bW₁ j = bW₁' ((finCongr hdimW₁).symm j) := by simp [bW₁]
    have heq3 : bW₂ i = bW₂' ((finCongr hdimW₂).symm i) := by simp [bW₂]
    have heq4 : bW₂ j = bW₂' ((finCongr hdimW₂).symm j) := by simp [bW₂]
    rw [heq1, heq2, heq3, heq4, hbi, hbj]
    simp
  have hg_mem : g ∈ hermitianUnitarySubgroup Φ := fun x y ↦ by
    rcases hx_eq : e₁.symm x with ⟨px, wx⟩
    rcases hy_eq : e₁.symm y with ⟨py, wy⟩
    have hx : x = px.1 + wx.1 :=
      ((congrArg e₁ hx_eq).symm.trans (e₁.apply_symm_apply x)).symm
    have hy : y = py.1 + wy.1 :=
      ((congrArg e₁ hy_eq).symm.trans (e₁.apply_symm_apply y)).symm
    have hgx : g x = (eP px).1 + (eW wx).1 := by
      change e₂ (eP (e₁.symm x).1, eW (e₁.symm x).2) = _
      rw [hx_eq]; rfl
    have hgy : g y = (eP py).1 + (eW wy).1 := by
      change e₂ (eP (e₁.symm y).1, eW (e₁.symm y).2) = _
      rw [hy_eq]; rfl
    have hcross1 : Φ px.1 wy.1 = 0 :=
      (eq_zero_comm_of_isSymm hHerm).mpr (mem_hermitianOrthogonal_iff.mp wy.2 px.1 px.2)
    have hcross2 : Φ wx.1 py.1 = 0 := mem_hermitianOrthogonal_iff.mp wx.2 py.1 py.2
    have hcross3 : Φ (eP px).1 (eW wy).1 = 0 :=
      (eq_zero_comm_of_isSymm hHerm).mpr
        (mem_hermitianOrthogonal_iff.mp (eW wy).2 (eP px).1 (eP px).2)
    have hcross4 : Φ (eW wx).1 (eP py).1 = 0 :=
      mem_hermitianOrthogonal_iff.mp (eW wx).2 (eP py).1 (eP py).2
    rw [hgx, hgy, hx, hy]
    simp only [map_add, LinearMap.add_apply, hcross1, hcross2, hcross3, hcross4, add_zero, zero_add]
    rw [heP_form, heW_form]
  have hu₁_mem : u₁ ∈ P₁ := Submodule.subset_span ⟨0, rfl⟩
  have hsymm_u₁ : e₁.symm u₁ = (⟨u₁, hu₁_mem⟩, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left P₁ W₁ hc₁ ⟨u₁, hu₁_mem⟩
  have hgu₁ : g u₁ = u₂ := by
    change e₂ (eP (e₁.symm u₁).1, eW (e₁.symm u₁).2) = _
    rw [hsymm_u₁, map_zero]
    have h0 : (⟨u₁, hu₁_mem⟩ : P₁) = bP₁ 0 := Subtype.ext hb₁0.symm
    have hep : eP (bP₁ 0) = bP₂ 0 := by simp [eP]
    rw [h0, hep]
    change (bP₂ 0 : V) + (0 : W₂).1 = u₂
    rw [hb₂0, Submodule.coe_zero, add_zero]
  refine ⟨g, hg_mem, ?_⟩
  rw [← hspan₁, ← hspan₂, Submodule.map_span, Set.image_singleton]
  change E ∙ g u₁ = E ∙ u₂
  rw [hgu₁]

end LinesAndTransitivity

section LineCounting

variable {E V : Type*} [Field E] [Finite E] [StarRing E]
  [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- Closed-form real-valued count of nondegenerate 1-subspaces in dimension `d` over `F_{q^2}`:
`q ^ (d - 1) * (q ^ d - (-1) ^ d) / (q + 1)`. -/
noncomputable def unitaryNondegenerateLineCount (q : ℝ) (d : ℕ) : ℝ :=
  q ^ (d - 1) * (q ^ d - (-1 : ℝ) ^ d) / (q + 1)

/-- Definitional characterization of `SingerCycle.unitaryNondegenerateLineCount`. -/
theorem unitaryNondegenerateLineCount_def (q : ℝ) (d : ℕ) :
    unitaryNondegenerateLineCount q d = q ^ (d - 1) * (q ^ d - (-1 : ℝ) ^ d) / (q + 1) := by rfl

/-- Closed-form real-valued count of isotropic 1-subspaces in dimension `d` over `F_{q^2}`:
`(q ^ d - (-1) ^ d) * (q ^ (d - 1) - (-1) ^ (d - 1)) / (q ^ 2 - 1)`. -/
noncomputable def unitaryIsotropicLineCount (q : ℝ) (d : ℕ) : ℝ :=
  (q ^ d - (-1 : ℝ) ^ d) * (q ^ (d - 1) - (-1 : ℝ) ^ (d - 1)) / (q ^ 2 - 1)

/-- Definitional characterization of `SingerCycle.unitaryIsotropicLineCount`. -/
theorem unitaryIsotropicLineCount_def (q : ℝ) (d : ℕ) :
    unitaryIsotropicLineCount q d =
      (q ^ d - (-1 : ℝ) ^ d) * (q ^ (d - 1) - (-1 : ℝ) ^ (d - 1)) / (q ^ 2 - 1) := by rfl

@[simp, grind =]
theorem unitaryIsotropicLineCount_zero (q : ℝ) : unitaryIsotropicLineCount q 0 = 0 := by
  simp [unitaryIsotropicLineCount_def]

@[simp, grind =]
theorem unitaryIsotropicLineCount_one (q : ℝ) : unitaryIsotropicLineCount q 1 = 0 := by
  simp [unitaryIsotropicLineCount_def]

/-- Exact integer relation
`|unitaryNondegenerateSubspaces Φ 1| * (q + 1) = q^(d-1) * (q^d - (-1)^d)`
for `1 ≤ d = finrank E V`. -/
theorem natCard_unitaryNondegenerateSubspaces_one_mul {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft) (hd : 1 ≤ Module.finrank E V) :
    (Nat.card (unitaryNondegenerateSubspaces Φ 1) : ℤ) *
        ((Matrix.fixedFieldCard (starRingEnd E) : ℤ) + 1) =
      (Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ (Module.finrank E V - 1) *
        ((Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ Module.finrank E V -
          (-1 : ℤ) ^ Module.finrank E V) := by
  classical
  have : Finite V := Module.finite_of_finite E
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (unitaryNondegenerateSubspaces Φ 1)
  let P := {p : unitaryNondegenerateSubspaces Φ 1 × V // p.2 ∈ p.1.1 ∧ Φ p.2 p.2 = 1}
  let _ := Fintype.ofFinite P
  let e1 : {v : V // Φ v v = 1} ≃ P :=
    { toFun := fun ⟨v, hv⟩ ↦
        have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
        have hL : E ∙ v ∈ unitaryNondegenerateSubspaces Φ 1 :=
          mem_unitaryNondegenerateSubspaces_one_iff.mpr
            ⟨finrank_span_singleton hv0, v, Submodule.subset_span rfl, by simp [hv]⟩
        ⟨(⟨E ∙ v, hL⟩, v), Submodule.subset_span rfl, hv⟩
      invFun := fun ⟨⟨_, v⟩, _, hv⟩ ↦ ⟨v, hv⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨L, hL⟩, v⟩, hvL, hv⟩ ↦ by
        have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
        have hdim : Module.finrank E L = 1 := (mem_unitaryNondegenerateSubspaces_iff.mp hL).1
        exact Subtype.ext
          (Prod.ext (Subtype.ext (mem_span_singleton_of_finrank_eq_one hdim hvL hv0)) rfl) }
  let e2 : P ≃ Σ L : unitaryNondegenerateSubspaces Φ 1, {v : L.1 // Φ v.1 v.1 = 1} :=
    { toFun := fun ⟨⟨L, v⟩, hvL, hv⟩ ↦ ⟨L, ⟨⟨v, hvL⟩, hv⟩⟩
      invFun := fun ⟨L, ⟨⟨v, hvL⟩, hv⟩⟩ ↦ ⟨⟨L, v⟩, hvL, hv⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfiber (L : unitaryNondegenerateSubspaces Φ 1) :
      (Nat.card {v : L.1 // Φ v.1 v.1 = 1} : ℤ) =
        (Matrix.fixedFieldCard (starRingEnd E) : ℤ) + 1 := by
    have hLdim : Module.finrank E L.1 = 1 := (mem_unitaryNondegenerateSubspaces_iff.mp L.2).1
    have hLnd : (hermitianRestrict Φ L.1).SeparatingLeft :=
      (mem_unitaryNondegenerateSubspaces_iff.mp L.2).2
    have hs := natCard_unit_sphere_hermitian (isSymm_hermitianRestrict hHerm L.1) hLnd
      (by omega : 1 ≤ Module.finrank E L.1)
    simp only [hermitianRestrict_apply, hLdim, Nat.sub_self, pow_zero, pow_one, one_mul,
      sub_neg_eq_add] at hs
    exact hs
  have hcard : Nat.card {v : V // Φ v v = 1} =
      Nat.card (unitaryNondegenerateSubspaces Φ 1) *
        (Matrix.fixedFieldCard (starRingEnd E) + 1) := by
    rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum :
        ∑ L : unitaryNondegenerateSubspaces Φ 1, Fintype.card {v : L.1 // Φ v.1 v.1 = 1} =
          ∑ _ : unitaryNondegenerateSubspaces Φ 1, (Matrix.fixedFieldCard (starRingEnd E) + 1) := by
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [← Nat.card_eq_fintype_card]
      exact Int.ofNat.inj (hfiber L)
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hcast := congrArg (Nat.cast (R := ℤ)) hcard.symm
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  exact hcast.trans (natCard_unit_sphere_hermitian hHerm hND hd)

/-- Real-valued count of nondegenerate 1-subspaces in any dimension `d = finrank E V`. -/
theorem natCard_unitaryNondegenerateSubspaces_one {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft) :
    (Nat.card (unitaryNondegenerateSubspaces Φ 1) : ℝ) =
      unitaryNondegenerateLineCount (Matrix.fixedFieldCard (starRingEnd E) : ℝ)
        (Module.finrank E V) := by
  by_cases hd : 1 ≤ Module.finrank E V
  · have hq : (1 : ℝ) < Matrix.fixedFieldCard (starRingEnd E) := by
      exact_mod_cast FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
        (σ := starRingEnd E)
    have hmul := congrArg (Int.cast (R := ℝ)) (natCard_unitaryNondegenerateSubspaces_one_mul hHerm
      hND hd)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one, Int.cast_pow,
      Int.cast_sub, Int.cast_neg] at hmul
    rw [unitaryNondegenerateLineCount_def, eq_div_iff (by linarith)]
    exact hmul
  · have hd0 : Module.finrank E V = 0 := by omega
    have _ : IsEmpty (unitaryNondegenerateSubspaces Φ 1) := ⟨fun ⟨L, hL⟩ ↦ by
      have h1 := (mem_unitaryNondegenerateSubspaces_iff.mp hL).1
      have hle := Submodule.finrank_le L
      omega⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, unitaryNondegenerateLineCount_def, hd0]
    simp

/-- Exact integer relation `|unitaryIsotropicLines Φ| * (q^2 - 1) = (q^d - (-1)^d) *
(q^(d-1) - (-1)^(d-1))` for `1 ≤ d = finrank E V`. -/
theorem natCard_unitaryIsotropicLines_mul {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft) (hd : 1 ≤ Module.finrank E V) :
    (Nat.card (unitaryIsotropicLines Φ) : ℤ) *
        ((Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ 2 - 1) =
      ((Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ Module.finrank E V -
          (-1 : ℤ) ^ Module.finrank E V) *
        ((Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ (Module.finrank E V - 1) -
          (-1 : ℤ) ^ (Module.finrank E V - 1)) := by
  classical
  have : Finite V := Module.finite_of_finite E
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (unitaryIsotropicLines Φ)
  let P := {p : unitaryIsotropicLines Φ × V // p.2 ∈ p.1.1 ∧ p.2 ≠ 0}
  let _ := Fintype.ofFinite P
  let e1 : {v : V // v ≠ 0 ∧ Φ v v = 0} ≃ P :=
    { toFun := fun ⟨v, hv0, hvv⟩ ↦
        have hL : E ∙ v ∈ unitaryIsotropicLines Φ := by
          refine mem_unitaryIsotropicLines_iff.mpr ⟨finrank_span_singleton hv0, fun x hx ↦ ?_⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          rw [LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, starRingEnd_apply,
            smul_eq_mul, smul_eq_mul, hvv, mul_zero, mul_zero]
        ⟨(⟨E ∙ v, hL⟩, v), Submodule.subset_span rfl, hv0⟩
      invFun := fun ⟨⟨⟨L, hL⟩, v⟩, hvL, hv0⟩ ↦
        ⟨v, hv0, (mem_unitaryIsotropicLines_iff.mp hL).2 v hvL⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨L, hL⟩, v⟩, hvL, hv0⟩ ↦ by
        have hdim : Module.finrank E L = 1 := (mem_unitaryIsotropicLines_iff.mp hL).1
        exact Subtype.ext
          (Prod.ext (Subtype.ext (mem_span_singleton_of_finrank_eq_one hdim hvL hv0)) rfl) }
  let e2 : P ≃ Σ L : unitaryIsotropicLines Φ, {v : L.1 // v.1 ≠ 0} :=
    { toFun := fun ⟨⟨L, v⟩, hvL, hv0⟩ ↦ ⟨L, ⟨⟨v, hvL⟩, hv0⟩⟩
      invFun := fun ⟨L, ⟨⟨v, hvL⟩, hv0⟩⟩ ↦ ⟨⟨L, v⟩, hvL, hv0⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfiber (L : unitaryIsotropicLines Φ) :
      Nat.card {v : L.1 // v.1 ≠ 0} + 1 = Matrix.fixedFieldCard (starRingEnd E) ^ 2 := by
    let _ := Fintype.ofFinite L.1
    let eL : {v : L.1 // v.1 ≠ 0} ⊕ Unit ≃ L.1 :=
      { toFun := Sum.elim (fun v ↦ v.1) (fun _ ↦ 0)
        invFun := fun v ↦ if hv : v.1 = 0 then Sum.inr () else Sum.inl ⟨v, hv⟩
        left_inv := fun s ↦ by rcases s with ⟨v, hv⟩ | ⟨⟩; { simp [hv] }; simp
        right_inv := fun v ↦ by dsimp only; split_ifs with hv; { exact Subtype.ext hv.symm }; rfl }
    rw [Nat.card_eq_fintype_card, ← Fintype.card_unit, ← Fintype.card_sum, Fintype.card_congr eL,
      ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := E) (V := L.1),
      (mem_unitaryIsotropicLines_iff.mp L.2).1, pow_one,
      FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := starRingEnd E)]
  have hsplit : Nat.card {v : V // v ≠ 0 ∧ Φ v v = 0} + 1 = Nat.card {v : V // Φ v v = 0} := by
    let eV : {v : V // v ≠ 0 ∧ Φ v v = 0} ⊕ Unit ≃ {v : V // Φ v v = 0} :=
      { toFun := Sum.elim (fun v ↦ ⟨v.1, v.2.2⟩) (fun _ ↦ ⟨0, by simp⟩)
        invFun := fun v ↦ if hv : v.1 = 0 then Sum.inr () else Sum.inl ⟨v.1, hv, v.2⟩
        left_inv := fun s ↦ by rcases s with ⟨v, hv0, _⟩ | ⟨⟩; { simp [hv0] }; simp
        right_inv := fun v ↦ by dsimp only; split_ifs with hv; { exact Subtype.ext hv.symm }; rfl }
    rw [← Nat.card_congr eV, Nat.card_sum, Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit]
  have hcard : Nat.card {v : V // v ≠ 0 ∧ Φ v v = 0} =
      Nat.card (unitaryIsotropicLines Φ) * (Matrix.fixedFieldCard (starRingEnd E) ^ 2 - 1) := by
    rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum :
        ∑ L : unitaryIsotropicLines Φ, Fintype.card {v : L.1 // v.1 ≠ 0} =
          ∑ _ : unitaryIsotropicLines Φ, (Matrix.fixedFieldCard (starRingEnd E) ^ 2 - 1) := by
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [← Nat.card_eq_fintype_card]
      have hf := hfiber L
      omega
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hq_ge : 1 ≤ Matrix.fixedFieldCard (starRingEnd E) ^ 2 := by
    have h1 : 1 < Matrix.fixedFieldCard (starRingEnd E) :=
      FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := starRingEnd E)
    nlinarith
  have hcast := congrArg (Nat.cast (R := ℤ)) hcard.symm
  rw [Nat.cast_mul, Nat.cast_sub hq_ge, Nat.cast_pow, Nat.cast_one] at hcast
  have hsplit_z := congrArg (Nat.cast (R := ℤ)) hsplit
  rw [Nat.cast_add, Nat.cast_one, natCard_isotropic_vectors_hermitian hHerm hND hd] at hsplit_z
  have hnz : (Nat.card {v : V // v ≠ 0 ∧ Φ v v = 0} : ℤ) =
      (Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ (Module.finrank E V - 1) *
        ((Matrix.fixedFieldCard (starRingEnd E) : ℤ) ^ Module.finrank E V +
          (-1 : ℤ) ^ Module.finrank E V * ((Matrix.fixedFieldCard (starRingEnd E) : ℤ) - 1)) -
        1 := by
    omega
  rw [hcast, hnz]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hd
  rw [hm, Nat.add_sub_cancel]
  have hpow : (-1 : ℤ) ^ (m + 1) = -(-1 : ℤ) ^ m := by rw [pow_succ, mul_neg_one]
  have hsq : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [pow_succ, hpow]
  linear_combination hsq

/-- Real-valued count of isotropic 1-subspaces in any dimension `d = finrank E V`. -/
theorem natCard_unitaryIsotropicLines {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft) :
    (Nat.card (unitaryIsotropicLines Φ) : ℝ) =
      unitaryIsotropicLineCount (Matrix.fixedFieldCard (starRingEnd E) : ℝ)
        (Module.finrank E V) := by
  by_cases hd : 1 ≤ Module.finrank E V
  · have hq : (1 : ℝ) < Matrix.fixedFieldCard (starRingEnd E) := by
      exact_mod_cast FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
        (σ := starRingEnd E)
    have hmul := congrArg (Int.cast (R := ℝ)) (natCard_unitaryIsotropicLines_mul hHerm hND hd)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_pow, Int.cast_one,
      Int.cast_neg] at hmul
    rw [unitaryIsotropicLineCount_def, eq_div_iff (by nlinarith)]
    exact hmul
  · have hd0 : Module.finrank E V = 0 := by omega
    have _ : IsEmpty (unitaryIsotropicLines Φ) := ⟨fun ⟨L, hL⟩ ↦ by
      have h1 := (mem_unitaryIsotropicLines_iff.mp hL).1
      have hle := Submodule.finrank_le L
      omega⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, hd0, unitaryIsotropicLineCount_zero]

omit hinv in
/-- Partition identity: `|unitaryNondegenerateSubspaces Φ 1| + |unitaryIsotropicLines Φ| =
qBinom |E| (dim V) 1`. -/
theorem natCard_unitaryNondegenerateSubspaces_one_add_unitaryIsotropicLines
    (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E) :
    Nat.card (unitaryNondegenerateSubspaces Φ 1) + Nat.card (unitaryIsotropicLines Φ) =
      qBinom (Nat.card E) (Module.finrank E V) 1 := by
  classical
  have : Finite V := Module.finite_of_finite E
  let _ := Fintype.ofFinite V
  let e : unitaryNondegenerateSubspaces Φ 1 ⊕ unitaryIsotropicLines Φ ≃
      {L : Submodule E V // Module.finrank E L = 1} :=
    { toFun := Sum.elim (fun L ↦ ⟨L.1, (mem_unitaryNondegenerateSubspaces_iff.mp L.2).1⟩)
        (fun L ↦ ⟨L.1, (mem_unitaryIsotropicLines_iff.mp L.2).1⟩)
      invFun := fun L ↦
        if h : L.1 ∈ unitaryNondegenerateSubspaces Φ 1 then Sum.inl ⟨L.1, h⟩
        else
          let hiso :=
            (mem_unitaryNondegenerateSubspaces_one_or_unitaryIsotropicLines L.2).resolve_left h
          Sum.inr ⟨L.1, hiso⟩
      left_inv := fun s ↦ by
        rcases s with ⟨L, hL⟩ | ⟨L, hL⟩
        · simp [hL]
        · have hnot : L ∉ unitaryNondegenerateSubspaces Φ 1 :=
            Set.disjoint_right.mp
              (disjoint_unitaryNondegenerateSubspaces_one_unitaryIsotropicLines Φ) hL
          simp [hnot]
      right_inv := fun L ↦ by
        by_cases h : L.1 ∈ unitaryNondegenerateSubspaces Φ 1 <;> simp [h] }
  have : Finite (unitaryNondegenerateSubspaces Φ 1) := Subtype.finite
  have : Finite (unitaryIsotropicLines Φ) := Subtype.finite
  rw [← Submodule.natCard_finrank_eq (F := E) (V := V) 1, ← Nat.card_congr e, Nat.card_sum]

end LineCounting

/-! ### 2. Union Bound via Transitive Double Counting -/

private lemma neg_one_pow_le_one_real (k : ℕ) : (-1 : ℝ) ^ k ≤ 1 := by
  rcases neg_one_pow_eq_or ℝ k with h | h <;> linarith

private lemma neg_one_pow_two_mul_real (m : ℕ) : (-1 : ℝ) ^ (2 * m) = 1 := by
  rw [pow_mul]
  norm_num

section SubspaceHelpers

variable {E V : Type*} [Field E] [StarRing E] [AddCommGroup V] [Module E V]

private lemma hermitianRestrict_comap_separatingLeft_iff {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    {W L : Submodule E V} (hLW : L ≤ W) :
    (hermitianRestrict (hermitianRestrict Φ W) (L.comap W.subtype)).SeparatingLeft ↔
      (hermitianRestrict Φ L).SeparatingLeft := by
  constructor
  · intro h ⟨u, huL⟩ hall
    have h0 := h ⟨⟨u, hLW huL⟩, huL⟩ fun ⟨⟨v, hvW⟩, hvL⟩ ↦ by
      simpa only [hermitianRestrict_apply] using hall ⟨v, hvL⟩
    exact Subtype.ext (congrArg (fun x : L.comap W.subtype ↦ x.1.1) h0)
  · intro h ⟨⟨u, huW⟩, huL⟩ hall
    have h0 := h ⟨u, huL⟩ fun ⟨v, hvL⟩ ↦ by
      simpa only [hermitianRestrict_apply] using hall ⟨⟨v, hLW hvL⟩, hvL⟩
    exact Subtype.ext (Subtype.ext (congrArg (fun z : L ↦ z.1) h0))

private noncomputable def nondegLinesInSubspaceEquiv (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E)
    (W : Submodule E V) :
    {L : Submodule E V // L ≤ W ∧ L ∈ unitaryNondegenerateSubspaces Φ 1} ≃
      unitaryNondegenerateSubspaces (hermitianRestrict Φ W) 1 where
  toFun L := ⟨L.1.comap W.subtype, by
    rw [mem_unitaryNondegenerateSubspaces_iff,
      (Submodule.comapSubtypeEquivOfLe L.2.1).finrank_eq,
      hermitianRestrict_comap_separatingLeft_iff L.2.1]
    exact mem_unitaryNondegenerateSubspaces_iff.mp L.2.2⟩
  invFun K := ⟨K.1.map W.subtype, Submodule.map_subtype_le W K.1, by
    rw [mem_unitaryNondegenerateSubspaces_iff,
      ← (Submodule.equivMapOfInjective W.subtype W.injective_subtype K.1).finrank_eq]
    have hK := mem_unitaryNondegenerateSubspaces_iff.mp K.2
    refine ⟨hK.1, fun ⟨x, hx⟩ hall ↦ Subtype.ext ?_⟩
    obtain ⟨⟨x₀, hx₀W⟩, hx₀K, rfl⟩ := Submodule.mem_map.mp hx
    have h0 := hK.2 ⟨⟨x₀, hx₀W⟩, hx₀K⟩ fun ⟨y₀, hy₀K⟩ ↦ by
      simpa only [hermitianRestrict_apply, Submodule.coe_subtype] using
        hall ⟨y₀.1, Submodule.mem_map_of_mem hy₀K⟩
    exact congrArg (fun z : K.1 ↦ z.1.1) h0⟩
  left_inv L := Subtype.ext (by
    change Submodule.map W.subtype (Submodule.comap W.subtype L.1) = L.1
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr L.2.1])
  right_inv K := Subtype.ext (Submodule.comap_map_eq_of_injective W.injective_subtype K.1)

private noncomputable def isoLinesInSubspaceEquiv (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E)
    (W : Submodule E V) :
    {L : Submodule E V // L ≤ W ∧ L ∈ unitaryIsotropicLines Φ} ≃
      unitaryIsotropicLines (hermitianRestrict Φ W) where
  toFun L := ⟨L.1.comap W.subtype, by
    rw [mem_unitaryIsotropicLines_iff, (Submodule.comapSubtypeEquivOfLe L.2.1).finrank_eq]
    refine ⟨(mem_unitaryIsotropicLines_iff.mp L.2.2).1, fun u hu ↦ ?_⟩
    rw [hermitianRestrict_apply]
    exact (mem_unitaryIsotropicLines_iff.mp L.2.2).2 u.1 hu⟩
  invFun K := ⟨K.1.map W.subtype, Submodule.map_subtype_le W K.1, by
    rw [mem_unitaryIsotropicLines_iff,
      ← (Submodule.equivMapOfInjective W.subtype W.injective_subtype K.1).finrank_eq]
    refine ⟨(mem_unitaryIsotropicLines_iff.mp K.2).1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxK := (mem_unitaryIsotropicLines_iff.mp K.2).2 x hx
    rwa [hermitianRestrict_apply] at hxK⟩
  left_inv L := Subtype.ext (by
    change Submodule.map W.subtype (Submodule.comap W.subtype L.1) = L.1
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr L.2.1])
  right_inv K := Subtype.ext (Submodule.comap_map_eq_of_injective W.injective_subtype K.1)

private lemma map_mem_unitaryNondegenerateSubspaces {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} {k : ℕ}
    (g : hermitianUnitarySubgroup Φ) {W : Submodule E V}
    (hW : W ∈ unitaryNondegenerateSubspaces Φ k) :
    W.map (g.1 : V →ₗ[E] V) ∈ unitaryNondegenerateSubspaces Φ k := by
  have hW' := mem_unitaryNondegenerateSubspaces_iff.mp hW
  refine mem_unitaryNondegenerateSubspaces_iff.mpr
    ⟨(LinearEquiv.finrank_map_eq g.1 W).trans hW'.1, fun u hu ↦ Subtype.ext ?_⟩
  obtain ⟨w, hwW, hw_eq⟩ := Submodule.mem_map.mp u.2
  change g.1 w = u.1 at hw_eq
  have h0 := hW'.2 ⟨w, hwW⟩ fun v ↦ by
    have hres := hu ⟨g.1 v.1, Submodule.mem_map_of_mem v.2⟩
    rw [hermitianRestrict_apply] at hres ⊢
    change Φ u.1 (g.1 v.1) = 0 at hres
    rwa [← hw_eq, g.2 w v.1] at hres
  have hw0 : w = 0 := congrArg Subtype.val h0
  rw [← hw_eq, hw0, map_zero]
  rfl

private lemma map_mem_unitaryIsotropicLines {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (g : hermitianUnitarySubgroup Φ) {L : Submodule E V} (hL : L ∈ unitaryIsotropicLines Φ) :
    L.map (g.1 : V →ₗ[E] V) ∈ unitaryIsotropicLines Φ := by
  have hL' := mem_unitaryIsotropicLines_iff.mp hL
  refine mem_unitaryIsotropicLines_iff.mpr ⟨(LinearEquiv.finrank_map_eq g.1 L).trans hL'.1, ?_⟩
  rintro _ ⟨u, huL, rfl⟩
  change Φ (g.1 u) (g.1 u) = 0
  rw [g.2 u u]
  exact hL'.2 u huL

private lemma map_hermitianUnitary_inv {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (g : hermitianUnitarySubgroup Φ) (M : Submodule E V) :
    (M.map (g.1 : V →ₗ[E] V)).map ((g⁻¹).1 : V →ₗ[E] V) = M := by
  rw [← Submodule.map_comp, show ((g⁻¹).1 : V →ₗ[E] V) ∘ₗ (g.1 : V →ₗ[E] V) = LinearMap.id from
    LinearMap.ext fun x ↦ by change (g⁻¹ * g).1 x = x; simp, Submodule.map_id]

private lemma map_inv_hermitianUnitary {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (g : hermitianUnitarySubgroup Φ) (M : Submodule E V) :
    (M.map ((g⁻¹).1 : V →ₗ[E] V)).map (g.1 : V →ₗ[E] V) = M := by
  rw [← Submodule.map_comp, show (g.1 : V →ₗ[E] V) ∘ₗ ((g⁻¹).1 : V →ₗ[E] V) = LinearMap.id from
    LinearMap.ext fun x ↦ by change (g * g⁻¹).1 x = x; simp, Submodule.map_id]

private lemma natCard_superset_nondeg_eq {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} {e' : ℕ}
    {W₁ W₂ : Submodule E V} (g : hermitianUnitarySubgroup Φ)
    (hmap : W₁.map (g.1 : V →ₗ[E] V) = W₂) :
    Nat.card {U' : unitaryNondegenerateSubspaces Φ e' // W₁ ≤ U'.1} =
      Nat.card {U' : unitaryNondegenerateSubspaces Φ e' // W₂ ≤ U'.1} := by
  refine Nat.card_congr
    { toFun := fun U' ↦ ⟨⟨U'.1.1.map (g.1 : V →ₗ[E] V),
        map_mem_unitaryNondegenerateSubspaces g U'.1.2⟩, hmap ▸ Submodule.map_mono U'.2⟩
      invFun := fun U' ↦ ⟨⟨U'.1.1.map ((g⁻¹).1 : V →ₗ[E] V),
        map_mem_unitaryNondegenerateSubspaces g⁻¹ U'.1.2⟩, by
          intro x hx
          refine Submodule.mem_map.mpr ⟨g.1 x, U'.2 (hmap ▸ Submodule.mem_map_of_mem hx), ?_⟩
          change (g⁻¹ * g).1 x = x; simp⟩
      left_inv := fun U' ↦ Subtype.ext (Subtype.ext (map_hermitianUnitary_inv g U'.1.1))
      right_inv := fun U' ↦ Subtype.ext (Subtype.ext (map_inv_hermitianUnitary g U'.1.1)) }

private lemma natCard_subset_invariant_eq {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (S : Set (Submodule E V))
    (hS : ∀ (h : hermitianUnitarySubgroup Φ) {L : Submodule E V},
      L ∈ S → L.map (h.1 : V →ₗ[E] V) ∈ S)
    {U'₁ U'₂ : Submodule E V} (g : hermitianUnitarySubgroup Φ)
    (hmap : U'₁.map (g.1 : V →ₗ[E] V) = U'₂) :
    Nat.card {L : S // L.1 ≤ U'₁} = Nat.card {L : S // L.1 ≤ U'₂} := by
  refine Nat.card_congr
    { toFun := fun L ↦ ⟨⟨L.1.1.map (g.1 : V →ₗ[E] V), hS g L.1.2⟩,
        hmap ▸ Submodule.map_mono L.2⟩
      invFun := fun L ↦ ⟨⟨L.1.1.map ((g⁻¹).1 : V →ₗ[E] V), hS g⁻¹ L.1.2⟩, by
        intro x hx
        obtain ⟨y, hyL, hy_eq⟩ := Submodule.mem_map.mp hx
        obtain ⟨z, hzU1, hz_eq⟩ := Submodule.mem_map.mp (hmap ▸ L.2 hyL)
        have hzx : z = x := by
          calc z = (g⁻¹ * g).1 z := by simp
            _ = (g⁻¹).1 y := congrArg (g⁻¹).1 hz_eq
            _ = x := hy_eq
        exact hzx ▸ hzU1⟩
      left_inv := fun L ↦ Subtype.ext (Subtype.ext (map_hermitianUnitary_inv g L.1.1))
      right_inv := fun L ↦ Subtype.ext (Subtype.ext (map_inv_hermitianUnitary g L.1.1)) }

private lemma card_prod_subtype_left {α β : Type*} [Fintype α] {P : α → β → Prop}
    [Fintype {p : α × β // P p.1 p.2}] [∀ a, Fintype {b : β // P a b}] {c : ℕ}
    (hc : ∀ a : α, Fintype.card {b : β // P a b} = c) :
    Fintype.card {p : α × β // P p.1 p.2} = Fintype.card α * c := by
  let e : {p : α × β // P p.1 p.2} ≃ Σ a : α, {b : β // P a b} :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.sum_congr rfl fun a _ ↦ hc a]
  simp

private lemma card_prod_subtype_right {α β : Type*} [Fintype β] {P : α → β → Prop}
    [Fintype {p : α × β // P p.1 p.2}] [∀ b, Fintype {a : α // P a b}] {c : ℕ}
    (hc : ∀ b : β, Fintype.card {a : α // P a b} = c) :
    Fintype.card {p : α × β // P p.1 p.2} = Fintype.card β * c := by
  let e : {p : α × β // P p.1 p.2} ≃ Σ b : β, {a : α // P a b} :=
    { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩, invFun := fun p ↦ ⟨(p.2.1, p.1), p.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Finset.sum_congr rfl fun b _ ↦ hc b]
  simp

private lemma natCard_le_nondegLines (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E)
    (W : Submodule E V) :
    Nat.card {L : unitaryNondegenerateSubspaces Φ 1 // L.1 ≤ W} =
      Nat.card (unitaryNondegenerateSubspaces (hermitianRestrict Φ W) 1) := by
  let eN : {L : unitaryNondegenerateSubspaces Φ 1 // L.1 ≤ W} ≃
      {L : Submodule E V // L ≤ W ∧ L ∈ unitaryNondegenerateSubspaces Φ 1} :=
    { toFun := fun L ↦ ⟨L.1.1, L.2, L.1.2⟩, invFun := fun L ↦ ⟨⟨L.1, L.2.2⟩, L.2.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact Nat.card_congr (eN.trans (nondegLinesInSubspaceEquiv Φ W))

private lemma natCard_le_isoLines (Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E)
    (W : Submodule E V) :
    Nat.card {L : unitaryIsotropicLines Φ // L.1 ≤ W} =
      Nat.card (unitaryIsotropicLines (hermitianRestrict Φ W)) := by
  let eI : {L : unitaryIsotropicLines Φ // L.1 ≤ W} ≃
      {L : Submodule E V // L ≤ W ∧ L ∈ unitaryIsotropicLines Φ} :=
    { toFun := fun L ↦ ⟨L.1.1, L.2, L.1.2⟩, invFun := fun L ↦ ⟨⟨L.1, L.2.2⟩, L.2.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact Nat.card_congr (eI.trans (isoLinesInSubspaceEquiv Φ W))

private lemma double_count_term_eq {a b c d e x y z : ℝ} (hx : 0 < x)
    (h1 : a = b * c) (h2 : d = x * c) (h3 : d = e * y) (hb : b = z) :
    a = e * (z * y / x) := by
  have hc : c = e * y / x := eq_div_of_mul_eq hx.ne' (by linarith)
  rw [h1, hc, hb]; ring

end SubspaceHelpers

section DoubleCounting

variable {E V : Type*} [Field E] [Finite E] [StarRing E]
  [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V]

/-- Nondegenerate 1-subspace union-bound term `T₁(q, e, e')`:
`((q^e - (-1)^e) * (q^e' - (-1)^e')) / (q * (q + 1) * (q^(e + e') - (-1)^(e + e')))`. -/
noncomputable def unitaryDirectSumNondegTerm (q : ℝ) (e e' : ℕ) : ℝ :=
  ((q ^ e - (-1 : ℝ) ^ e) * (q ^ e' - (-1 : ℝ) ^ e')) /
    (q * (q + 1) * (q ^ (e + e') - (-1 : ℝ) ^ (e + e')))

/-- Definitional characterization of `SingerCycle.unitaryDirectSumNondegTerm`. -/
theorem unitaryDirectSumNondegTerm_def (q : ℝ) (e e' : ℕ) :
    unitaryDirectSumNondegTerm q e e' =
      ((q ^ e - (-1 : ℝ) ^ e) * (q ^ e' - (-1 : ℝ) ^ e')) /
        (q * (q + 1) * (q ^ (e + e') - (-1 : ℝ) ^ (e + e'))) := by rfl

/-- Symmetry `unitaryDirectSumNondegTerm q e e' = unitaryDirectSumNondegTerm q e' e`. -/
theorem unitaryDirectSumNondegTerm_comm (q : ℝ) (e e' : ℕ) :
    unitaryDirectSumNondegTerm q e e' = unitaryDirectSumNondegTerm q e' e := by
  simp only [unitaryDirectSumNondegTerm_def, add_comm e e', mul_comm (q ^ e - (-1 : ℝ) ^ e)]

/-- Relation `unitaryDirectSumNondegTerm q e e' = N(e) * N(e') / N(e + e')` via line counts. -/
theorem unitaryDirectSumNondegTerm_eq_lineCount {q : ℝ} (hq : 1 < q) {e e' : ℕ}
    (he : 1 ≤ e) (he' : 1 ≤ e') :
    unitaryDirectSumNondegTerm q e e' =
      unitaryNondegenerateLineCount q e * unitaryNondegenerateLineCount q e' /
        unitaryNondegenerateLineCount q (e + e') := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q + 1 ≠ 0 := by linarith
  have hpow : (-1 : ℝ) ^ (e + e') < q ^ (e + e') :=
    lt_of_le_of_lt (neg_one_pow_le_one_real _) (one_lt_pow₀ hq (by omega))
  have hqpow : q ^ (e + e' - 1) = q * (q ^ (e - 1) * q ^ (e' - 1)) := by
    rw [← pow_add, ← pow_succ']; congr 1; omega
  rw [unitaryDirectSumNondegTerm_def, unitaryNondegenerateLineCount_def,
    unitaryNondegenerateLineCount_def, unitaryNondegenerateLineCount_def, hqpow]
  field_simp [hq0, hq1, (sub_pos.mpr hpow).ne']

/-- Isotropic 1-subspace union-bound term `T₂(q, e, e')`:
`((q^e - (-1)^e)(q^(e-1) - (-1)^(e-1))(q^e' - (-1)^e')(q^(e'-1) - (-1)^(e'-1))) /
((q^2 - 1)(q^(e+e') - (-1)^(e+e'))(q^(e+e'-1) - (-1)^(e+e'-1)))`. -/
noncomputable def unitaryDirectSumIsoTerm (q : ℝ) (e e' : ℕ) : ℝ :=
  ((q ^ e - (-1 : ℝ) ^ e) * (q ^ (e - 1) - (-1 : ℝ) ^ (e - 1)) *
      ((q ^ e' - (-1 : ℝ) ^ e') * (q ^ (e' - 1) - (-1 : ℝ) ^ (e' - 1)))) /
    ((q ^ 2 - 1) * (q ^ (e + e') - (-1 : ℝ) ^ (e + e')) *
      (q ^ (e + e' - 1) - (-1 : ℝ) ^ (e + e' - 1)))

/-- Definitional characterization of `SingerCycle.unitaryDirectSumIsoTerm`. -/
theorem unitaryDirectSumIsoTerm_def (q : ℝ) (e e' : ℕ) :
    unitaryDirectSumIsoTerm q e e' =
      ((q ^ e - (-1 : ℝ) ^ e) * (q ^ (e - 1) - (-1 : ℝ) ^ (e - 1)) *
          ((q ^ e' - (-1 : ℝ) ^ e') * (q ^ (e' - 1) - (-1 : ℝ) ^ (e' - 1)))) /
        ((q ^ 2 - 1) * (q ^ (e + e') - (-1 : ℝ) ^ (e + e')) *
          (q ^ (e + e' - 1) - (-1 : ℝ) ^ (e + e' - 1))) := by rfl

/-- Symmetry `unitaryDirectSumIsoTerm q e e' = unitaryDirectSumIsoTerm q e' e`. -/
theorem unitaryDirectSumIsoTerm_comm (q : ℝ) (e e' : ℕ) :
    unitaryDirectSumIsoTerm q e e' = unitaryDirectSumIsoTerm q e' e := by
  simp only [unitaryDirectSumIsoTerm_def, add_comm e e', mul_comm ((q ^ e - (-1 : ℝ) ^ e) * _)]

@[simp, grind =]
theorem unitaryDirectSumIsoTerm_one_left (q : ℝ) (e' : ℕ) :
    unitaryDirectSumIsoTerm q 1 e' = 0 := by
  simp [unitaryDirectSumIsoTerm_def]

@[simp, grind =]
theorem unitaryDirectSumIsoTerm_one_right (q : ℝ) (e : ℕ) :
    unitaryDirectSumIsoTerm q e 1 = 0 := by
  simp [unitaryDirectSumIsoTerm_def]

/-- Relation `unitaryDirectSumIsoTerm q e e' = I(e) * I(e') / I(e + e')` via line counts. -/
theorem unitaryDirectSumIsoTerm_eq_lineCount {q : ℝ} (hq : 1 < q) {e e' : ℕ}
    (he : 1 ≤ e) (he' : 1 ≤ e') :
    unitaryDirectSumIsoTerm q e e' =
      unitaryIsotropicLineCount q e * unitaryIsotropicLineCount q e' /
        unitaryIsotropicLineCount q (e + e') := by
  have hq2 : q ^ 2 - 1 ≠ 0 := by nlinarith
  have hd1 : (-1 : ℝ) ^ (e + e') < q ^ (e + e') :=
    lt_of_le_of_lt (neg_one_pow_le_one_real _) (one_lt_pow₀ hq (by omega))
  have hd2 : (-1 : ℝ) ^ (e + e' - 1) < q ^ (e + e' - 1) :=
    lt_of_le_of_lt (neg_one_pow_le_one_real _) (one_lt_pow₀ hq (by omega))
  rw [unitaryDirectSumIsoTerm_def, unitaryIsotropicLineCount_def, unitaryIsotropicLineCount_def,
    unitaryIsotropicLineCount_def]
  field_simp [hq2, (sub_pos.mpr hd1).ne', (sub_pos.mpr hd2).ne']

/-- **Double-counting union bound** (`1 - (T₁ + T₂) ≤ ρ`): for any nondegenerate `e`-subspace `U`
in a nondegenerate Hermitian space `V` of dimension `e + e'` (`1 ≤ e, e'`), the proportion `ρ` of
nondegenerate `e'`-subspaces `U'` satisfying `V = U ⊕ U'` (`IsCompl U U'`) is at least
`1 - (unitaryDirectSumNondegTerm q e e' + unitaryDirectSumIsoTerm q e e')`. -/
theorem unitary_directSum_proportion_ge_bound {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E}
    (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft) {e e' : ℕ} (he : 1 ≤ e) (he' : 1 ≤ e')
    (hd : Module.finrank E V = e + e') {U : Submodule E V}
    (hU : U ∈ unitaryNondegenerateSubspaces Φ e) :
    1 - (unitaryDirectSumNondegTerm (Matrix.fixedFieldCard (starRingEnd E) : ℝ) e e' +
        unitaryDirectSumIsoTerm (Matrix.fixedFieldCard (starRingEnd E) : ℝ) e e') ≤
      (Nat.card {U' : unitaryNondegenerateSubspaces Φ e' // IsCompl U U'.1} : ℝ) /
        (Nat.card (unitaryNondegenerateSubspaces Φ e') : ℝ) := by
  classical
  have : Finite V := Module.finite_of_finite E
  let _ := Fintype.ofFinite V
  let N1 := unitaryNondegenerateSubspaces Φ 1
  let I1 := unitaryIsotropicLines Φ
  let Ne' := unitaryNondegenerateSubspaces Φ e'
  let N1U := {L : N1 // L.1 ≤ U}
  let I1U := {L : I1 // L.1 ≤ U}
  let Bad := {U' : Ne' // ¬ IsCompl U U'.1}
  let Good := {U' : Ne' // IsCompl U U'.1}
  let _ := Fintype.ofFinite N1
  let _ := Fintype.ofFinite I1
  let _ := Fintype.ofFinite Ne'
  let _ := Fintype.ofFinite N1U
  let _ := Fintype.ofFinite I1U
  let _ := Fintype.ofFinite Bad
  let _ := Fintype.ofFinite Good
  have hcompl_iff (U' : Ne') : IsCompl U U'.1 ↔ U ⊓ U'.1 = ⊥ := by
    refine ⟨fun h ↦ h.inf_eq_bot, fun hinf ↦ ?_⟩
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U U'.1
    rw [hinf, finrank_bot, add_zero, (mem_unitaryNondegenerateSubspaces_iff.mp hU).1,
      (mem_unitaryNondegenerateSubspaces_iff.mp U'.2).1, ← hd] at hsup
    exact IsCompl.of_eq hinf (Submodule.eq_top_of_finrank_eq hsup)
  have hex_line (U' : Bad) : ∃ L : Submodule E V,
      (L ∈ N1 ∨ L ∈ I1) ∧ L ≤ U ∧ L ≤ U'.1.1 := by
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp fun h ↦ U'.2 ((hcompl_iff U'.1).mpr h)
    exact ⟨E ∙ v, mem_unitaryNondegenerateSubspaces_one_or_unitaryIsotropicLines
      (finrank_span_singleton hv0),
      (Submodule.span_singleton_le_iff_mem v U).mpr hv.1,
      (Submodule.span_singleton_le_iff_mem v U'.1.1).mpr hv.2⟩
  let PNU := {p : N1U × Ne' // p.1.1.1 ≤ p.2.1}
  let PIU := {p : I1U × Ne' // p.1.1.1 ≤ p.2.1}
  let _ := Fintype.ofFinite PNU
  let _ := Fintype.ofFinite PIU
  let injBad : Bad → PNU ⊕ PIU := fun U' ↦
    let h := hex_line U'
    let L := Classical.choose h
    let hL := Classical.choose_spec h
    if hn : L ∈ N1 then Sum.inl ⟨(⟨⟨L, hn⟩, hL.2.1⟩, U'.1), hL.2.2⟩
    else Sum.inr ⟨(⟨⟨L, hL.1.resolve_left hn⟩, hL.2.1⟩, U'.1), hL.2.2⟩
  have hinj : Function.Injective injBad := fun U₁' U₂' heq ↦ by
    dsimp only [injBad] at heq
    by_cases h1 : Classical.choose (hex_line U₁') ∈ N1 <;>
      by_cases h2 : Classical.choose (hex_line U₂') ∈ N1 <;>
      simp only [h1, h2, ↓reduceDIte, reduceCtorEq] at heq
    · exact Subtype.ext (congrArg (fun x : PNU ↦ x.1.2) (Sum.inl.inj heq))
    · exact Subtype.ext (congrArg (fun x : PIU ↦ x.1.2) (Sum.inr.inj heq))
  have hbad_le : Fintype.card Bad ≤ Fintype.card PNU + Fintype.card PIU :=
    (Fintype.card_le_of_injective injBad hinj).trans_eq Fintype.card_sum
  obtain ⟨Lnd0, hLnd0⟩ :=
    exists_mem_unitaryNondegenerateSubspaces hHerm hND (by omega : 1 ≤ Module.finrank E V)
  obtain ⟨U'0, hU'0⟩ :=
    exists_mem_unitaryNondegenerateSubspaces hHerm hND (by omega : e' ≤ Module.finrank E V)
  have hnd_fib_const (L₁ L₂ : N1) :
      Fintype.card {U' : Ne' // L₁.1 ≤ U'.1} = Fintype.card {U' : Ne' // L₂.1 ≤ U'.1} := by
    obtain ⟨g, hg, hmap⟩ := exists_hermitianUnitary_map_eq hHerm hND L₁.2 L₂.2
    simp only [← Nat.card_eq_fintype_card]; exact natCard_superset_nondeg_eq ⟨g, hg⟩ hmap
  have hiso_fib_const (L₁ L₂ : I1) :
      Fintype.card {U' : Ne' // L₁.1 ≤ U'.1} = Fintype.card {U' : Ne' // L₂.1 ≤ U'.1} := by
    obtain ⟨g, hg, hmap⟩ := exists_hermitianUnitary_map_eq_isotropic hHerm hND L₁.2 L₂.2
    simp only [← Nat.card_eq_fintype_card]; exact natCard_superset_nondeg_eq ⟨g, hg⟩ hmap
  have hU'_nd_const (U'₁ U'₂ : Ne') :
      Fintype.card {L : N1 // L.1 ≤ U'₁.1} = Fintype.card {L : N1 // L.1 ≤ U'₂.1} := by
    obtain ⟨g, hg, hmap⟩ := exists_hermitianUnitary_map_eq hHerm hND U'₁.2 U'₂.2
    simp only [← Nat.card_eq_fintype_card]
    exact natCard_subset_invariant_eq N1
      (fun h _ hL ↦ map_mem_unitaryNondegenerateSubspaces h hL) ⟨g, hg⟩ hmap
  have hU'_iso_const (U'₁ U'₂ : Ne') :
      Fintype.card {L : I1 // L.1 ≤ U'₁.1} = Fintype.card {L : I1 // L.1 ≤ U'₂.1} := by
    obtain ⟨g, hg, hmap⟩ := exists_hermitianUnitary_map_eq hHerm hND U'₁.2 U'₂.2
    simp only [← Nat.card_eq_fintype_card]
    exact natCard_subset_invariant_eq I1
      (fun h _ hL ↦ map_mem_unitaryIsotropicLines h hL) ⟨g, hg⟩ hmap
  let cnd := Fintype.card {U' : Ne' // Lnd0 ≤ U'.1}
  let PN := {p : N1 × Ne' // p.1.1 ≤ p.2.1}
  let _ := Fintype.ofFinite PN
  have hPNU_card : Fintype.card PNU = Fintype.card N1U * cnd :=
    card_prod_subtype_left (P := fun (L : N1U) (U' : Ne') ↦ L.1.1 ≤ U'.1)
      (fun L ↦ hnd_fib_const L.1 ⟨Lnd0, hLnd0⟩)
  have hPN_card_left : Fintype.card PN = Fintype.card N1 * cnd :=
    card_prod_subtype_left (P := fun (L : N1) (U' : Ne') ↦ L.1 ≤ U'.1)
      (fun L ↦ hnd_fib_const L ⟨Lnd0, hLnd0⟩)
  have hPN_card_right :
      Fintype.card PN = Fintype.card Ne' * Fintype.card {L : N1 // L.1 ≤ U'0} :=
    card_prod_subtype_right (P := fun (L : N1) (U' : Ne') ↦ L.1 ≤ U'.1)
      (fun U' ↦ hU'_nd_const U' ⟨U'0, hU'0⟩)
  let qR : ℝ := Matrix.fixedFieldCard (starRingEnd E)
  have hqR_gt : 1 < qR := by
    change (1 : ℝ) < (Matrix.fixedFieldCard (starRingEnd E) : ℝ)
    exact_mod_cast FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
      (σ := starRingEnd E)
  have hN1_real : (Fintype.card N1 : ℝ) = unitaryNondegenerateLineCount qR (e + e') := by
    rw [← Nat.card_eq_fintype_card, natCard_unitaryNondegenerateSubspaces_one hHerm hND, hd]
  have hN1U_real : (Fintype.card N1U : ℝ) = unitaryNondegenerateLineCount qR e := by
    rw [← Nat.card_eq_fintype_card, natCard_le_nondegLines Φ U,
      natCard_unitaryNondegenerateSubspaces_one (isSymm_hermitianRestrict hHerm U)
        (mem_unitaryNondegenerateSubspaces_iff.mp hU).2,
      (mem_unitaryNondegenerateSubspaces_iff.mp hU).1]
  have hN1U'0_real :
      (Fintype.card {L : N1 // L.1 ≤ U'0} : ℝ) = unitaryNondegenerateLineCount qR e' := by
    rw [← Nat.card_eq_fintype_card, natCard_le_nondegLines Φ U'0,
      natCard_unitaryNondegenerateSubspaces_one (isSymm_hermitianRestrict hHerm U'0)
        (mem_unitaryNondegenerateSubspaces_iff.mp hU'0).2,
      (mem_unitaryNondegenerateSubspaces_iff.mp hU'0).1]
  have hN1_pos : (0 : ℝ) < Fintype.card N1 := by
    rw [← Nat.card_eq_fintype_card]
    have : Nonempty N1 := ⟨⟨Lnd0, hLnd0⟩⟩
    exact_mod_cast Nat.card_pos (α := N1)
  have hPNU_real : (Fintype.card PNU : ℝ) =
      (Fintype.card Ne' : ℝ) * unitaryDirectSumNondegTerm qR e e' := by
    rw [unitaryDirectSumNondegTerm_eq_lineCount hqR_gt he he']
    exact double_count_term_eq (c := (cnd : ℝ)) (d := (Fintype.card PN : ℝ)) (hN1_real ▸ hN1_pos)
      (by exact_mod_cast hPNU_card) (by rw [← hN1_real]; exact_mod_cast hPN_card_left)
      (by rw [← hN1U'0_real]; exact_mod_cast hPN_card_right) hN1U_real
  have hqR_d : 0 < unitaryIsotropicLineCount qR (e + e') := by
    rw [unitaryIsotropicLineCount_def]
    have h1 : (-1 : ℝ) ^ (e + e') < qR ^ (e + e') :=
      lt_of_le_of_lt (neg_one_pow_le_one_real _) (one_lt_pow₀ hqR_gt (by omega))
    have h2 : (-1 : ℝ) ^ (e + e' - 1) < qR ^ (e + e' - 1) :=
      lt_of_le_of_lt (neg_one_pow_le_one_real _) (one_lt_pow₀ hqR_gt (by omega))
    exact div_pos (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)) (by nlinarith)
  have hI1_real : (Fintype.card I1 : ℝ) = unitaryIsotropicLineCount qR (e + e') := by
    rw [← Nat.card_eq_fintype_card, natCard_unitaryIsotropicLines hHerm hND, hd]
  have hI1_ne : Nonempty I1 := (Nat.card_pos_iff.mp
    (by rw [Nat.card_eq_fintype_card]; exact_mod_cast (by linarith : (0 : ℝ) < Fintype.card I1))).1
  obtain ⟨Liso0, hLiso0⟩ := hI1_ne
  let ciso := Fintype.card {U' : Ne' // Liso0 ≤ U'.1}
  let PI := {p : I1 × Ne' // p.1.1 ≤ p.2.1}
  let _ := Fintype.ofFinite PI
  have hPIU_card : Fintype.card PIU = Fintype.card I1U * ciso :=
    card_prod_subtype_left (P := fun (L : I1U) (U' : Ne') ↦ L.1.1 ≤ U'.1)
      (fun L ↦ hiso_fib_const L.1 ⟨Liso0, hLiso0⟩)
  have hPI_card_left : Fintype.card PI = Fintype.card I1 * ciso :=
    card_prod_subtype_left (P := fun (L : I1) (U' : Ne') ↦ L.1 ≤ U'.1)
      (fun L ↦ hiso_fib_const L ⟨Liso0, hLiso0⟩)
  have hPI_card_right :
      Fintype.card PI = Fintype.card Ne' * Fintype.card {L : I1 // L.1 ≤ U'0} :=
    card_prod_subtype_right (P := fun (L : I1) (U' : Ne') ↦ L.1 ≤ U'.1)
      (fun U' ↦ hU'_iso_const U' ⟨U'0, hU'0⟩)
  have hI1U_real : (Fintype.card I1U : ℝ) = unitaryIsotropicLineCount qR e := by
    rw [← Nat.card_eq_fintype_card, natCard_le_isoLines Φ U,
      natCard_unitaryIsotropicLines (isSymm_hermitianRestrict hHerm U)
        (mem_unitaryNondegenerateSubspaces_iff.mp hU).2,
      (mem_unitaryNondegenerateSubspaces_iff.mp hU).1]
  have hI1U'0_real :
      (Fintype.card {L : I1 // L.1 ≤ U'0} : ℝ) = unitaryIsotropicLineCount qR e' := by
    rw [← Nat.card_eq_fintype_card, natCard_le_isoLines Φ U'0,
      natCard_unitaryIsotropicLines (isSymm_hermitianRestrict hHerm U'0)
        (mem_unitaryNondegenerateSubspaces_iff.mp hU'0).2,
      (mem_unitaryNondegenerateSubspaces_iff.mp hU'0).1]
  have hPIU_real : (Fintype.card PIU : ℝ) =
      (Fintype.card Ne' : ℝ) * unitaryDirectSumIsoTerm qR e e' := by
    rw [unitaryDirectSumIsoTerm_eq_lineCount hqR_gt he he']
    exact double_count_term_eq (c := (ciso : ℝ)) (d := (Fintype.card PI : ℝ)) hqR_d
      (by exact_mod_cast hPIU_card) (by rw [← hI1_real]; exact_mod_cast hPI_card_left)
      (by rw [← hI1U'0_real]; exact_mod_cast hPI_card_right) hI1U_real
  have hpart : (Fintype.card Good : ℝ) + (Fintype.card Bad : ℝ) = Fintype.card Ne' := by
    exact_mod_cast (by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.sumCompl (fun U' : Ne' ↦ IsCompl U U'.1)) :
      Fintype.card Good + Fintype.card Bad = Fintype.card Ne')
  have hNe'_pos : (0 : ℝ) < Fintype.card Ne' := by
    rw [← Nat.card_eq_fintype_card]
    have : Nonempty Ne' := ⟨⟨U'0, hU'0⟩⟩
    exact_mod_cast Nat.card_pos (α := Ne')
  have hcast : (Fintype.card Bad : ℝ) ≤ (Fintype.card PNU : ℝ) + (Fintype.card PIU : ℝ) := by
    exact_mod_cast hbad_le
  simp only [Nat.card_eq_fintype_card]
  rw [le_div_iff₀ hNe'_pos]
  linarith [hPNU_real, hPIU_real]

end DoubleCounting

/-! ### 3. Rational Proportion Bounds and Sharpness Witness -/

section ProportionBounds

private lemma neg_one_pow_le_one_div_pow {q : ℝ} (hq : 2 ≤ q) (k : ℕ) :
    (q ^ k - (-1 : ℝ) ^ k) / q ^ k ≤ 1 + q⁻¹ ^ k := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hneg : -((-1 : ℝ) ^ k) ≤ 1 := by rcases neg_one_pow_eq_or ℝ k with h | h <;> linarith
  rw [div_le_iff₀ (pow_pos hq0 k), one_add_mul, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero k hq0.ne')]
  linarith

private lemma neg_one_pow_ge_one_sub_inv_pow {q : ℝ} (hq : 2 ≤ q) (k : ℕ) :
    1 - q⁻¹ ^ k ≤ (q ^ k - (-1 : ℝ) ^ k) / q ^ k := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hneg : (-1 : ℝ) ^ k ≤ 1 := neg_one_pow_le_one_real k
  rw [le_div_iff₀ (pow_pos hq0 k), sub_mul, one_mul, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero k hq0.ne')]
  linarith

private lemma unit_factor_nonneg {q : ℝ} (hq : 2 ≤ q) (k : ℕ) :
    0 ≤ (q ^ k - (-1 : ℝ) ^ k) / q ^ k := by
  have hq0 : (0 : ℝ) < q := by linarith
  have h := neg_one_pow_ge_one_sub_inv_pow hq k
  have hinv : q⁻¹ ^ k ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr hq0.le) ((inv_le_one₀ hq0).mpr (by linarith))
  linarith

private lemma unit_factor_upper {q : ℝ} (hq : 2 ≤ q) {k : ℕ} (hk : 2 ≤ k) :
    (q ^ k - (-1 : ℝ) ^ k) / q ^ k ≤ (q ^ 3 + 1) / q ^ 3 := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hqinv : 0 < q⁻¹ := inv_pos.mpr hq0
  have hqinv_le : q⁻¹ ≤ 1 := (inv_le_one₀ hq0).mpr (by linarith)
  rw [show (q ^ 3 + 1) / q ^ 3 = 1 + q⁻¹ ^ 3 by rw [inv_pow]; field_simp [pow_ne_zero 3 hq0.ne']]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, neg_one_pow_two_mul_real]
    rw [div_le_iff₀ (pow_pos hq0 _)]
    have hpow : 0 ≤ q⁻¹ ^ 3 * q ^ (m + m) := by positivity
    nlinarith [h1]
  · have hm : 1 ≤ m := by omega
    have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, neg_one_pow_two_mul_real]; simp
    have hinv_le : q⁻¹ ^ (2 * m + 1) ≤ q⁻¹ ^ 3 :=
      pow_le_pow_of_le_one hqinv.le hqinv_le (by omega)
    exact (neg_one_pow_le_one_div_pow hq (2 * m + 1)).trans (by linarith)

private lemma unit_factor_lower {q : ℝ} (hq : 2 ≤ q) {k : ℕ} (hk : 3 ≤ k) :
    (q ^ 4 - 1) / q ^ 4 ≤ (q ^ k - (-1 : ℝ) ^ k) / q ^ k := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hqinv : 0 < q⁻¹ := inv_pos.mpr hq0
  have hqinv_le : q⁻¹ ≤ 1 := (inv_le_one₀ hq0).mpr (by linarith)
  rw [show (q ^ 4 - 1) / q ^ 4 = 1 - q⁻¹ ^ 4 by rw [inv_pow]; field_simp [pow_ne_zero 4 hq0.ne']]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hinv_le : q⁻¹ ^ (m + m) ≤ q⁻¹ ^ 4 :=
      pow_le_pow_of_le_one hqinv.le hqinv_le (by omega)
    linarith [neg_one_pow_ge_one_sub_inv_pow hq (m + m)]
  · have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, neg_one_pow_two_mul_real]; simp
    rw [le_div_iff₀ (pow_pos hq0 _), sub_mul, one_mul]
    have hpos : 0 ≤ q⁻¹ ^ 4 * q ^ (2 * m + 1) := by positivity
    linarith [h1]

private lemma unit_factor_pair_upper {q : ℝ} (hq : 2 ≤ q) {k : ℕ} (hk : 2 ≤ k) :
    ((q ^ k - (-1 : ℝ) ^ k) / q ^ k) * ((q ^ (k - 1) - (-1 : ℝ) ^ (k - 1)) / q ^ (k - 1)) ≤
      ((q ^ 2 - 1) * (q + 1)) / q ^ 3 := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hbd : (q ^ 3 + 1) / q ^ 3 ≤ ((q ^ 2 - 1) * (q + 1)) / q ^ 3 := by
    rw [div_le_div_iff_of_pos_right (pow_pos hq0 3)]; nlinarith
  have h1_le : 1 ≤ ((q ^ 2 - 1) * (q + 1)) / q ^ 3 := by rw [one_le_div (pow_pos hq0 3)]; nlinarith
  have hpos_k1 : 0 ≤ (q ^ (k - 1) - (-1 : ℝ) ^ (k - 1)) / q ^ (k - 1) :=
    unit_factor_nonneg hq (k - 1)
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm1 : 1 ≤ m := by omega
    by_cases hm : m = 1
    · subst hm
      have heq : ((q ^ 2 - (-1 : ℝ) ^ 2) / q ^ 2) *
          ((q ^ (2 - 1) - (-1 : ℝ) ^ (2 - 1)) / q ^ (2 - 1)) = ((q ^ 2 - 1) * (q + 1)) / q ^ 3 := by
        simp only [Nat.reduceSub, pow_one, even_two, Even.neg_pow, one_pow, sub_neg_eq_add]
        field_simp [hq0.ne']
      exact heq.le
    · have h_even : (q ^ (m + m) - (-1 : ℝ) ^ (m + m)) / q ^ (m + m) ≤ 1 := by
        have h1 : (-1 : ℝ) ^ (m + m) = 1 := by rw [← two_mul, neg_one_pow_two_mul_real]
        rw [div_le_one (pow_pos hq0 _), h1]; linarith
      have h_odd : (q ^ (m + m - 1) - (-1 : ℝ) ^ (m + m - 1)) / q ^ (m + m - 1) ≤
          (q ^ 3 + 1) / q ^ 3 := unit_factor_upper hq (by omega)
      exact (mul_le_mul h_even h_odd hpos_k1 (by norm_num)).trans (by linarith)
  · have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, neg_one_pow_two_mul_real]; simp
    have h2 : (-1 : ℝ) ^ (2 * m) = 1 := neg_one_pow_two_mul_real m
    have h_prod_le_one :
        ((q ^ (2 * m + 1) - (-1 : ℝ) ^ (2 * m + 1)) / q ^ (2 * m + 1)) *
          ((q ^ (2 * m) - (-1 : ℝ) ^ (2 * m)) / q ^ (2 * m)) ≤ 1 := by
      rw [h1, h2, sub_neg_eq_add, div_mul_div_comm,
        div_le_one (mul_pos (pow_pos hq0 _) (pow_pos hq0 _))]
      have hq2m : 0 ≤ q ^ (2 * m) * (q - 1) := mul_nonneg (pow_nonneg hq0.le _) (by linarith)
      have hpow : q ^ (2 * m + 1) = q ^ (2 * m) * q := pow_succ q (2 * m)
      nlinarith [hpow]
    simp only [Nat.add_sub_cancel] at hpos_k1 ⊢
    exact h_prod_le_one.trans h1_le

private lemma unit_factor_pair_lower {q : ℝ} (hq : 2 ≤ q) {d : ℕ} (hd : 4 ≤ d) :
    (q ^ 4 - 1) / q ^ 4 ≤
      ((q ^ d - (-1 : ℝ) ^ d) / q ^ d) * ((q ^ (d - 1) - (-1 : ℝ) ^ (d - 1)) / q ^ (d - 1)) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have h4pos : 0 < (q ^ 4 - 1) / q ^ 4 :=
    div_pos (sub_pos.mpr (one_lt_pow₀ (by linarith) (by norm_num))) (pow_pos hq0 4)
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h_even := unit_factor_lower hq (k := m + m) (by omega)
    have h_odd : 1 ≤ (q ^ (m + m - 1) - (-1 : ℝ) ^ (m + m - 1)) / q ^ (m + m - 1) := by
      have h1 : (-1 : ℝ) ^ (m + m - 1) = -1 := Odd.neg_one_pow ⟨m - 1, by omega⟩
      rw [le_div_iff₀ (pow_pos hq0 _), one_mul, h1]; linarith
    simpa only [mul_one] using mul_le_mul h_even h_odd (by norm_num) (le_trans h4pos.le h_even)
  · have h_odd : 1 ≤ (q ^ (2 * m + 1) - (-1 : ℝ) ^ (2 * m + 1)) / q ^ (2 * m + 1) := by
      have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, neg_one_pow_two_mul_real]; simp
      rw [le_div_iff₀ (pow_pos hq0 _), one_mul, h1]; linarith
    have h_even := unit_factor_lower hq (k := 2 * m) (by omega)
    simp only [Nat.add_sub_cancel]
    simpa only [one_mul] using mul_le_mul h_odd h_even h4pos.le (by linarith [h_odd])

private lemma term_sum_le_nine_div_five_of_e_one {q : ℝ} (hq : 2 ≤ q) {e' : ℕ} (he' : 2 ≤ e') :
    unitaryDirectSumNondegTerm q 1 e' + unitaryDirectSumIsoTerm q 1 e' ≤ 9 / (5 * q ^ 2) := by
  rw [unitaryDirectSumIsoTerm_one_left, add_zero, unitaryDirectSumNondegTerm_def]
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : q + 1 ≠ 0 := by linarith
  have hqinv : q⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ hq0 (by norm_num)).mpr hq
  have hnum : (q ^ e' - (-1 : ℝ) ^ e') / q ^ e' ≤ 9 / 8 := by
    calc (q ^ e' - (-1 : ℝ) ^ e') / q ^ e' ≤ (q ^ 3 + 1) / q ^ 3 := unit_factor_upper hq he'
      _ = 1 + q⁻¹ ^ 3 := by rw [inv_pow]; field_simp [pow_ne_zero 3 hq0.ne']
      _ ≤ 1 + (2 : ℝ)⁻¹ ^ 3 := by gcongr
      _ = 9 / 8 := by norm_num
  have hden : 15 / 16 ≤ (q ^ (1 + e') - (-1 : ℝ) ^ (1 + e')) / q ^ (1 + e') := by
    calc (15 : ℝ) / 16 = 1 - (2 : ℝ)⁻¹ ^ 4 := by norm_num
      _ ≤ 1 - q⁻¹ ^ 4 := by gcongr
      _ = (q ^ 4 - 1) / q ^ 4 := by rw [inv_pow]; field_simp [pow_ne_zero 4 hq0.ne']
      _ ≤ (q ^ (1 + e') - (-1 : ℝ) ^ (1 + e')) / q ^ (1 + e') := unit_factor_lower hq (by omega)
  have hrew : ((q ^ 1 - (-1 : ℝ) ^ 1) * (q ^ e' - (-1 : ℝ) ^ e')) /
      (q * (q + 1) * (q ^ (1 + e') - (-1 : ℝ) ^ (1 + e'))) =
      ((q ^ e' - (-1 : ℝ) ^ e') / q ^ e') /
        (q ^ 2 * ((q ^ (1 + e') - (-1 : ℝ) ^ (1 + e')) / q ^ (1 + e'))) := by
    rw [show q ^ 1 - (-1 : ℝ) ^ 1 = q + 1 by ring, show q ^ (1 + e') = q * q ^ e' by
      rw [add_comm, pow_succ']]
    field_simp [hq0.ne', hq1, pow_ne_zero e' hq0.ne']
  rw [hrew, div_le_iff₀ (mul_pos (pow_pos hq0 2) (by linarith))]
  have hcmp : (9 : ℝ) / 8 ≤ 9 / (5 * q ^ 2) * (q ^ 2 * (15 / 16)) := by
    field_simp [hq0.ne']; norm_num
  have hbd2 : 9 / (5 * q ^ 2) * (q ^ 2 * (15 / 16)) ≤
      9 / (5 * q ^ 2) * (q ^ 2 * ((q ^ (1 + e') - (-1 : ℝ) ^ (1 + e')) / q ^ (1 + e'))) := by
    gcongr
  linarith

private lemma term_sum_le_nine_div_five_of_ge_two {q : ℝ} (hq : 2 ≤ q) {e e' : ℕ}
    (he : 2 ≤ e) (he' : 2 ≤ e') :
    unitaryDirectSumNondegTerm q e e' + unitaryDirectSumIsoTerm q e e' ≤ 9 / (5 * q ^ 2) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : q + 1 ≠ 0 := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hq2m1 : 0 < q ^ 2 - 1 := by nlinarith
  have hq4gt : 1 < q ^ 4 := one_lt_pow₀ (by linarith) (by norm_num)
  have hq4m1 : q ^ 4 - 1 ≠ 0 := (sub_pos.mpr hq4gt).ne'
  have hq2p1 : q ^ 2 + 1 ≠ 0 := by nlinarith
  have h4pos : 0 < (q ^ 4 - 1) / q ^ 4 := div_pos (sub_pos.mpr hq4gt) (pow_pos hq0 4)
  have hd_pos : 0 < (q ^ (e + e') - (-1 : ℝ) ^ (e + e')) / q ^ (e + e') :=
    lt_of_lt_of_le h4pos (unit_factor_lower hq (by omega : 3 ≤ e + e'))
  have hd_pair_pos : 0 < ((q ^ (e + e') - (-1 : ℝ) ^ (e + e')) / q ^ (e + e')) *
      ((q ^ (e + e' - 1) - (-1 : ℝ) ^ (e + e' - 1)) / q ^ (e + e' - 1)) :=
    lt_of_lt_of_le h4pos (unit_factor_pair_lower hq (by omega : 4 ≤ e + e'))
  have hT1_rew : unitaryDirectSumNondegTerm q e e' =
      (((q ^ e - (-1 : ℝ) ^ e) / q ^ e) * ((q ^ e' - (-1 : ℝ) ^ e') / q ^ e')) /
        (q * (q + 1) * ((q ^ (e + e') - (-1 : ℝ) ^ (e + e')) / q ^ (e + e'))) := by
    rw [unitaryDirectSumNondegTerm_def, pow_add]
    field_simp [hq0.ne', hq1, pow_ne_zero e hq0.ne', pow_ne_zero e' hq0.ne']
  have hT2_rew : unitaryDirectSumIsoTerm q e e' =
      ((((q ^ e - (-1 : ℝ) ^ e) / q ^ e) * ((q ^ (e - 1) - (-1 : ℝ) ^ (e - 1)) / q ^ (e - 1))) *
          (((q ^ e' - (-1 : ℝ) ^ e') / q ^ e') *
            ((q ^ (e' - 1) - (-1 : ℝ) ^ (e' - 1)) / q ^ (e' - 1)))) /
        (q * (q ^ 2 - 1) * (((q ^ (e + e') - (-1 : ℝ) ^ (e + e')) / q ^ (e + e')) *
          ((q ^ (e + e' - 1) - (-1 : ℝ) ^ (e + e' - 1)) / q ^ (e + e' - 1)))) := by
    have hpowA : q ^ (e + e') = q ^ e * q ^ e' := pow_add q e e'
    have hpowB : q ^ (e + e' - 1) = q * (q ^ (e - 1) * q ^ (e' - 1)) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    rw [unitaryDirectSumIsoTerm_def, hpowA, hpowB]
    field_simp [hq0.ne', hq2m1.ne', pow_ne_zero e hq0.ne', pow_ne_zero (e - 1) hq0.ne',
      pow_ne_zero e' hq0.ne', pow_ne_zero (e' - 1) hq0.ne']
  have hT1_bd : unitaryDirectSumNondegTerm q e e' ≤
      (q ^ 2 - q + 1) ^ 2 / (q ^ 3 * (q - 1) * (q ^ 2 + 1)) := by
    rw [hT1_rew]
    have hnum := mul_le_mul (unit_factor_upper hq he) (unit_factor_upper hq he')
      (unit_factor_nonneg hq e') (by positivity)
    have hden : q * (q + 1) * ((q ^ 4 - 1) / q ^ 4) ≤
        q * (q + 1) * ((q ^ (e + e') - (-1 : ℝ) ^ (e + e')) / q ^ (e + e')) := by
      have hlow := unit_factor_lower hq (by omega : 3 ≤ e + e'); gcongr
    calc _ ≤ (((q ^ 3 + 1) / q ^ 3) * ((q ^ 3 + 1) / q ^ 3)) /
          (q * (q + 1) * ((q ^ 4 - 1) / q ^ 4)) :=
          div_le_div₀ (by positivity) hnum (mul_pos (mul_pos hq0 (by linarith)) h4pos) hden
      _ = (q ^ 2 - q + 1) ^ 2 / (q ^ 3 * (q - 1) * (q ^ 2 + 1)) := by
          field_simp [hq0.ne', hq1, hqm1.ne', hq4m1, hq2p1]; ring
  have hT2_bd : unitaryDirectSumIsoTerm q e e' ≤
      ((q ^ 2 - 1) * (q + 1)) / (q ^ 3 * (q - 1) * (q ^ 2 + 1)) := by
    rw [hT2_rew]
    have hpos2 : 0 ≤ ((q ^ e' - (-1 : ℝ) ^ e') / q ^ e') *
        ((q ^ (e' - 1) - (-1 : ℝ) ^ (e' - 1)) / q ^ (e' - 1)) :=
      mul_nonneg (unit_factor_nonneg hq e') (unit_factor_nonneg hq (e' - 1))
    have hnum := mul_le_mul (unit_factor_pair_upper hq he) (unit_factor_pair_upper hq he') hpos2
      (div_nonneg (mul_nonneg hq2m1.le (by linarith)) (by positivity))
    have hden : q * (q ^ 2 - 1) * ((q ^ 4 - 1) / q ^ 4) ≤
        q * (q ^ 2 - 1) * (((q ^ (e + e') - (-1 : ℝ) ^ (e + e')) / q ^ (e + e')) *
          ((q ^ (e + e' - 1) - (-1 : ℝ) ^ (e + e' - 1)) / q ^ (e + e' - 1))) := by
      have hlow := unit_factor_pair_lower hq (by omega : 4 ≤ e + e'); gcongr
    calc _ ≤ ((((q ^ 2 - 1) * (q + 1)) / q ^ 3) * (((q ^ 2 - 1) * (q + 1)) / q ^ 3)) /
          (q * (q ^ 2 - 1) * ((q ^ 4 - 1) / q ^ 4)) :=
          div_le_div₀ (by positivity) hnum (mul_pos (mul_pos hq0 hq2m1) h4pos) hden
      _ = ((q ^ 2 - 1) * (q + 1)) / (q ^ 3 * (q - 1) * (q ^ 2 + 1)) := by
          field_simp [hq0.ne', hq1, hqm1.ne', hq2m1.ne', hq4m1, hq2p1]; ring
  have hsum : (q ^ 2 - q + 1) ^ 2 / (q ^ 3 * (q - 1) * (q ^ 2 + 1)) +
      ((q ^ 2 - 1) * (q + 1)) / (q ^ 3 * (q - 1) * (q ^ 2 + 1)) ≤ 9 / (5 * q ^ 2) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 0 ≤ (q - 2) * (4 * q ^ 2 + 4 * q - 3) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  linarith

private lemma term_sum_one_one {q : ℝ} (hq : 2 ≤ q) :
    unitaryDirectSumNondegTerm q 1 1 + unitaryDirectSumIsoTerm q 1 1 = 1 / (q * (q - 1)) := by
  rw [unitaryDirectSumIsoTerm_one_left, add_zero, unitaryDirectSumNondegTerm_def,
    show (1 + 1 : ℕ) = 2 by rfl]
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : q + 1 ≠ 0 := by linarith
  have hqm1 : q - 1 ≠ 0 := by linarith
  have hq2m1 : q ^ 2 - 1 ≠ 0 := by nlinarith
  norm_num
  field_simp [hq0.ne', hq1, hqm1, hq2m1]
  ring

/-- Sharp upper bound `T₁ + T₂ ≤ 9 / (5 * q ^ 2)` whenever `(e, e', q) ≠ (1, 1, 2)`. -/
theorem unitaryDirectSumTerm_sum_le_nine_div_five_sq {q : ℝ} (hq : 2 ≤ q) {e e' : ℕ}
    (he : 1 ≤ e) (he' : 1 ≤ e') (hne : e = 1 → e' = 1 → 3 ≤ q) :
    unitaryDirectSumNondegTerm q e e' + unitaryDirectSumIsoTerm q e e' ≤ 9 / (5 * q ^ 2) := by
  by_cases he1 : e = 1
  · subst he1
    by_cases he'1 : e' = 1
    · subst he'1
      have hq3 := hne rfl rfl
      rw [term_sum_one_one hq,
        div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
      nlinarith
    · exact term_sum_le_nine_div_five_of_e_one hq (by omega)
  · by_cases he'1 : e' = 1
    · subst he'1
      rw [unitaryDirectSumNondegTerm_comm, unitaryDirectSumIsoTerm_comm]
      exact term_sum_le_nine_div_five_of_e_one hq (by omega)
    · exact term_sum_le_nine_div_five_of_ge_two hq (by omega) (by omega)

/-- Uniform upper bound `T₁ + T₂ ≤ 2 / q ^ 2` for all `q ≥ 2` and `e, e' ≥ 1`. -/
theorem unitaryDirectSumTerm_sum_le_two_div_sq {q : ℝ} (hq : 2 ≤ q) {e e' : ℕ}
    (he : 1 ≤ e) (he' : 1 ≤ e') :
    unitaryDirectSumNondegTerm q e e' + unitaryDirectSumIsoTerm q e e' ≤ 2 / q ^ 2 := by
  by_cases h11 : e = 1 ∧ e' = 1
  · rcases h11 with ⟨rfl, rfl⟩
    rw [term_sum_one_one hq, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
    nlinarith
  · have hnine := unitaryDirectSumTerm_sum_le_nine_div_five_sq hq he he'
      fun h1 h2 ↦ False.elim (h11 ⟨h1, h2⟩)
    have hcmp : 9 / (5 * q ^ 2) ≤ 2 / q ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact hnine.trans hcmp

/-- **Forms Theorem 4.1**: the proportion of nondegenerate `e'`-subspaces `U'` complementary to
a fixed nondegenerate `e`-subspace `U` (`V = U ⊕ U'`, `dim V = e + e'`) is at least
`1 - 2 / q ^ 2`. -/
theorem unitary_directSum_proportion_ge_two {E V : Type*} [Field E] [Finite E] [StarRing E]
    [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {e e' : ℕ} (he : 1 ≤ e) (he' : 1 ≤ e') (hd : Module.finrank E V = e + e')
    {U : Submodule E V} (hU : U ∈ unitaryNondegenerateSubspaces Φ e) :
    1 - 2 / (Matrix.fixedFieldCard (starRingEnd E) : ℝ) ^ 2 ≤
      (Nat.card {U' : unitaryNondegenerateSubspaces Φ e' // IsCompl U U'.1} : ℝ) /
        (Nat.card (unitaryNondegenerateSubspaces Φ e') : ℝ) := by
  have hq : (2 : ℝ) ≤ Matrix.fixedFieldCard (starRingEnd E) := by
    exact_mod_cast FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
      (σ := starRingEnd E)
  have hbd := unitary_directSum_proportion_ge_bound hHerm hND he he' hd hU
  have hsum := unitaryDirectSumTerm_sum_le_two_div_sq hq he he'
  linarith

/-- **Forms Theorem 1.1(b)**: whenever `(e, e', q) ≠ (1, 1, 2)`, the proportion of
nondegenerate `e'`-subspaces `U'` complementary to `U` (`V = U ⊕ U'`) is at least
`1 - 9 / (5 * q ^ 2)`. -/
theorem unitary_directSum_proportion_ge_nine_fifths {E V : Type*} [Field E] [Finite E]
    [StarRing E] [hinv : FiniteField.IsQuadraticInvolution (starRingEnd E)]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    {Φ : V →ₗ[E] V →ₛₗ[starRingEnd E] E} (hHerm : Φ.flip.IsSymm) (hND : Φ.SeparatingLeft)
    {e e' : ℕ} (he : 1 ≤ e) (he' : 1 ≤ e') (hd : Module.finrank E V = e + e')
    (hne : ¬ (e = 1 ∧ e' = 1 ∧ Matrix.fixedFieldCard (starRingEnd E) = 2))
    {U : Submodule E V} (hU : U ∈ unitaryNondegenerateSubspaces Φ e) :
    1 - 9 / (5 * (Matrix.fixedFieldCard (starRingEnd E) : ℝ) ^ 2) ≤
      (Nat.card {U' : unitaryNondegenerateSubspaces Φ e' // IsCompl U U'.1} : ℝ) /
        (Nat.card (unitaryNondegenerateSubspaces Φ e') : ℝ) := by
  have hq_nat : 2 ≤ Matrix.fixedFieldCard (starRingEnd E) :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := starRingEnd E)
  have hq : (2 : ℝ) ≤ Matrix.fixedFieldCard (starRingEnd E) := by exact_mod_cast hq_nat
  have hq3 : e = 1 → e' = 1 → (3 : ℝ) ≤ Matrix.fixedFieldCard (starRingEnd E) := fun h1 h2 ↦ by
    have hq_ne : Matrix.fixedFieldCard (starRingEnd E) ≠ 2 := fun hq2 ↦ hne ⟨h1, h2, hq2⟩
    exact_mod_cast (by omega : 3 ≤ Matrix.fixedFieldCard (starRingEnd E))
  have hbd := unitary_directSum_proportion_ge_bound hHerm hND he he' hd hU
  have hsum := unitaryDirectSumTerm_sum_le_nine_div_five_sq hq he he' hq3
  linarith

/-- Sharpness witness at `(q, e, e') = (2, 1, 1)`:
`T₁(2, 1, 1) + T₂(2, 1, 1) = 1 / 2 = 2 / q ^ 2`. -/
theorem unitaryDirectSumTerm_sum_one_one_two :
    unitaryDirectSumNondegTerm 2 1 1 + unitaryDirectSumIsoTerm 2 1 1 = 1 / 2 := by
  norm_num [unitaryDirectSumNondegTerm_def, unitaryDirectSumIsoTerm_def]

end ProportionBounds

end SingerCycle
