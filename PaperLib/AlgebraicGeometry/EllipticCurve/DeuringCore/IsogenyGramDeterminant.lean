module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.NumberTheory.Divisors
public import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular

import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.HomModuleRank
import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.IsogenyRankBound
import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.IsogenyTorsionCounting
import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.QuaternionMaximalOrder
import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.SupersingularCurveMass
import PaperLib.AlgebraicGeometry.EllipticCurve.SupersingularAut
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.WeilPairing
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.Bilinear
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.WeilPairing.RootsOfUnity
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Verschiebung.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny

/-!
# Supersingular Isogeny Counting, Gram Matrix Positive Definiteness, and Determinant `p²`

## Main definitions

- `PaperLib.WeierstrassCurve.isogenousSupersingularJSet`,
  `PaperLib.WeierstrassCurve.homGramMatrix`, `PaperLib.WeierstrassCurve.relFrobPrecompRange`.

## Main results

Under standard Lean axioms, proves `PaperLib.WeierstrassCurve.sum_inv_natCard_hom_degree_eq_sigma`,
`PaperLib.WeierstrassCurve.homGramMatrix_posDef`,
`PaperLib.WeierstrassCurve.natCard_hom_quotient_relFrobPrecompRange`,
`PaperLib.WeierstrassCurve.det_homGramMatrix_of_isogenous` (`p ^ 2`), and
`PaperLib.WeierstrassCurve.det_homGramMatrix_self`, together with a char-`2` example on
`deuringNormalForm (0 : AlgebraicClosure (ZMod 2))`.

## References

- M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*,
  Abh. Math. Sem. Hansischen Univ. **14** (1941), 197–272.
- J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics, vol. 288, Springer, 2021.
-/

public section

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve
open PaperLib.WeierstrassCurve TauCeti
open TauCeti.Isogeny (Hom)
open scoped Matrix
universe u
noncomputable section

private abbrev degP {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₂.IsElliptic] (x y : Hom W₁.toAffine W₂.toAffine) : ℤ :=
  QuadraticMap.polar (fun h ↦ (h.degree : ℤ)) x y

private lemma degP_comm {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₂.IsElliptic] (x y : Hom W₁.toAffine W₂.toAffine) : degP x y = degP y x :=
  QuadraticMap.polar_comm _ x y

private lemma degP_self {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₂.IsElliptic] (x : Hom W₁.toAffine W₂.toAffine) : degP x x = 2 * (x.degree : ℤ) :=
  Hom.polar_degree_self x

private lemma exists_mulVec_eq_zero_of_det_eq_zero {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] {A : Matrix ι ι K} (hdet : A.det = 0) : ∃ v : ι → K, v ≠ 0 ∧ A *ᵥ v = 0 := by
  have hnot : ¬ Function.Injective A.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  by_contra h; exact hnot fun x y hxy ↦ by_contra fun hne ↦
    h ⟨x - y, sub_ne_zero.mpr hne, by rw [Matrix.mulVec_sub, hxy, sub_self]⟩

private lemma orthogonal_basis_of_symm {K : Type*} [Field K] [Invertible (2 : K)]
    {G : Matrix (Fin 4) (Fin 4) K} (hG : G.IsSymm) :
    ∃ u : Module.Basis (Fin 4) K (Fin 4 → K), (Matrix.toLinearMap₂' K G).IsOrthoᵢ u := by
  obtain ⟨v0, hv0⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := Matrix.toLinearMap₂' K G)
    ⟨fun x y ↦ by simpa [Matrix.toLinearMap₂'_apply'] using hG.dotProduct_mulVec_comm (x := x)⟩
  let e := finCongr (Module.finrank_fin_fun K (n := 4)); exact ⟨v0.reindex e, fun _ _ hij ↦ by
    simpa [Function.onFun, Module.Basis.reindex_apply] using hv0 (e.symm.injective.ne hij)⟩

private def modBasisMap {M : Type*} [AddCommGroup M] (b : Module.Basis (Fin 4) ℤ M) (q : ℕ) :
    M →+ (Fin 4 → ZMod q) :=
  ⟨⟨fun x i ↦ (b.repr x i : ZMod q), by ext; simp⟩, fun _ _ ↦ by ext; simp⟩

private lemma modBasisMap_surjective {M : Type*} [AddCommGroup M] (b : Module.Basis (Fin 4) ℤ M)
    (q : ℕ) [NeZero q] : Function.Surjective (modBasisMap b q) := fun v ↦
  ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (v i).val), by ext i; simp [modBasisMap]⟩

private lemma mem_ker_modBasisMap_iff {M : Type*} [AddCommGroup M] (b : Module.Basis (Fin 4) ℤ M)
    (q : ℕ) (x : M) : x ∈ (modBasisMap b q).ker ↔ ∃ g : M, (q : ℤ) • g = x := by
  rw [AddMonoidHom.mem_ker]; refine ⟨fun hx ↦ ?_, fun ⟨g, hg⟩ ↦ by subst hg; ext; simp⟩
  choose c hc using fun i : Fin 4 ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp (congr_fun hx i)
  exact ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm c),
    b.repr.injective (Finsupp.ext fun i ↦ by simp [hc i, mul_comm])⟩

private lemma index_range_zsmul {M : Type*} [AddCommGroup M] (b : Module.Basis (Fin 4) ℤ M)
    (q : ℕ) [NeZero q] :
    ((LinearMap.range ((q : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))).toAddSubgroup).index = q ^ 4 := by
  rw [AddSubgroup.index_eq_card, ← Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq
    (AddSubgroup.ext fun x ↦ (mem_ker_modBasisMap_iff b q x).trans
      (by simp [LinearMap.mem_range]) : (modBasisMap b q).ker = _)).toEquiv,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
      (modBasisMap_surjective b q)).toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

private lemma sum_zsmul_eq_repr_symm {ι M : Type*} [Fintype ι] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) (c : ι → ℤ) :
    (∑ j, c j • b j) = b.repr.symm (Finsupp.equivFunOnFinite.symm c) := by
  rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (fun i ↦ zero_smul ℤ (b i))]; rfl

private lemma repr_sum_zsmul {ι M : Type*} [Fintype ι] [AddCommGroup M] (b : Module.Basis ι ℤ M)
    (c : ι → ℤ) (i : ι) : b.repr (∑ j, c j • b j) i = c i := by
  rw [sum_zsmul_eq_repr_symm, b.repr.apply_symm_apply]; rfl

private lemma polar_degree_sum_left {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] {ι : Type*} [Fintype ι] (c : ι → ℤ)
    (v : ι → Hom W₁.toAffine W₂.toAffine) (y : Hom W₁.toAffine W₂.toAffine) :
    degP (∑ i, c i • v i) y = ∑ i, c i * degP (v i) y := by
  have hpol : ∀ a b, degP a b = (Hom.degreeForm W₁.toAffine W₂.toAffine).polarBilin a b :=
    fun _ _ ↦ by simp [degP, QuadraticMap.polar, Hom.degreeForm_apply]
  simp only [hpol, map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]

private lemma not_prime_dvd_zmod_val {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) :
    ¬ (p : ℤ) ∣ (x.val : ℤ) := fun hd ↦ hx <| by
  have h0 : ((x.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at h0

private lemma coprime_int_two_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    IsCoprime (p : ℤ) 2 :=
  Nat.isCoprime_iff_coprime.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hd ↦
    hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd))

/-! ### Section 1: Supersingular `j`-set and separable-isogeny counting identity -/
/-- The finite set of modular invariants of elliptic curves over `Ω` isogenous to `E₀`. -/
def isogenousSupersingularJSet {Ω : Type u} [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    (E₀ : WeierstrassCurve Ω) (_hE₀ : E₀.IsSupersingular p) : Finset Ω := by
  classical
  exact (finite_supersingularJ p Fact.out).toFinset.filter fun j ↦ ∃ (F : WeierstrassCurve Ω)
    (_ : F.IsElliptic), F.j = j ∧ Nonempty (Isogeny E₀.toAffine F.toAffine)

theorem mem_isogenousSupersingularJSet_iff {Ω : Type u} [Field Ω] {p : ℕ} [Fact p.Prime]
    [CharP Ω p] {E₀ : WeierstrassCurve Ω} (hE₀ : E₀.IsSupersingular p)
    {j : Ω} : j ∈ isogenousSupersingularJSet E₀ hE₀ ↔ ∃ (F : WeierstrassCurve Ω)
      (_ : F.IsElliptic), F.j = j ∧ Nonempty (Isogeny E₀.toAffine F.toAffine) := by classical
  unfold isogenousSupersingularJSet; rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  have _ : ExpChar Ω p := ExpChar.prime Fact.out; exact ⟨fun h ↦ h.2, fun ⟨F, hF, hj, ⟨φ⟩⟩ ↦
    ⟨⟨F, hF, (Isogeny.isSupersingular_iff φ p).mp hE₀, hj⟩, F, hF, hj, ⟨φ⟩⟩⟩

/-- Basepoint self-membership `E₀.j ∈ isogenousSupersingularJSet E₀ hE₀`. -/
@[simp]
theorem self_mem_isogenousSupersingularJSet {Ω : Type u} [Field Ω] {p : ℕ} [Fact p.Prime]
    [CharP Ω p] (E₀ : WeierstrassCurve Ω) [E₀.IsElliptic] (hE₀ : E₀.IsSupersingular p) :
    E₀.j ∈ isogenousSupersingularJSet E₀ hE₀ :=
  (mem_isogenousSupersingularJSet_iff hE₀).mpr ⟨E₀, inferInstance, rfl, ⟨Isogeny.id E₀.toAffine⟩⟩

private lemma isSeparable_of_not_prime_dvd_degree {Ω : Type u} [Field Ω] {p : ℕ} [Fact p.Prime]
    [CharP Ω p] {W₁ W₂ : WeierstrassCurve.Affine Ω} (ψ : Isogeny W₁ W₂) (hndvd : ¬ p ∣ ψ.degree) :
    Algebra.IsSeparable ψ.fieldPullback.fieldRange W₁.FunctionField := by
  have _ : ExpChar Ω p := ExpChar.prime Fact.out
  obtain ⟨r, _, _, hcomp⟩ := Isogeny.exists_isSeparable_comp_iterateRelativeFrobeniusIsogeny_eq p ψ
  have hins := Isogeny.inseparableDegree_eq_pow_of_comp_iterateRelativeFrobeniusIsogeny_eq hcomp
  rw [← Isogeny.inseparableDegree_eq_one_iff_isSeparable, hins, (by_contra fun hr ↦ hndvd <| by
    rw [← ψ.separableDegree_mul_inseparableDegree, hins]
    exact dvd_mul_of_dvd_right (dvd_pow_self p hr) _ : r = 0), pow_zero]

private lemma ker_variableChange_comp {Ω : Type u} [Field Ω] [DecidableEq Ω]
    {W₁ W₂ W₃ : WeierstrassCurve.Affine Ω} [W₁.IsElliptic] (φ : Isogeny W₁ W₂)
    (C : VariableChange Ω) (hC : C • W₂ = W₃) :
    ((Isogeny.variableChangeIsogeny C hC).comp φ).ker = φ.ker := by
  refine le_antisymm ?_ (Isogeny.ker_le_ker_comp _ φ)
  have h := Isogeny.ker_le_ker_comp (Isogeny.variableChangeIsogeny C⁻¹
    (by rw [← hC, inv_smul_smul])) ((Isogeny.variableChangeIsogeny C hC).comp φ)
  rwa [← Isogeny.comp_assoc, Isogeny.variableChangeIsogeny_inv_comp, Isogeny.id_comp] at h

private def veluJ {Ω : Type u} [Field Ω] [DecidableEq Ω] (E₀ : WeierstrassCurve Ω) [E₀.IsElliptic]
    {n : ℕ} (hn0 : n ≠ 0)
    (Φ : { Φ : AddSubgroup (E₀.toAffine⁄Ω).toAffine.Point // Nat.card Φ = n }) : Ω :=
  let _ := Nat.finite_of_card_ne_zero (Φ.2.symm ▸ hn0); (Affine.veluCurve E₀.toAffine Φ.1).j

private lemma natCard_baseChange_subgroup_eq_sigma {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [DecidableEq Ω] (E₀ : WeierstrassCurve Ω) [E₀.IsElliptic] (n : ℕ) (hn : 1 ≤ n)
    (hchar : (n : Ω) ≠ 0) :
    Nat.card { Φ : AddSubgroup (E₀.toAffine⁄Ω).toAffine.Point // Nat.card Φ = n } =
      ∑ d ∈ n.divisors, d := by
  let ePt := Affine.Point.equivBaseChangeSelf E₀.toAffine
  let S₁ := AddSubgroup.torsionBy E₀.toAffine.Point (n : ℤ)
  let ψ0 : S₁ →+ (E₀.toAffine⁄Ω).toAffine.Point := ePt.toAddMonoidHom.comp S₁.subtype
  have hψ0 : Function.Injective ψ0 := ePt.injective.comp S₁.subtype_injective
  have hcm : ∀ K : AddSubgroup S₁, Nat.card (K.map ψ0) = Nat.card K :=
    fun K ↦ (Nat.card_congr (K.equivMapOfInjective ψ0 hψ0).toEquiv).symm
  refine (Nat.card_congr (Equiv.ofBijective (fun ⟨K, hK⟩ ↦ ⟨K.map ψ0, (hcm K).trans hK⟩)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (AddSubgroup.map_injective hψ0 (congrArg Subtype.val h)),
    fun ⟨Φ, hΦ⟩ ↦ ?_⟩)).symm.trans (natCard_addSubgroup_torsionBy_eq_sigma E₀ n hn hchar)
  have _ : Finite Φ := Nat.finite_of_card_ne_zero (hΦ.symm ▸ (by omega : n ≠ 0))
  have hmap : (Φ.comap ψ0).map ψ0 = Φ := AddSubgroup.map_comap_eq_self fun P hP ↦ by
    have htor : n • P = 0 := hΦ ▸ congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨P, hP⟩ : Φ)))
    exact ⟨⟨ePt.symm P, AddSubgroup.torsionBy.nsmul_iff.mpr
      (by simpa [map_nsmul] using congrArg ePt.symm htor)⟩, ePt.apply_symm_apply P⟩
  exact ⟨⟨Φ.comap ψ0, (hcm _).symm.trans (hmap.symm ▸ hΦ)⟩, Subtype.ext hmap⟩

private lemma natCard_hom_degree_fiber {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (E₀ Ej : WeierstrassCurve Ω) [E₀.IsElliptic]
    [Ej.IsElliptic] (j : Ω) (hEj : Ej.j = j) (n : ℕ) (hn0 : n ≠ 0) (hp_ndvd : ¬ p ∣ n) :
    Nat.card { φ : Hom E₀.toAffine Ej.toAffine // φ.degree = n } =
      Nat.card { Φ : { Φ : AddSubgroup (E₀.toAffine⁄Ω).toAffine.Point // Nat.card Φ = n } //
        veluJ E₀ hn0 Φ = j } * Nat.card Ej.autGroup := by classical
  let _ : ExpChar Ω p := ExpChar.prime Fact.out
  let Φset := { Φ : AddSubgroup (E₀.toAffine⁄Ω).toAffine.Point // Nat.card Φ = n }
  let S := { Φ : Φset // veluJ E₀ hn0 Φ = j }
  let pick (Φ : S) : Isogeny E₀.toAffine Ej.toAffine :=
    let _ := Nat.finite_of_card_ne_zero (Φ.1.2.symm ▸ hn0)
    let h := exists_variableChange_of_j_eq _ Ej (Φ.2.trans hEj.symm)
    (Isogeny.variableChangeIsogeny h.choose (congrArg toAffine h.choose_spec)).comp
      (Affine.veluIsogeny E₀.toAffine Φ.1.1)
  have hpick : ∀ Φ, (pick Φ).degree = n ∧ (pick Φ).ker = Φ.1.1 := fun Φ ↦
    let _ := Nat.finite_of_card_ne_zero (Φ.1.2.symm ▸ hn0)
    ⟨by simp [pick, Isogeny.degree_comp, Isogeny.degree_variableChangeIsogeny,
      Affine.degree_veluIsogeny, Φ.1.2],
      (ker_variableChange_comp _ _ _).trans (Affine.ker_veluIsogeny E₀.toAffine Φ.1.1)⟩
  let ψOf (Φ : S) (A : Ej.autGroup) := (Isogeny.variableChangeIsogeny A.1
    (congrArg toAffine (MulAction.mem_stabilizer_iff.mp A.2))).comp (pick Φ)
  have hψ : ∀ Φ A, (ψOf Φ A).degree = n ∧ (ψOf Φ A).ker = Φ.1.1 := fun Φ A ↦
    ⟨by rw [Isogeny.degree_comp, Isogeny.degree_variableChangeIsogeny, one_mul, (hpick Φ).1],
      (ker_variableChange_comp _ _ _).trans (hpick Φ).2⟩
  let F : S × Ej.autGroup → { φ : Hom E₀.toAffine Ej.toAffine // φ.degree = n } :=
    fun ⟨Φ, A⟩ ↦ ⟨Hom.ofIsogeny (ψOf Φ A), (Hom.degree_ofIsogeny _).trans (hψ Φ A).1⟩
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨fun ⟨Φ₁, A₁⟩ ⟨Φ₂, A₂⟩ hEq ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩),
    Nat.card_prod]
  · have hIs := Hom.ofIsogeny_injective (congrArg Subtype.val hEq)
    have hΦ : Φ₁ = Φ₂ := Subtype.ext (Subtype.ext
      ((hψ Φ₁ A₁).2.symm.trans ((congrArg Isogeny.ker hIs).trans (hψ Φ₂ A₂).2)))
    subst hΦ; let _ := isSeparable_of_not_prime_dvd_degree (pick Φ₁) ((hpick Φ₁).1 ▸ hp_ndvd)
    let _ := isSeparable_of_not_prime_dvd_degree (ψOf Φ₁ A₁) ((hψ Φ₁ A₁).1 ▸ hp_ndvd)
    obtain ⟨_, _, hu⟩ := Isogeny.existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
      (φ := pick Φ₁) (ψ := ψOf Φ₁ A₁) (Isogeny.card_ker_eq_degree _)
      (Isogeny.card_ker_eq_degree _) ((hpick Φ₁).2.trans (hψ Φ₁ A₁).2.symm)
    exact Prod.ext rfl (Subtype.ext ((hu A₁.1 ⟨congrArg toAffine
      (MulAction.mem_stabilizer_iff.mp A₁.2), rfl⟩).trans (hu A₂.1 ⟨congrArg toAffine
      (MulAction.mem_stabilizer_iff.mp A₂.2), hIs.symm⟩).symm))
  · have hne : φ ≠ 0 := fun h0 ↦ by rw [h0, Hom.degree_zero] at hφ; omega
    let ψ := Hom.toIsogeny hne; have hdeg : ψ.degree = n := by
      simpa [ψ, ← Hom.degree_ofIsogeny] using hφ
    let _ := isSeparable_of_not_prime_dvd_degree ψ (hdeg ▸ hp_ndvd)
    have hcard : Nat.card ψ.ker = n := (Isogeny.card_ker_eq_degree ψ).trans hdeg
    let Φ' : S := ⟨⟨ψ.ker, hcard⟩, by
      let _ := Nat.finite_of_card_ne_zero (hcard.symm ▸ hn0)
      obtain ⟨C, ⟨hC, -⟩, -⟩ := Isogeny.existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
        (φ := Affine.veluIsogeny E₀.toAffine ψ.ker) (ψ := ψ) (by simp [Affine.degree_veluIsogeny])
        (Isogeny.card_ker_eq_degree ψ) (Affine.ker_veluIsogeny E₀.toAffine ψ.ker)
      exact (variableChange_j _ C).symm.trans ((show ∀ {W₁ W₂ : WeierstrassCurve Ω}
        [W₁.IsElliptic] [W₂.IsElliptic], W₁ = W₂ → W₁.j = W₂.j from fun h ↦ by subst h; rfl)
          hC |>.trans hEj)⟩
    let _ := isSeparable_of_not_prime_dvd_degree (pick Φ') ((hpick Φ').1 ▸ hp_ndvd)
    obtain ⟨C, ⟨hC, hcomp⟩, -⟩ := Isogeny.existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
      (φ := pick Φ') (ψ := ψ) (Isogeny.card_ker_eq_degree _) (Isogeny.card_ker_eq_degree _)
      (hpick Φ').2; exact ⟨⟨Φ', ⟨C, MulAction.mem_stabilizer_iff.mpr hC⟩⟩, Subtype.ext <| by
      change Hom.ofIsogeny (ψOf Φ' ⟨C, _⟩) = φ
      rw [show ψOf Φ' ⟨C, _⟩ = ψ from hcomp, Hom.ofIsogeny_toIsogeny]⟩

/-- Counting identity `∑ j ∈ S, |{φ : Hom(E₀, E_j) // φ.degree = n}| / |Aut(E_j)| = σ(n)`. -/
theorem sum_inv_natCard_hom_degree_eq_sigma {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (E₀ : WeierstrassCurve Ω) [E₀.IsElliptic]
    (hE₀ : E₀.IsSupersingular p) (S : Finset Ω) (hS : isogenousSupersingularJSet E₀ hE₀ ⊆ S)
    (E : Ω → WeierstrassCurve Ω) (hEll : ∀ j ∈ S, (E j).IsElliptic)
    (hj : ∀ (j : Ω) (hjS : j ∈ S), let _ := hEll j hjS; (E j).j = j)
    (n : ℕ) (hn : 1 ≤ n) (hchar : (n : Ω) ≠ 0) :
    ∑ j ∈ S, (Nat.card { φ : Hom E₀.toAffine (E j).toAffine // φ.degree = n } : ℚ) /
        (Nat.card (E j).autGroup : ℚ) = ∑ d ∈ n.divisors, (d : ℚ) := by classical
  have hn0 : n ≠ 0 := by omega
  let _ : ExpChar Ω p := ExpChar.prime Fact.out
  have hp_ndvd : ¬ p ∣ n := fun hd ↦ hchar ((CharP.cast_eq_zero_iff Ω p n).mpr hd)
  let Φset := { Φ : AddSubgroup (E₀.toAffine⁄Ω).toAffine.Point // Nat.card Φ = n }
  have hΦ_card := natCard_baseChange_subgroup_eq_sigma E₀ n hn hchar
  have _ : Finite Φset := Nat.finite_of_card_ne_zero (hΦ_card ▸ (Finset.sum_pos
    (fun _ hd ↦ Nat.pos_of_mem_divisors hd) ⟨1, Nat.one_mem_divisors.mpr hn0⟩).ne')
  calc ∑ j ∈ S, (Nat.card { φ : Hom E₀.toAffine (E j).toAffine // φ.degree = n } : ℚ) /
          (Nat.card (E j).autGroup : ℚ)
      = ((∑ j ∈ S, Nat.card { Φ : Φset // veluJ E₀ hn0 Φ = j } : ℕ) : ℚ) := by
          rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun j hjS ↦ ?_; let _ := hEll j hjS
          rw [natCard_hom_degree_fiber E₀ (E j) j (hj j hjS) n hn0 hp_ndvd,
            Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    _ = (Nat.card Φset : ℚ) := by
          congr 1; let _ := Fintype.ofFinite Φset
          rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
            (f := veluJ E₀ hn0) (s := Finset.univ) (t := S) fun Φ _ ↦ by
              let _ := Nat.finite_of_card_ne_zero (Φ.2.symm ▸ hn0)
              exact hS ((mem_isogenousSupersingularJSet_iff hE₀).mpr ⟨Affine.veluCurve E₀.toAffine
                Φ.1, inferInstance, rfl, ⟨Affine.veluIsogeny E₀.toAffine Φ.1⟩⟩)]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = ∑ d ∈ n.divisors, (d : ℚ) := by rw [hΦ_card]; push_cast; rfl

/-! ### Section 2: Rank-4 degree Gram matrix and positive definiteness -/
/-- The `4 × 4` degree Gram matrix of a `ℤ`-basis `b` of `Hom(W₁, W₂)`. -/
def homGramMatrix {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₂.IsElliptic] (b : Module.Basis (Fin 4) ℤ (Hom W₁.toAffine W₂.toAffine)) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j ↦ QuadraticMap.polar (fun h ↦ (h.degree : ℤ)) (b i) (b j)

theorem homGramMatrix_apply {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₂.IsElliptic] (b : Module.Basis (Fin 4) ℤ (Hom W₁.toAffine W₂.toAffine))
    (i j : Fin 4) : homGramMatrix b i j =
      QuadraticMap.polar (fun h : Hom W₁.toAffine W₂.toAffine ↦ (h.degree : ℤ)) (b i) (b j) := by
  unfold homGramMatrix; rfl

/-- Diagonal entries of the degree Gram matrix equal `2 * (b i).degree`. -/
@[simp]
theorem homGramMatrix_diag {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₂.IsElliptic] (b : Module.Basis (Fin 4) ℤ (Hom W₁.toAffine W₂.toAffine)) (i : Fin 4) :
    homGramMatrix b i i = 2 * ((b i).degree : ℤ) := by
  rw [homGramMatrix_apply]
  exact Hom.polar_degree_self (b i)

/-- The degree Gram matrix `homGramMatrix b` is symmetric. -/
theorem homGramMatrix_symm {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₂.IsElliptic] (b : Module.Basis (Fin 4) ℤ (Hom W₁.toAffine W₂.toAffine)) :
    (homGramMatrix b).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, homGramMatrix_apply, QuadraticMap.polar_comm]

private lemma polar_degree_basis {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K}
    [W₁.IsElliptic] [W₂.IsElliptic] (b : Module.Basis (Fin 4) ℤ (Hom W₁.toAffine W₂.toAffine))
    (x y : Hom W₁.toAffine W₂.toAffine) :
    degP x y = ∑ i : Fin 4, ∑ j : Fin 4, b.repr x i * b.repr y j * homGramMatrix b i j := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  rw [polar_degree_sum_left]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [degP_comm, polar_degree_sum_left, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [degP_comm]; simp only [degP, ← homGramMatrix_apply]; ring

/-- Evaluating `homGramMatrix b` at `x : Fin 4 → ℤ` gives `2 * (∑ i, x i • b i).degree`. -/
theorem homGramMatrix_quadraticForm_eq_two_mul_degree {K : Type u} [Field K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (b : Module.Basis (Fin 4) ℤ (Hom W₁.toAffine W₂.toAffine)) (x : Fin 4 → ℤ) :
    ∑ i : Fin 4, ∑ j : Fin 4, x i * x j * homGramMatrix b i j =
      2 * ((b.repr.symm (Finsupp.equivFunOnFinite.symm x)).degree : ℤ) := by
  let v := b.repr.symm (Finsupp.equivFunOnFinite.symm x)
  rw [show 2 * (v.degree : ℤ) = degP v v from (degP_self v).symm, polar_degree_basis b v v]
  simp only [v, b.repr.apply_symm_apply, Finsupp.coe_equivFunOnFinite_symm]

/-- The real scalar extension `(homGramMatrix b).map (Int.castRingHom ℝ)` is positive definite. -/
theorem homGramMatrix_posDef {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic]
    [W₂.IsElliptic] (b : Module.Basis (Fin 4) ℤ (Hom W₁.toAffine W₂.toAffine)) :
    ((homGramMatrix b).map (Int.castRingHom ℝ)).PosDef := by
  let GQ := (homGramMatrix b).map (Int.castRingHom ℚ)
  let B : LinearMap.BilinForm ℚ (Fin 4 → ℚ) := Matrix.toLinearMap₂' ℚ GQ
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨v, hv⟩ := orthogonal_basis_of_symm ((homGramMatrix_symm b).map (Int.castRingHom ℚ))
  let U := (Pi.basisFun ℚ (Fin 4)).toMatrix v; let d := fun i ↦ B (v i) (v i)
  let _ := (Pi.basisFun ℚ (Fin 4)).invertibleToMatrix v; let f := Rat.castHom ℝ
  have hd_pos : ∀ i : Fin 4, 0 < d i := fun i ↦ by
    let N : ℕ := ∏ k : Fin 4, (v i k).den
    have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun k _ ↦ (v i k).pos).ne'
    let y : Fin 4 → ℤ := fun k ↦ ((N / (v i k).den : ℕ) : ℤ) * (v i k).num
    have hy : ∀ k, (y k : ℚ) = (N : ℚ) * v i k := fun k ↦ by
      dsimp only [y]; rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (Finset.dvd_prod_of_mem _
        (Finset.mem_univ k)) (Nat.cast_ne_zero.mpr (v i k).pos.ne'), div_mul_eq_mul_div,
        mul_div_assoc, Rat.num_div_den]
    let φ := b.repr.symm (Finsupp.equivFunOnFinite.symm y)
    have hφ_deg : 0 < (φ.degree : ℤ) := Int.natCast_pos.mpr <| Nat.pos_of_ne_zero <|
      (Hom.degree_eq_zero_iff φ).not.mpr fun h0 ↦ v.ne_zero i <| funext fun k ↦ (mul_eq_zero.mp
        (by rw [← hy k]; have := congrArg (fun g ↦ b.repr g k) h0; simp [φ] at this
            simp [this])).resolve_left hN
    have hsum : (N : ℚ) ^ 2 * d i = 2 * ((φ.degree : ℤ) : ℚ) := by
      have hq := congrArg (Int.cast (R := ℚ)) (homGramMatrix_quadraticForm_eq_two_mul_degree b y)
      dsimp only [φ]; push_cast at hq ⊢; rw [← hq]
      simp only [d, B, Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
        rw [hy r, hy s]; simp only [GQ, Matrix.map_apply, Int.coe_castRingHom]; ring
    exact pos_of_mul_pos_right (by rw [hsum]; positivity) (by positivity)
  have hUR : star (U.map f) * (homGramMatrix b).map (Int.castRingHom ℝ) * (U.map f) =
      Matrix.diagonal (f ∘ d) := by
    have hdiag : Uᵀ * GQ * U = Matrix.diagonal d := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Module.Basis.toMatrix_apply,
        Pi.basisFun_repr]
      rw [show ∑ x : Fin 4, (∑ k : Fin 4, v i k * GQ k x) * v j x = B (v i) (v j) from by
        simp only [B, Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Finset.sum_mul,
          mul_assoc]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [← Finset.mul_sum]]
      by_cases hij : i = j <;>
        [(subst hij; simp [d]); (simp only [hij, ↓reduceIte, Matrix.diagonal_apply]; exact hv hij)]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      show (homGramMatrix b).map (Int.castRingHom ℝ) = GQ.map f from by ext i j; simp [GQ, f],
      ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hdiag,
      Matrix.diagonal_map f.map_zero]; rfl
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff ((RingHom.mapMatrix f).isUnit_map
    (isUnit_of_invertible U))).mp (hUR ▸ Matrix.PosDef.of_dotProduct_mulVec_pos
      (by ext i j; by_cases h : i = j <;> simp [h, Matrix.conjTranspose_apply, eq_comm])
      fun x hx ↦ let ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx; by
        simpa [dotProduct, Matrix.mulVec_diagonal, star_trivial, mul_left_comm] using
          Finset.sum_pos'
            (fun i _ ↦ mul_nonneg (Rat.cast_nonneg.mpr (hd_pos i).le) (mul_self_nonneg _))
            ⟨i₀, Finset.mem_univ i₀,
              mul_pos (Rat.cast_pos.mpr (hd_pos i₀)) (mul_self_pos.mpr hi₀)⟩)

/-! ### Section 3: Relative Frobenius index `p²` and exact Gram determinant `p²` -/
/-- If `W₁` is supersingular and `φ ≠ 0` has `p ^ 2 ∣ φ.degree`, then `φ = (p : ℤ) • φ₀`. -/
theorem exists_hom_p_zsmul_eq_of_isSupersingular_dvd_sq' {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] {W₁ W₂ : WeierstrassCurve Ω}
    [W₁.IsElliptic] [W₂.IsElliptic] (hW₁ : W₁.IsSupersingular p)
    {φ : Hom W₁.toAffine W₂.toAffine} (hne : φ ≠ 0) (hdvd : p ^ 2 ∣ φ.degree) :
    ∃ φ₀ : Hom W₁.toAffine W₂.toAffine, φ = (p : ℤ) • φ₀ := by
  have _ : ExpChar Ω p := ExpChar.prime Fact.out
  obtain ⟨φi, rfl⟩ := (Hom.eq_zero_or_exists_ofIsogeny φ).resolve_left hne
  rw [Hom.degree_ofIsogeny] at hdvd; obtain ⟨φ₁, hφ₁⟩ :=
    exists_factor_relativeFrobenius_of_isSupersingular hW₁ φi (dvd_trans ⟨p, sq p⟩ hdvd)
  let E₁ := W₁.map (frobenius Ω p); have _ : E₁.IsElliptic := inferInstance
  have hE₁ : E₁.IsSupersingular p :=
    (Isogeny.isSupersingular_iff (Isogeny.relativeFrobeniusIsogeny p W₁.toAffine) p).mp hW₁
  obtain ⟨φ₂, hφ₂⟩ := exists_factor_relativeFrobenius_of_isSupersingular hE₁ φ₁
    (Nat.dvd_of_mul_dvd_mul_right (Fact.out : p.Prime).pos <| by
      rw [← hφ₁, Isogeny.degree_comp, Isogeny.degree_relativeFrobeniusIsogeny] at hdvd; rwa [← sq])
  let V := Isogeny.verschiebungIsogeny p W₁.toAffine
  obtain ⟨u, hu⟩ := exists_factor_relativeFrobenius_of_isSupersingular hE₁ V (by simp [V])
  obtain ⟨ui, hui, -⟩ := Isogeny.exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one u
    (Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos <| by
      simpa [Isogeny.degree_comp, V] using congrArg Isogeny.degree hu)
  exact ⟨Hom.ofIsogeny (φ₂.comp ui), by rw [show φi = (φ₂.comp ui).comp (V.comp
    (Isogeny.relativeFrobeniusIsogeny p W₁.toAffine)) from by rw [← hφ₁, ← hφ₂, show
      Isogeny.relativeFrobeniusIsogeny p E₁.toAffine = ui.comp V from by
        rw [← hu, ← Isogeny.comp_assoc, hui, Isogeny.id_comp], ← Isogeny.comp_assoc φ₂ ui V,
      Isogeny.comp_assoc], ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny V _,
    Isogeny.ofIsogeny_verschiebungIsogeny_comp_ofIsogeny_relativeFrobeniusIsogeny,
    ← natCast_zsmul, Hom.comp_zsmul, Hom.comp_id]⟩

/-- The additive subgroup of `Hom(E₀, E₁)` factoring through `F_p : E₀ → E₀^{(p)}`. -/
def relFrobPrecompRange {Ω : Type u} [Field Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
    (E₀ E₁ : WeierstrassCurve Ω) [E₁.IsElliptic] :
    AddSubgroup (Hom E₀.toAffine E₁.toAffine) :=
  let _ : ExpChar Ω p := ExpChar.prime Fact.out
  let Fp := Hom.ofIsogeny (Isogeny.relativeFrobeniusIsogeny p E₀.toAffine)
  AddMonoidHom.range ⟨⟨fun ψ ↦ ψ.comp Fp, Hom.zero_comp Fp⟩, fun ψ₁ ψ₂ ↦ Hom.add_comp ψ₁ ψ₂ Fp⟩

theorem mem_relFrobPrecompRange_iff {Ω : Type u} [Field Ω] {p : ℕ} [Fact p.Prime]
    [CharP Ω p] (E₀ E₁ : WeierstrassCurve Ω) [E₁.IsElliptic]
    (φ : Hom E₀.toAffine E₁.toAffine) : φ ∈ relFrobPrecompRange E₀ E₁ ↔
      ∃ ψ : Hom (E₀.map (frobenius Ω p)).toAffine E₁.toAffine,
        φ = ψ.comp (Hom.ofIsogeny (Isogeny.relativeFrobeniusIsogeny p E₀.toAffine)) := by
  unfold relFrobPrecompRange; simp [AddMonoidHom.mem_range, eq_comm]

/-- Precomposing any `ψ : Hom E₀^{(p)} E₁` with relative Frobenius lies in `relFrobPrecompRange`. -/
@[simp]
theorem comp_relativeFrobenius_mem_relFrobPrecompRange {Ω : Type u} [Field Ω] {p : ℕ}
    [Fact p.Prime] [CharP Ω p] (E₀ E₁ : WeierstrassCurve Ω) [E₁.IsElliptic]
    (ψ : Hom (E₀.map (frobenius Ω p)).toAffine E₁.toAffine) :
    ψ.comp (Hom.ofIsogeny (Isogeny.relativeFrobeniusIsogeny p E₀.toAffine)) ∈
      relFrobPrecompRange E₀ E₁ :=
  (mem_relFrobPrecompRange_iff E₀ E₁ _).mpr ⟨ψ, rfl⟩

/-- For supersingular `E₀ / Ω`, `φ : Hom(E₀, E₁)` factors through `F_p` iff `p ∣ φ.degree`. -/
theorem mem_relFrobPrecompRange_iff_prime_dvd_degree {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] {E₀ E₁ : WeierstrassCurve Ω}
    [E₀.IsElliptic] [E₁.IsElliptic] (hE₀ : E₀.IsSupersingular p)
    (φ : Hom E₀.toAffine E₁.toAffine) : φ ∈ relFrobPrecompRange E₀ E₁ ↔ p ∣ φ.degree := by
  have _ : ExpChar Ω p := ExpChar.prime Fact.out; rw [mem_relFrobPrecompRange_iff]
  refine ⟨fun ⟨ψ, hψ⟩ ↦ by subst hψ; simp [Hom.degree_comp, Hom.degree_ofIsogeny], fun hd ↦ ?_⟩
  rcases eq_or_ne φ 0 with rfl | hne
  · exact ⟨0, (Hom.zero_comp _).symm⟩
  · obtain ⟨φi, rfl⟩ := (Hom.eq_zero_or_exists_ofIsogeny φ).resolve_left hne
    obtain ⟨ψ, hψ⟩ := exists_factor_relativeFrobenius_of_isSupersingular hE₀ φi
      (by rwa [Hom.degree_ofIsogeny] at hd)
    exact ⟨Hom.ofIsogeny ψ, by rw [Hom.ofIsogeny_comp_ofIsogeny, hψ]⟩

private lemma p_zsmul_mem_relFrobPrecompRange {Ω : Type u} [Field Ω] {p : ℕ} [Fact p.Prime]
    [CharP Ω p] {E₀ E₁ : WeierstrassCurve Ω} [E₀.IsElliptic] [E₁.IsElliptic]
    (φ : Hom E₀.toAffine E₁.toAffine) : (p : ℤ) • φ ∈ relFrobPrecompRange E₀ E₁ := by
  have _ : ExpChar Ω p := ExpChar.prime Fact.out; exact (mem_relFrobPrecompRange_iff _ _ _).mpr
    ⟨φ.comp (Hom.ofIsogeny (Isogeny.verschiebungIsogeny p E₀.toAffine)), by rw [Hom.comp_assoc,
      Isogeny.ofIsogeny_verschiebungIsogeny_comp_ofIsogeny_relativeFrobeniusIsogeny,
      ← natCast_zsmul, Hom.comp_zsmul, Hom.comp_id]⟩

private lemma card_image_quad_zmod_gt {p : ℕ} [Fact p.Prime] (d c : ZMod p) (hc : c ≠ 0) :
    p < 2 * (Finset.univ.image (fun t : ZMod p ↦ d + c * t ^ 2)).card := by
  let f : ZMod p → ZMod p := fun t ↦ d + c * t ^ 2; let S := Finset.univ.image f
  have hd : d ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp [f]⟩
  have hfib_d : (Finset.univ.filter (fun t ↦ f t = d)).card = 1 := by
    rw [show Finset.univ.filter (fun t ↦ f t = d) = {0} from by ext; simp [f, hc],
      Finset.card_singleton]
  have hfib_le : ∀ y ∈ S.erase d, (Finset.univ.filter (fun t ↦ f t = y)).card ≤ 2 := fun y hy ↦ by
    obtain ⟨t₀, _, ht₀⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
    exact (Finset.card_le_card (s := Finset.univ.filter (fun t ↦ f t = y)) (t := {t₀, -t₀})
      fun t ht ↦ by rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hc (add_left_cancel
        ((Finset.mem_filter.mp ht).2.trans ht₀.symm))) with rfl | rfl <;> simp).trans
      Finset.card_le_two
  have htot := Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset (ZMod p)))
    (t := S) fun t _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ t)
  rw [Finset.card_univ, ZMod.card, ← Finset.add_sum_erase S _ hd, hfib_d] at htot
  have hsum_le : ∑ y ∈ S.erase d, (Finset.univ.filter (fun t ↦ f t = y)).card ≤
      (S.card - 1) * 2 := by simpa [Finset.card_erase_of_mem hd] using Finset.sum_le_sum hfib_le
  have hS : 1 ≤ S.card := Finset.card_pos.mpr ⟨d, hd⟩; change p < 2 * S.card; omega

private lemma exists_relFrobPrecompRange_not_mem_p_zsmul {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] (E₀ : WeierstrassCurve Ω) [E₀.IsElliptic]
    (hE₀ : E₀.IsSupersingular p) : ∃ π ∈ relFrobPrecompRange E₀ E₀,
      ¬ ∃ g : Hom E₀.toAffine E₀.toAffine, π = (p : ℤ) • g := by
  let R₀ := Hom E₀.toAffine E₀.toAffine
  obtain ⟨_, _, _, hrank⟩ := hom_free_finrank_eq_four_of_isSupersingular E₀ hE₀
  let b : Module.Basis (Fin 4) ℤ R₀ := (Module.finBasis ℤ R₀).reindex (finCongr hrank)
  by_contra hnone; push Not at hnone
  have hndvd : ∀ x : R₀, (∃ i : Fin 4, ¬ (p : ℤ) ∣ b.repr x i) → ¬ p ∣ x.degree :=
    fun x ⟨i, hi⟩ hd ↦ by
      obtain ⟨g, rfl⟩ := hnone x ((mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀ x).mpr hd)
      exact hi (by rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
                   exact dvd_mul_right _ _)
  rcases (Fact.out : p.Prime).eq_two_or_odd with hp2 | _
  · subst hp2
    have hodd : ∀ w i, ¬ (2 : ℤ) ∣ b.repr w i → (w.degree : ZMod 2) = 1 := fun w i hi ↦ by
      have : w.degree % 2 = 1 := by have := hndvd w ⟨i, hi⟩; omega
      rw [← ZMod.natCast_mod _ 2, this]; norm_num
    let Q := Hom.degreeForm E₀.toAffine E₀.toAffine
    have hadd : ∀ u v : R₀, ((u + v).degree : ℤ) = u.degree + v.degree + Q.polarBilin u v :=
      fun u v ↦ by simpa [Q, Hom.degreeForm_apply] using QuadraticMap.map_add Q u v
    have hm := congrArg (Int.cast (R := ZMod 2)) (show ((b 0 + b 1 + b 2).degree : ℤ) +
        (b 0).degree + (b 1).degree + (b 2).degree =
        (b 0 + b 1).degree + (b 0 + b 2).degree + (b 1 + b 2).degree by
      rw [hadd (b 0 + b 1) (b 2), hadd (b 0) (b 1), hadd (b 0) (b 2), hadd (b 1) (b 2),
        map_add, LinearMap.add_apply]; ring)
    simp only [Int.cast_add, Int.cast_natCast, hodd (b 0 + b 1 + b 2) 0 (by simp),
      hodd (b 0) 0 (by simp), hodd (b 1) 1 (by simp), hodd (b 2) 2 (by simp), hodd (b 0 + b 1) 0
      (by simp), hodd (b 0 + b 2) 0 (by simp), hodd (b 1 + b 2) 1 (by simp)] at hm
    exact one_ne_zero (by linear_combination hm)
  · have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
      have := (Fact.out : p.Prime).two_le; have := Nat.le_of_dvd (by decide)
        ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp h0); omega
    let _ := invertibleOfNonzero h2; let Gp := (homGramMatrix b).map (Int.castRingHom (ZMod p))
    let Bp : LinearMap.BilinForm (ZMod p) (Fin 4 → ZMod p) := Matrix.toLinearMap₂' (ZMod p) Gp
    obtain ⟨u, hu⟩ :=
      orthogonal_basis_of_symm ((homGramMatrix_symm b).map (Int.castRingHom (ZMod p)))
    have hBp : ∀ w : Fin 4 → ZMod p, w ≠ 0 → Bp w w ≠ 0 := fun w hw hB0 ↦ by
      let x : R₀ := ∑ i : Fin 4, ((w i).val : ℤ) • b i
      have hx_ne : ∃ i, ¬ (p : ℤ) ∣ b.repr x i := let ⟨i, hi⟩ := Function.ne_iff.mp hw
        ⟨i, by rw [repr_sum_zsmul]; exact not_prime_dvd_zmod_val hi⟩
      have hdeg_mod : (2 : ZMod p) * (x.degree : ZMod p) = Bp w w := by
        have hq := congrArg (Int.cast (R := ZMod p))
          (homGramMatrix_quadraticForm_eq_two_mul_degree b (fun i ↦ ((w i).val : ℤ)))
        rw [← sum_zsmul_eq_repr_symm] at hq; push_cast at hq
        simp only [ZMod.natCast_zmod_val] at hq; rw [← hq]; simp only [Bp,
          Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Gp, Matrix.map_apply,
          Int.coe_castRingHom, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hB0, mul_eq_zero] at hdeg_mod
      exact hndvd x hx_ne ((ZMod.natCast_eq_zero_iff x.degree p).mp (hdeg_mod.resolve_left h2))
    let a : Fin 4 → ZMod p := fun i ↦ Bp (u i) (u i)
    let S₁ := Finset.univ.image (fun t : ZMod p ↦ 0 + a 0 * t ^ 2)
    let S₂ := Finset.univ.image (fun s : ZMod p ↦ (-a 2) + (-a 1) * s ^ 2)
    have hndisj : ¬ Disjoint S₁ S₂ := fun hdisj ↦ by
      have := card_image_quad_zmod_gt 0 (a 0) (hBp (u 0) (u.ne_zero 0))
      have := card_image_quad_zmod_gt (-a 2) (-a 1) (neg_ne_zero.mpr (hBp (u 1) (u.ne_zero 1)))
      have hle : (S₁ ∪ S₂).card ≤ p := (Finset.card_le_univ _).trans_eq (ZMod.card p)
      rw [Finset.card_union_of_disjoint hdisj] at hle; dsimp only [S₁, S₂] at hle; omega
    obtain ⟨_, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hndisj
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz1; obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hz2
    let w : Fin 4 → ZMod p := t • u 0 + s • u 1 + (1 : ZMod p) • u 2
    refine hBp w (fun h0 ↦ by have := congrArg (fun x ↦ u.repr x 2) h0; simp [w] at this) ?_
    have hortho : ∀ i j : Fin 4, i ≠ j → Bp (u i) (u j) = 0 := fun _ _ h ↦ hu h
    dsimp only [w]; simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hortho 0 1 (by decide), hortho 0 2 (by decide), hortho 1 0 (by decide),
      hortho 1 2 (by decide), hortho 2 0 (by decide), hortho 2 1 (by decide)]
    dsimp only [a] at hs; linear_combination -hs

/-- Index `[Hom(E₀, E₁) : relFrobPrecompRange E₀ E₁] = p ^ 2` for supersingular `E₀ ∼ E₁`. -/
theorem natCard_hom_quotient_relFrobPrecompRange {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] {E₀ E₁ : WeierstrassCurve Ω}
    [E₀.IsElliptic] [E₁.IsElliptic] (hE₀ : E₀.IsSupersingular p)
    (ψ₀ : Isogeny E₀.toAffine E₁.toAffine) :
    Nat.card (Hom E₀.toAffine E₁.toAffine ⧸ relFrobPrecompRange E₀ E₁) = p ^ 2 := by
  let M := Hom E₀.toAffine E₁.toAffine; let ΦM := relFrobPrecompRange E₀ E₁
  let pM := (LinearMap.range ((p : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))).toAddSubgroup
  have hpM_le : pM ≤ ΦM := by rintro _ ⟨y, rfl⟩; exact p_zsmul_mem_relFrobPrecompRange y
  obtain ⟨_, _, _, hrank⟩ := hom_free_finrank_eq_four_of_isogenous_of_isSupersingular hE₀ ψ₀
  have hpM_idx := index_range_zsmul ((Module.finBasis ℤ M).reindex (finCongr hrank)) p
  obtain ⟨π, hπ_mem, hπ_not⟩ := exists_relFrobPrecompRange_not_mem_p_zsmul E₀ hE₀
  obtain ⟨m, hm⟩ := (mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀ π).mp hπ_mem
  have hm_ndvd : ¬ p ∣ m := fun ⟨k, hk⟩ ↦ hπ_not (exists_hom_p_zsmul_eq_of_isSupersingular_dvd_sq'
    hE₀ (fun h0 ↦ hπ_not ⟨0, by simp [h0]⟩) ⟨k, by rw [hm, hk]; ring⟩)
  obtain ⟨a, b_int, hab⟩ := Nat.isCoprime_iff_coprime.mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm_ndvd).symm
  let _ := isTorsionFree_hom_of_isElliptic E₀.toAffine E₁.toAffine
  let f : M →+ ΦM ⧸ pM.addSubgroupOf ΦM := (QuotientAddGroup.mk' (pM.addSubgroupOf ΦM)).comp
    ⟨⟨fun y ↦ ⟨y.comp π, (mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀ _).mpr (by
      rw [Hom.degree_comp, hm]; exact dvd_mul_of_dvd_right (dvd_mul_right p m) _)⟩,
      Subtype.ext (Hom.zero_comp π)⟩, fun y₁ y₂ ↦ Subtype.ext (Hom.add_comp y₁ y₂ π)⟩
  have hp_inj := smul_right_injective M (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hdiv2 : ∀ g : M, p ^ 2 ∣ g.degree → ∃ y : M, g = (p : ℤ) • y := fun g hg ↦
    (eq_or_ne g 0).elim (fun h0 ↦ ⟨0, by simp [h0]⟩)
      (fun hne ↦ exists_hom_p_zsmul_eq_of_isSupersingular_dvd_sq' hE₀ hne hg)
  have hcancel : ∀ (u v : M) (g k : Hom E₀.toAffine E₀.toAffine), u.comp k = (p : ℤ) • v →
      k.comp g = π.degree • Hom.id E₀.toAffine → (m : ℤ) • u = v.comp g := fun u v g k h1 h2 ↦
    hp_inj (by dsimp only; rw [← mul_smul, ← Int.natCast_mul, natCast_zsmul, ← hm,
      ← natCast_zsmul, ← Hom.comp_id u, ← Hom.comp_zsmul, natCast_zsmul, ← h2, ← Hom.comp_assoc,
      h1, Hom.zsmul_comp])
  have hf_ker : f.ker = ΦM := by
    ext y; simp only [f, AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    change (∃ z : M, (p : ℤ) • z = y.comp π) ↔ y ∈ ΦM; constructor
    · rintro ⟨z, hz⟩; have hmem1 : (m : ℤ) • y ∈ ΦM := by
        rw [hcancel y z π.dual π hz.symm (Hom.comp_dual_self π),
          mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀, Hom.degree_comp, Hom.degree_dual,
          hm]; exact dvd_mul_of_dvd_right (dvd_mul_right p m) _
      rw [show y = a • ((m : ℤ) • y) + b_int • ((p : ℤ) • y) by rw [← mul_smul, ← mul_smul,
        ← add_smul, show a * (m : ℤ) + b_int * (p : ℤ) = 1 from by linear_combination hab,
        one_zsmul]]
      exact ΦM.add_mem (ΦM.zsmul_mem hmem1 a) (ΦM.zsmul_mem (hpM_le ⟨y, rfl⟩) b_int)
    · intro hy; obtain ⟨k, hk⟩ := (mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀ y).mp hy
      exact (hdiv2 (y.comp π) ⟨k * m, by rw [Hom.degree_comp, hm, hk]; ring⟩).imp fun _ h ↦ h.symm
  have hf_surj : Function.Surjective f := fun q ↦ by
    obtain ⟨⟨ψ, hψ⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    obtain ⟨k, hk⟩ := (mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀ ψ).mp hψ
    obtain ⟨y, hy⟩ := hdiv2 (ψ.comp π.dual)
      ⟨k * m, by rw [Hom.degree_comp, Hom.degree_dual, hm, hk]; ring⟩
    refine ⟨a • y, ?_⟩; simp only [f, AddMonoidHom.coe_comp, Function.comp_apply,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub]
    change ∃ g : M, (p : ℤ) • g = (a • y).comp π - ψ; refine ⟨(-b_int) • ψ, ?_⟩
    rw [Hom.zsmul_comp, ← hcancel ψ y π π.dual hy (Hom.dual_comp_self π), ← mul_smul, ← mul_smul,
      show (p : ℤ) * (-b_int) = a * (m : ℤ) - 1 by linear_combination -hab, sub_smul, one_zsmul]
  have hmul := AddSubgroup.relIndex_mul_index hpM_le; rw [show pM.relIndex ΦM = ΦM.index from by
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card, AddSubgroup.index_eq_card,
      ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
      Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hf_ker).toEquiv],
    hpM_idx, ← sq, show p ^ 4 = (p ^ 2) ^ 2 by ring] at hmul
  rw [← AddSubgroup.index_eq_card]; exact Nat.pow_left_injective (by decide) hmul

private lemma polar_dvd_prime_of_mem_relFrobPrecompRange {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] {E₀ E₁ : WeierstrassCurve Ω}
    [E₀.IsElliptic] [E₁.IsElliptic] (hE₀ : E₀.IsSupersingular p)
    (x y : Hom E₀.toAffine E₁.toAffine) (hy : y ∈ relFrobPrecompRange E₀ E₁) :
    (p : ℤ) ∣ degP x y := by
  have hy_deg := (mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀ y).mp hy
  have hd := (mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀
    (degP x y • Hom.id E₀.toAffine)).mp (by
    rw [← Hom.dual_comp_add_dual_comp x y]; exact (relFrobPrecompRange E₀ E₀).add_mem
      ((mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀ _).mpr <| by
        rw [Hom.degree_comp]; exact dvd_mul_of_dvd_right hy_deg _)
      ((mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀ _).mpr <| by
        rw [Hom.degree_comp, Hom.degree_dual]; exact dvd_mul_of_dvd_left hy_deg _))
  rw [Hom.degree_zsmul, Hom.degree_id, mul_one, sq] at hd
  exact Int.natCast_dvd.mpr ((Fact.out : p.Prime).dvd_mul.mp hd |>.elim id id)

private lemma det_toMatrix_torsionLinearMap_eq_smul_degree {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [DecidableEq Ω] {E₀ E₁ : WeierstrassCurve Ω} [E₀.IsElliptic] [E₁.IsElliptic]
    {q : ℕ} [Fact q.Prime] (hq : (q : Ω) ≠ 0)
    (bT₀ : Module.Basis (Fin 2) (ZMod q) (AddSubgroup.torsionBy E₀.toAffine.Point (q : ℤ)))
    (bT₁ : Module.Basis (Fin 2) (ZMod q) (AddSubgroup.torsionBy E₁.toAffine.Point (q : ℤ))) :
    ∃ c : ZMod q, c ≠ 0 ∧ ∀ f : Hom E₀.toAffine E₁.toAffine,
      (LinearMap.toMatrix bT₀ bT₁ (f.torsionLinearMap q)).det = c * (f.degree : ZMod q) := by
  let B₀ := Isogeny.weilPairingBilin E₀ q hq; let B₁ := Isogeny.weilPairingBilin E₁ q hq
  obtain ⟨_, _, hST⟩ := Isogeny.exists_isPrimitiveRoot_weilPairing E₁ q hq
  let e := (IsPrimitiveRoot.coe_units_iff.mp hST).zmodEquivRootsOfUnity
  have hne : ∀ (W : WeierstrassCurve Ω) [W.IsElliptic]
      (bT : Module.Basis (Fin 2) (ZMod q) (AddSubgroup.torsionBy W.toAffine.Point (q : ℤ))),
      Isogeny.weilPairingBilin W q hq (bT 0) (bT 1) ≠ 0 := fun W _ bT h0 ↦
    bT.ne_zero 0 (Isogeny.separatingLeft_weilPairingBilin W q hq (bT 0) fun x ↦ by
      rw [← bT.sum_repr x, Fin.sum_univ_two, map_add, map_smul, map_smul,
        (Isogeny.isAlt_weilPairingBilin W q hq).self_eq_zero (bT 0), h0]; simp)
  let ω₀ := B₀ (bT₀ 0) (bT₀ 1); let ω₁ := B₁ (bT₁ 0) (bT₁ 1)
  have hω₀ : ω₀ ≠ 0 := hne E₀ bT₀; have hω₁ : ω₁ ≠ 0 := hne E₁ bT₁
  let u₀ := e.symm ω₀; let u₁ := e.symm ω₁
  have hu₀ : u₀ ≠ 0 := fun h0 ↦ hω₀ (by simpa [u₀] using congrArg e h0)
  have hu₁ : u₁ ≠ 0 := fun h0 ↦ hω₁ (by simpa [u₁] using congrArg e h0)
  refine ⟨u₀ * u₁⁻¹, mul_ne_zero hu₀ (inv_ne_zero hu₁), fun f ↦ ?_⟩
  let A := LinearMap.toMatrix bT₀ bT₁ (f.torsionLinearMap q)
  have hmat : B₁ (f.torsionLinearMap q (bT₀ 0)) (f.torsionLinearMap q (bT₀ 1)) = A.det • ω₁ := by
    have hc : ∀ k, f.torsionLinearMap q (bT₀ k) = A 0 k • bT₁ 0 + A 1 k • bT₁ 1 := fun k ↦ by
      rw [← bT₁.sum_repr (f.torsionLinearMap q (bT₀ k)), Fin.sum_univ_two]
      simp [A, LinearMap.toMatrix_apply]
    have halt := Isogeny.isAlt_weilPairingBilin E₁ q hq
    have h00 : B₁ (bT₁ 0) (bT₁ 0) = 0 := halt.self_eq_zero _
    have h11 : B₁ (bT₁ 1) (bT₁ 1) = 0 := halt.self_eq_zero _
    have hsymm : B₁ (bT₁ 1) (bT₁ 0) = -ω₁ := (halt.neg (bT₁ 0) (bT₁ 1)).symm
    rw [hc 0, hc 1]; simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      h00, h11, hsymm, smul_zero, zero_add, add_zero, smul_neg, smul_smul, Matrix.det_fin_two,
      sub_smul]; rw [mul_comm (A 0 1) (A 1 0), mul_comm (A 1 1) (A 0 0)]; dsimp only [ω₁]; abel
  have hdeg_wp : B₁ (f.torsionLinearMap q (bT₀ 0)) (f.torsionLinearMap q (bT₀ 1)) =
      (f.degree : ZMod q) • ω₀ := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp [Hom.degree_zero]
    · obtain ⟨ψ, rfl⟩ := (Hom.eq_zero_or_exists_ofIsogeny f).resolve_left hf
      rw [Hom.degree_ofIsogeny]; have hwp := ψ.weilPairing_eq_degree_nsmul_weilPairing q hq
        (Hom.torsionLinearMap_apply (Hom.ofIsogeny ψ) q (bT₀ 0)).symm
        (Hom.torsionLinearMap_apply (Hom.ofIsogeny ψ) q (bT₀ 1)).symm
      change B₁ _ _ = (ψ.degree : ZMod q) • ω₀; simp only [B₀, B₁, ω₀,
        Isogeny.weilPairingBilin_apply]; rwa [← Nat.cast_smul_eq_nsmul (ZMod q)] at hwp
  have he_smul : ∀ (a : ZMod q) x, e.symm (a • x) = a * e.symm x := fun a x ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul,
      ZMod.natCast_zmod_val]
  have heq := congrArg e.symm (hmat.symm.trans hdeg_wp); rw [he_smul, he_smul] at heq
  change A.det * u₁ = (f.degree : ZMod q) * u₀ at heq
  rw [show A.det = (A.det * u₁) * u₁⁻¹ by field_simp, heq]; ring

private lemma not_prime_dvd_det_homGramMatrix_of_ne {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] {E₀ E₁ : WeierstrassCurve Ω}
    [E₀.IsElliptic] [E₁.IsElliptic] (b : Module.Basis (Fin 4) ℤ (Hom E₀.toAffine E₁.toAffine))
    (q : ℕ) [Fact q.Prime] (hqp : q ≠ p) : ((homGramMatrix b).det : ZMod q) ≠ 0 := by classical
  have hq : (q : Ω) ≠ 0 := fun h0 ↦ hqp ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
    ((CharP.cast_eq_zero_iff Ω p q).mp h0)).symm
  let M := Hom E₀.toAffine E₁.toAffine; let qMap := modBasisMap b q
  obtain ⟨bT₀⟩ := E₀.nonempty_basis_torsionBy q hq; obtain ⟨bT₁⟩ := E₁.nonempty_basis_torsionBy q hq
  let τM : M →+ Matrix (Fin 2) (Fin 2) (ZMod q) := (LinearMap.toMatrix bT₀ bT₁).toAddMonoidHom.comp
    ⟨⟨fun f ↦ f.torsionLinearMap q, Hom.torsionLinearMap_zero q⟩,
      fun f g ↦ Hom.torsionLinearMap_add f g q⟩
  have hker_eq : qMap.ker = τM.ker := by
    ext x; rw [mem_ker_modBasisMap_iff, AddMonoidHom.mem_ker]; constructor
    · rintro ⟨g, rfl⟩; change (LinearMap.toMatrix bT₀ bT₁) (((q : ℤ) • g).torsionLinearMap q) = 0
      rw [Hom.torsionLinearMap_zsmul,
        show ((q : ℤ) • g.torsionLinearMap q) = 0 from by ext v; simp [natCast_zsmul], map_zero]
    · intro hx; obtain ⟨g, hg⟩ := exists_zsmul_eq_of_torsionLinearMap_eq_zero hq
        ((LinearMap.toMatrix bT₀ bT₁).injective (by simpa [τM] using hx)); exact ⟨g, hg.symm⟩
  have hcard_q : Nat.card (M ⧸ τM.ker) = q ^ 4 := by
    rw [Nat.card_congr ((QuotientAddGroup.quotientAddEquivOfEq hker_eq).symm.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective qMap (modBasisMap_surjective b q))).toEquiv,
      Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have _ : Finite (M ⧸ τM.ker) :=
    Nat.finite_of_card_ne_zero (hcard_q ▸ pow_ne_zero 4 (Fact.out : q.Prime).ne_zero)
  let _ := Fintype.ofFinite (M ⧸ τM.ker); have hτ_surj : Function.Surjective τM := fun A ↦ by
    have hbij := (Fintype.bijective_iff_injective_and_card (QuotientAddGroup.kerLift τM)).mpr
      ⟨QuotientAddGroup.kerLift_injective τM, by
        simpa [Nat.card_eq_fintype_card] using hcard_q.trans (by
          rw [Nat.card_congr Matrix.of.symm, Nat.card_fun, Nat.card_fun, Nat.card_zmod,
            Nat.card_fin]; ring : q ^ 4 = Nat.card (Matrix (Fin 2) (Fin 2) (ZMod q)))⟩
    obtain ⟨qbar, hqbar⟩ := hbij.surjective A
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective qbar; exact ⟨x, hqbar⟩
  obtain ⟨c, _, hc_det⟩ := det_toMatrix_torsionLinearMap_eq_smul_degree hq bT₀ bT₁
  let Gq := (homGramMatrix b).map (Int.castRingHom (ZMod q)); intro hdet0
  obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_of_det_eq_zero
    ((show Gq.det = ((homGramMatrix b).det : ZMod q) from by
      dsimp only [Gq]; rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl).trans hdet0)
  obtain ⟨y, hy⟩ := modBasisMap_surjective b q v
  have hBmat : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod q), (A + τM y).det - A.det - (τM y).det = 0 :=
    fun A ↦ by
      obtain ⟨x, rfl⟩ := hτ_surj A
      have hpol : (τM (x + y)).det - (τM x).det - (τM y).det = c * ((degP x y : ℤ) : ZMod q) := by
        rw [show (τM (x + y)).det = c * ((x + y).degree : ZMod q) from hc_det _,
          show (τM x).det = c * (x.degree : ZMod q) from hc_det _,
          show (τM y).det = c * (y.degree : ZMod q) from hc_det _, ← mul_sub, ← mul_sub,
          ← show ((x + y).degree : ℤ) - (x.degree : ℤ) - (y.degree : ℤ) = degP x y by
            simp [degP, QuadraticMap.polar]]; push_cast; rfl
      have hbil : ((degP x y : ℤ) : ZMod q) = qMap x ⬝ᵥ Gq *ᵥ qMap y := by
        rw [congrArg (Int.cast (R := ZMod q)) (polar_degree_basis b x y)]; push_cast; simp only
          [qMap, modBasisMap, Gq, dotProduct, Matrix.mulVec, Matrix.map_apply, Int.coe_castRingHom,
            AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [← map_add τM, hpol, hbil, hy, hv0, dotProduct_zero, mul_zero]
  have hτy0 : τM y = 0 := by
    have h_sub : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod q),
        A 0 0 * τM y 1 1 + τM y 0 0 * A 1 1 - A 0 1 * τM y 1 0 - τM y 0 1 * A 1 0 = 0 :=
      fun A ↦ by
        have h := hBmat A; simp only [Matrix.det_fin_two, Matrix.add_apply] at h
        linear_combination h
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply] <;>
      [simpa using h_sub (Matrix.single 1 1 1); simpa using h_sub (Matrix.single 1 0 1);
       simpa using h_sub (Matrix.single 0 1 1); simpa using h_sub (Matrix.single 0 0 1)]
  exact hv_ne (hy ▸ AddMonoidHom.mem_ker.mp (hker_eq ▸ AddMonoidHom.mem_ker.mpr hτy0))

private lemma det_homGramMatrix_eq_of_basis_change {K : Type u} [Field K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (b₁ b₂ : Module.Basis (Fin 4) ℤ (Hom W₁.toAffine W₂.toAffine)) :
    (homGramMatrix b₂).det = (homGramMatrix b₁).det := by
  let C := b₁.toMatrix b₂; let _ := b₁.invertibleToMatrix b₂
  have hmat : homGramMatrix b₂ = Cᵀ * homGramMatrix b₁ * C := by
    ext j k; change degP (b₂ j) (b₂ k) = _; rw [polar_degree_basis b₁ (b₂ j) (b₂ k)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, C,
      Module.Basis.toMatrix_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rcases Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det C).mp (isUnit_of_invertible C)) with
    h1 | h1 <;> simp [hmat, Matrix.det_mul, Matrix.det_transpose, h1]

private lemma exists_add_not_mem_of_card_quot_four {M : Type*} [AddCommGroup M]
    {H : AddSubgroup M} (h4 : Nat.card (M ⧸ H) = 4) {x : M} (h2 : (2 : ℤ) • x ∈ H) :
    ∃ y : M, y ∉ H ∧ x + y ∉ H := by classical
  have _ : Finite (M ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (M ⧸ H)
  obtain ⟨yb, hy0, hyx⟩ : ∃ yb : M ⧸ H, yb ≠ 0 ∧ yb ≠ QuotientAddGroup.mk x := by
    by_contra h; push Not at h
    have hle := (Finset.card_le_card (s := (Finset.univ : Finset (M ⧸ H)))
      (t := {0, QuotientAddGroup.mk x}) fun y _ ↦ by
        by_cases hy : y = 0 <;> [simp [hy]; simp [h y hy]]).trans Finset.card_le_two
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h4] at hle; omega
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective yb
  exact ⟨y, fun hy ↦ hy0 ((QuotientAddGroup.eq_zero_iff _).mpr hy), fun hxy ↦ hyx (by
    rw [eq_comm, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
      show x - y = (2 : ℤ) • x - (x + y) from by rw [two_zsmul]; abel]; exact H.sub_mem h2 hxy)⟩

private lemma not_all_polar_sq_dvd_of_mem_relFrob {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] {E₀ E₁ : WeierstrassCurve Ω}
    [E₀.IsElliptic] [E₁.IsElliptic] (hE₀ : E₀.IsSupersingular p)
    (ψ₀ : Isogeny E₀.toAffine E₁.toAffine)
    (b : Module.Basis (Fin 4) ℤ (Hom E₀.toAffine E₁.toAffine))
    {y : Hom E₀.toAffine E₁.toAffine} (hy_mem : y ∈ relFrobPrecompRange E₀ E₁)
    (hy_not : ¬ ∃ g : Hom E₀.toAffine E₁.toAffine, y = (p : ℤ) • g)
    (hpol_p2 : ∀ z ∈ relFrobPrecompRange E₀ E₁, (p : ℤ) ^ 2 ∣ degP y z) : False := by
  let M := Hom E₀.toAffine E₁.toAffine; let ΦM := relFrobPrecompRange E₀ E₁
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | _
  · let pM := (LinearMap.range ((2 : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))).toAddSubgroup
    have hpM_le : pM ≤ ΦM := by rintro _ ⟨w, rfl⟩; exact p_zsmul_mem_relFrobPrecompRange w
    have hcard_pM : Nat.card (ΦM ⧸ pM.addSubgroupOf ΦM) = 4 := by
      have hmul := AddSubgroup.relIndex_mul_index hpM_le; rw [show pM.index = 2 ^ 4 from by
        simpa [pM] using index_range_zsmul b 2, AddSubgroup.index_eq_card,
        natCard_hom_quotient_relFrobPrecompRange hE₀ ψ₀, AddSubgroup.relIndex,
        AddSubgroup.index_eq_card] at hmul; exact mul_right_cancel₀ (by decide) hmul
    obtain ⟨⟨z, hz_mem⟩, hz_n, hyz_n⟩ :=
      exists_add_not_mem_of_card_quot_four hcard_pM (x := ⟨y, hy_mem⟩) ⟨y, rfl⟩
    have hdeg4 : ∀ w ∈ ΦM, (¬ ∃ g : M, w = (2 : ℤ) • g) → w.degree % 4 = 2 := fun w hw hwn ↦ by
      have := (mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀ w).mp hw
      have : ¬ 4 ∣ w.degree := fun h4 ↦ hwn (exists_hom_p_zsmul_eq_of_isSupersingular_dvd_sq'
        hE₀ (fun h0 ↦ hwn ⟨0, by simp [h0]⟩) h4); omega
    have hpol := hpol_p2 z hz_mem; have := hdeg4 y hy_mem hy_not
    have := hdeg4 z hz_mem fun ⟨g, hg⟩ ↦ hz_n ⟨g, hg.symm⟩
    have := hdeg4 (y + z) (ΦM.add_mem hy_mem hz_mem) fun ⟨g, hg⟩ ↦ hyz_n ⟨g, hg.symm⟩
    change (4 : ℤ) ∣ ((y + z).degree : ℤ) - (y.degree : ℤ) - (z.degree : ℤ) at hpol; omega
  · have h2y := degP_self y ▸ hpol_p2 y hy_mem
    exact hy_not (exists_hom_p_zsmul_eq_of_isSupersingular_dvd_sq' hE₀ (fun h0 ↦
      hy_not ⟨0, by simp [h0]⟩) (Int.natCast_dvd_natCast.mp
      (((coprime_int_two_of_ne_two (by omega)).pow_left).dvd_of_dvd_mul_left h2y)))

private lemma not_all_polar_dvd_of_not_mem_relFrob {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] {E₀ E₁ : WeierstrassCurve Ω}
    [E₀.IsElliptic] [E₁.IsElliptic] (hE₀ : E₀.IsSupersingular p)
    (ψ₀ : Isogeny E₀.toAffine E₁.toAffine) {x : Hom E₀.toAffine E₁.toAffine}
    (hx_not : x ∉ relFrobPrecompRange E₀ E₁)
    (hpol_p : ∀ u : Hom E₀.toAffine E₁.toAffine, (p : ℤ) ∣ degP x u) : False := by
  let ΦM := relFrobPrecompRange E₀ E₁; rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | _
  · obtain ⟨y, hy_not, hxy_not⟩ := exists_add_not_mem_of_card_quot_four
      ((natCard_hom_quotient_relFrobPrecompRange hE₀ ψ₀).trans (by decide))
      (p_zsmul_mem_relFrobPrecompRange x)
    have hodd : ∀ w ∉ ΦM, w.degree % 2 = 1 := fun w hw ↦ by
      have := (mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀ w).not.mp hw; omega
    have hpol := hpol_p y; have := hodd x hx_not; have := hodd y hy_not
    have := hodd (x + y) hxy_not
    change (2 : ℤ) ∣ ((x + y).degree : ℤ) - (x.degree : ℤ) - (y.degree : ℤ) at hpol; omega
  · have h2x := degP_self x ▸ hpol_p x
    exact hx_not ((mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀ x).mpr
      (Int.natCast_dvd_natCast.mp ((coprime_int_two_of_ne_two (by omega)).dvd_of_dvd_mul_left h2x)))

private lemma prime_sq_dvd_and_not_cube_dvd_det_homGramMatrix {Ω : Type u} [Field Ω]
    [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] {E₀ E₁ : WeierstrassCurve Ω}
    [E₀.IsElliptic] [E₁.IsElliptic] (hE₀ : E₀.IsSupersingular p)
    (ψ₀ : Isogeny E₀.toAffine E₁.toAffine)
    (b : Module.Basis (Fin 4) ℤ (Hom E₀.toAffine E₁.toAffine)) :
    (p : ℤ) ^ 2 ∣ (homGramMatrix b).det ∧ ¬ (p : ℤ) ^ 3 ∣ (homGramMatrix b).det := by classical
  let M := Hom E₀.toAffine E₁.toAffine; let ΦM := relFrobPrecompRange E₀ E₁
  let N := ΦM.toIntSubmodule; have _ := isTorsionFree_hom_of_isElliptic E₀.toAffine E₁.toAffine
  have _ := Module.Finite.of_basis b; have _ := Module.Free.of_basis b
  have hrank : Module.finrank ℤ N = Module.finrank ℤ M := le_antisymm (Submodule.finrank_le N)
    (LinearMap.finrank_le_finrank_of_injective (f := ⟨⟨fun x ↦ ⟨(p : ℤ) • x,
      p_zsmul_mem_relFrobPrecompRange x⟩, fun _ _ ↦ Subtype.ext (smul_add _ _ _)⟩,
      fun _ _ ↦ Subtype.ext (smul_comm _ _ _)⟩) fun _ _ h ↦ smul_right_injective M
      (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (by simpa using Subtype.ext_iff.mp h))
  let b' := Submodule.smithNormalFormTopBasis b hrank
  let ab := Submodule.smithNormalFormBotBasis b hrank
  let a := Submodule.smithNormalFormCoeffs b hrank
  have hab := Submodule.smithNormalFormBotBasis_def b hrank
  have hrepr : ∀ (z : N) (k : Fin 4), b'.repr (z : M) k = ab.repr z k * a k := fun z k ↦ by
    rw [← repr_sum_zsmul b' (fun j ↦ ab.repr z j * a j) k]; congr 2; conv_lhs =>
      rw [← ab.sum_repr z, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [SetLike.val_smul, hab j, mul_smul]
  have hprod_a : ∏ i : Fin 4, (a i).natAbs = p ^ 2 := by
    rw [← show Nat.card (M ⧸ N) = p ^ 2 from natCard_hom_quotient_relFrobPrecompRange hE₀ ψ₀,
      ← Submodule.natAbs_det_basis_change b' N ab, Module.Basis.det_apply,
      show b'.toMatrix (Subtype.val ∘ ab) = Matrix.diagonal a from by
        ext i j; rw [Module.Basis.toMatrix_apply, Function.comp_apply, hab j, map_zsmul,
          Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
          Matrix.diagonal_apply]
        by_cases h1 : i = j <;> [(subst h1; simp [a]); simp [h1, Ne.symm h1]],
      Matrix.det_diagonal, Int.natAbs_prod]
  have ha_cases : ∀ i : Fin 4, (a i).natAbs = 1 ∨ (a i).natAbs = p := fun i ↦
    (Nat.dvd_prime Fact.out).mp (Int.natAbs_dvd_natAbs.mpr <| by
      have h := hrepr ⟨(p : ℤ) • b' i, p_zsmul_mem_relFrobPrecompRange (b' i)⟩ i
      simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at h
      exact ⟨ab.repr ⟨_, p_zsmul_mem_relFrobPrecompRange (b' i)⟩ i, h.trans (mul_comm _ _)⟩)
  let P : Fin 4 → Prop := fun i ↦ (a i).natAbs = 1
  let S₁ := Finset.univ.filter P; let S₂ := Finset.univ.filter (fun i ↦ ¬ P i)
  have hS₁ : S₁.card = 2 := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P (fun i ↦ (a i).natAbs),
      Finset.prod_eq_one (fun _ hi ↦ (Finset.mem_filter.mp hi).2), one_mul,
      show ∏ i ∈ S₂, (a i).natAbs = p ^ S₂.card from by
        rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun i hi ↦
          (ha_cases i).resolve_left (Finset.mem_filter.mp hi).2] at hprod_a
    have := Nat.pow_right_injective (Fact.out : p.Prime).one_lt hprod_a
    have ht := Finset.card_add_card_compl S₁
    rw [show S₁ᶜ = S₂ from by ext; simp [S₁, S₂], Fintype.card_fin] at ht; omega
  have hb'_mem : ∀ i : Fin 4, P i → b' i ∈ ΦM := fun i hi ↦ by
    have hsq : a i * a i = 1 := by rcases Int.natAbs_eq_iff.mp hi with h1 | h1 <;> simp [h1]
    rw [show b' i = a i • (ab i : M) by rw [hab i, ← mul_smul, hsq, one_zsmul]]
    exact ΦM.zsmul_mem (ab i).2 _
  have hnot_P : ∀ i : Fin 4, ¬ P i → (p : ℤ) ∣ a i :=
    fun i hnot ↦ Int.natCast_dvd.mpr ((ha_cases i).resolve_left hnot ▸ dvd_rfl)
  have hdvdP := polar_dvd_prime_of_mem_relFrobPrecompRange (E₁ := E₁) hE₀
  let G' := homGramMatrix b'
  have hG'_symm : ∀ i j : Fin 4, G' i j = G' j i := fun i j ↦ (homGramMatrix_symm b').apply j i
  have hG'_dvd : ∀ i j : Fin 4, P i → (p : ℤ) ∣ G' i j := fun i j hi ↦ by
    simpa [G', homGramMatrix_apply,
      QuadraticMap.polar_comm] using hdvdP (b' j) (b' i) (hb'_mem i hi)
  let d : Fin 4 → ℤ := fun i ↦ if P i then (p : ℤ) else 1
  let H := Matrix.of fun i j ↦ if P i then G' i j / (p : ℤ) else G' i j
  have hdet_eq : (homGramMatrix b).det = (p : ℤ) ^ 2 * H.det := by
    have hG'_eq : G' = Matrix.diagonal d * H := by
      ext i j; simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.of_apply, d, H]
      by_cases hi : P i <;> [simp [hi, Int.mul_ediv_cancel' (hG'_dvd i j hi)]; simp [hi]]
    rw [← det_homGramMatrix_eq_of_basis_change b b']; change G'.det = _
    rw [hG'_eq, Matrix.det_mul, Matrix.det_diagonal, show ∏ i : Fin 4, d i = (p : ℤ) ^ 2 by
      dsimp only [d]; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow,
        mul_one, show Finset.univ.filter P = S₁ from rfl, hS₁]]
  refine ⟨⟨H.det, hdet_eq⟩, fun ⟨k, hk⟩ ↦ ?_⟩; let Hp := H.map (Int.castRingHom (ZMod p))
  have hHp : Hp.det = 0 := by
    dsimp only [Hp]; rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd H.det p).mpr ⟨k, mul_left_cancel₀ (pow_ne_zero 2
      (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) (by rw [← hdet_eq, hk]; ring)⟩
  obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_of_det_eq_zero hHp
  have hrow : ∀ k, ∑ j : Fin 4, (H k j : ZMod p) * v j = 0 := fun k ↦ by
    simpa [Hp, Matrix.mulVec, dotProduct, Matrix.map_apply] using congrFun hv0 k
  have hpol_c : ∀ (c : Fin 4 → ℤ) k, degP (∑ j, c j • b' j) (b' k) = ∑ j, c j * G' j k :=
    fun c k ↦ (polar_degree_sum_left _ _ _).trans
      (Finset.sum_congr rfl fun j _ ↦ by simp only [degP, ← homGramMatrix_apply, G'])
  by_cases hsupp : ∀ j : Fin 4, ¬ P j → v j = 0
  · let c : Fin 4 → ℤ := fun j ↦ if P j then ((v j).val : ℤ) else 0
    let y : M := ∑ j : Fin 4, c j • b' j; have hy_mem : y ∈ ΦM := ΦM.sum_mem fun j _ ↦ by
      by_cases hj : P j <;> [exact ΦM.zsmul_mem (hb'_mem j hj) _; simp [c, hj]]
    refine not_all_polar_sq_dvd_of_mem_relFrob hE₀ ψ₀ b hy_mem (fun ⟨g, hg⟩ ↦ by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
      have hPj₀ : P j₀ := by_contra fun hn ↦ hj₀ (hsupp j₀ hn)
      have hd : (p : ℤ) ∣ b'.repr y j₀ := by rw [hg]; simp [dvd_mul_right]
      rw [repr_sum_zsmul] at hd; simp only [c, hPj₀, ↓reduceIte] at hd
      exact not_prime_dvd_zmod_val hj₀ hd) fun z hz ↦ ?_
    rw [degP_comm, show z = ∑ k : Fin 4, (ab.repr ⟨z, hz⟩ k * a k) • b' k from b'.repr.injective
      (Finsupp.ext fun k ↦ by rw [repr_sum_zsmul]; exact hrepr ⟨z, hz⟩ k), polar_degree_sum_left]
    refine Finset.dvd_sum fun k _ ↦ ?_; rw [degP_comm]; by_cases hk : P k
    · have hpk : degP y (b' k) = (p : ℤ) * ∑ j : Fin 4, c j * H k j := by
        rw [hpol_c c k, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hG'_symm j k]; simp only [H, Matrix.of_apply, hk, ↓reduceIte]
        rw [mul_left_comm, Int.mul_ediv_cancel' (hG'_dvd k j hk)]
      exact dvd_mul_of_dvd_right (by rw [hpk, sq]; exact mul_dvd_mul_left _ (by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ p]; push_cast; convert hrow k using 1
        exact Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : P j <;> simp [c, hj, mul_comm, hsupp j])) _
    · rw [sq]; exact mul_dvd_mul (dvd_mul_of_dvd_right (hnot_P k hk) _) (by
        simpa [degP_comm] using hdvdP (b' k) y hy_mem)
  · push Not at hsupp; obtain ⟨j₀, hj₀_not, hj₀_ne⟩ := hsupp
    let c : Fin 4 → ℤ := fun j ↦ if P j then 0 else ((v j).val : ℤ)
    let x : M := ∑ j : Fin 4, c j • b' j
    refine not_all_polar_dvd_of_not_mem_relFrob hE₀ ψ₀ (fun hx_mem ↦ by
      have h1 := hrepr ⟨x, hx_mem⟩ j₀; rw [repr_sum_zsmul] at h1
      simp only [c, hj₀_not, ↓reduceIte] at h1
      exact not_prime_dvd_zmod_val hj₀_ne (h1 ▸ dvd_mul_of_dvd_right (hnot_P j₀ hj₀_not) _))
      fun u ↦ ?_
    rw [degP_comm, ← b'.sum_repr u, polar_degree_sum_left]
    refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right ?_ _; rw [degP_comm]; by_cases hk : P k
    · exact hdvdP x (b' k) (hb'_mem k hk)
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ p, congrArg (Int.cast (R := ZMod p)) (hpol_c c k)]
      push_cast; convert hrow k using 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [H, Matrix.of_apply, hk, ↓reduceIte]; by_cases hj : P j <;>
        [simp [c, hj, hG'_symm k j ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
          (hG'_dvd j k hj)]; simp [c, hj, hG'_symm j k, mul_comm]]

/-- Every `ℤ`-basis `b` of `Hom(E₀, E₁)` for supersingular `E₀ ∼ E₁` has Gram det `p ^ 2`. -/
theorem det_homGramMatrix_of_isogenous {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {p : ℕ}
    [Fact p.Prime] [CharP Ω p] {E₀ E₁ : WeierstrassCurve Ω} [E₀.IsElliptic] [E₁.IsElliptic]
    (hE₀ : E₀.IsSupersingular p) (ψ₀ : Isogeny E₀.toAffine E₁.toAffine)
    (b : Module.Basis (Fin 4) ℤ (Hom E₀.toAffine E₁.toAffine)) :
    (homGramMatrix b).det = (p : ℤ) ^ 2 := by
  have hpos : 0 < (homGramMatrix b).det := Int.cast_pos.mp <| by
    have := (homGramMatrix_posDef b).det_pos
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at this; exact this
  obtain ⟨⟨k, hk⟩, hnot3⟩ := prime_sq_dvd_and_not_cube_dvd_det_homGramMatrix hE₀ ψ₀ b
  lift k to ℕ using (pos_of_mul_pos_right (hk ▸ hpos) (by positivity)).le; by_cases hk1 : k = 1
  · subst hk1; simpa using hk
  · let q := k.minFac; have : Fact q.Prime := ⟨Nat.minFac_prime hk1⟩
    exact absurd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr
      (hk ▸ dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd k)) _))
      (not_prime_dvd_det_homGramMatrix_of_ne b q fun hqp ↦ hnot3 (by
        obtain ⟨r, hr⟩ := Nat.minFac_dvd k; subst hqp
        exact ⟨(r : ℤ), by rw [hk, hr]; push_cast; ring⟩))

/-- Every `ℤ`-basis `b` of `End(E₀)` for supersingular `E₀` has Gram det `p ^ 2`. -/
theorem det_homGramMatrix_self {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {p : ℕ}
    [Fact p.Prime] [CharP Ω p] (E₀ : WeierstrassCurve Ω) [E₀.IsElliptic]
    (hE₀ : E₀.IsSupersingular p) (b : Module.Basis (Fin 4) ℤ (Hom E₀.toAffine E₀.toAffine)) :
    (homGramMatrix b).det = (p : ℤ) ^ 2 :=
  det_homGramMatrix_of_isogenous hE₀ (Isogeny.id E₀.toAffine) b

/-! ### Section 4: Characteristic-`2` non-degenerate witness -/
/- Characteristic-`2` witness on `deuringNormalForm (0 : AlgebraicClosure (ZMod 2))`. -/
example :
    let _ : (deuringNormalForm (0 : AlgebraicClosure (ZMod 2))).IsElliptic :=
      isElliptic_deuringNormalForm_zero_of_char_two
    let E := deuringNormalForm (0 : AlgebraicClosure (ZMod 2))
    let hss : E.IsSupersingular 2 :=
      isSupersingular_iff_j_eq_zero_of_char_two.mpr j_deuringNormalForm_zero_of_char_two
    Nonempty (Module.Basis (Fin 4) ℤ (Hom E.toAffine E.toAffine)) ∧
    (∀ b : Module.Basis (Fin 4) ℤ (Hom E.toAffine E.toAffine),
      (homGramMatrix b).det = 4 ∧ ((homGramMatrix b).map (Int.castRingHom ℝ)).PosDef) ∧
    Nat.card (Hom E.toAffine E.toAffine ⧸ relFrobPrecompRange E E) = 4 ∧
    (∑ _j ∈ isogenousSupersingularJSet E hss,
      (Nat.card { φ : Hom E.toAffine E.toAffine // φ.degree = 3 } : ℚ) /
        (Nat.card E.autGroup : ℚ)) = 4 := by
  dsimp only; let Ω := AlgebraicClosure (ZMod 2); let E := deuringNormalForm (0 : Ω)
  let _ : E.IsElliptic := isElliptic_deuringNormalForm_zero_of_char_two
  have hss : E.IsSupersingular 2 :=
    isSupersingular_iff_j_eq_zero_of_char_two.mpr j_deuringNormalForm_zero_of_char_two
  obtain ⟨_, _, _, hrank⟩ := hom_free_finrank_eq_four_of_isSupersingular E hss
  refine ⟨⟨(Module.finBasis ℤ (Hom E.toAffine E.toAffine)).reindex (finCongr hrank)⟩,
    fun b ↦ ⟨by simpa using det_homGramMatrix_self E hss b, homGramMatrix_posDef b⟩,
    by simpa using natCard_hom_quotient_relFrobPrecompRange hss (Isogeny.id E.toAffine), ?_⟩
  have hsum := sum_inv_natCard_hom_degree_eq_sigma E hss (isogenousSupersingularJSet E hss)
    Finset.Subset.rfl (fun _ ↦ E) (fun _ _ ↦ inferInstance) (fun j hjS ↦ by
      obtain ⟨F, _, rfl, ⟨φ⟩⟩ := (mem_isogenousSupersingularJSet_iff hss).mp hjS
      have _ : ExpChar Ω 2 := ExpChar.prime Fact.out; dsimp only [E]
      rw [j_deuringNormalForm_zero_of_char_two, isSupersingular_iff_j_eq_zero_of_char_two.mp
        ((Isogeny.isSupersingular_iff φ 2).mp hss)])
    3 (by decide) fun h0 ↦ by have := (CharP.cast_eq_zero_iff Ω 2 3).mp h0; norm_num at this
  rwa [show (3 : ℕ).divisors = {1, 3} from by decide, Finset.sum_pair (by decide),
    show ((1 : ℕ) : ℚ) + ((3 : ℕ) : ℚ) = 4 by norm_num] at hsum
end

end PaperLib.WeierstrassCurve
