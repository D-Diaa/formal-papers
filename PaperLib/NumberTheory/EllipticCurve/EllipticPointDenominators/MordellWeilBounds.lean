module

public import PaperLib.NumberTheory.EllipticCurve.EllipticPointDenominators.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.NumberTheory.FaltingsMordell.CallSilverman
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.Topology.Order.Compact
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

/-!
# Mordell–Weil Quadratic Height Bounds and Prime-Denominator Counting

For an integral Weierstrass curve `E : WeierstrassCurve ℤ` whose rational base change
`E.baseChange ℚ` is an elliptic curve, this module develops the Mordell–Weil lattice-theoretic
and height-theoretic bounds governing the canonical point denominator `pointDenom E`:

1. **Denominator and prime-denominator counting functions (`denomCount`, `primeDenomCount`)**:
   cardinality of rational points `P` with `(pointDenom E P : ℝ) ≤ Z` (respectively, with
   `Nat.Prime (pointDenom E P)`), together with monotonicity and positivity bounds on finite
   sublevel sets.
2. **Canonical-height gap and Mordell–Weil free bases (`IsMordellWeilFreeBasis`)**: Northcott
   finiteness yields a strictly positive lower bound `δ > 0` for `P.canonicalHeight` on non-torsion
   points, the Mordell–Weil theorem yields a free `ℤ`-basis `P : Fin R → E(ℚ)` modulo torsion,
   and positive definiteness of the Néron–Tate Gram matrix together with compactness of the unit
   sphere yields two-sided quadratic bounds `c_h ‖n‖² ≤ canonicalHeight (n · P + S) ≤ C_h ‖n‖²`.
3. **Exponential denominator upper bound and rank-positive counting lower bound**: comparing the
   naïve and canonical heights yields `pointDenom E (n · P + S) < exp (C₀ ‖n‖²)` for `‖n‖ ≥ 1`,
   and when `1 ≤ rank E(ℚ)`, counting integer multiples along a free generator yields
   `c √(log Z) ≤ denomCount E Z` for all `Z ≥ 3`.
4. **Rank-one decomposition, open prime-denominator questions, and finite-group divergence**:
   equivalence `finrank ℤ E(ℚ) = 1 ↔ Nonempty (E(ℚ) ≃+ torsion E(ℚ) × ℤ)`, the canonical open
   prime-denominator density predicates `RankOneWithTorsionPrimeDenomBoundProp` and
   `SubLogLogPrimeDenomDensityProp`, and divergence to `+∞` of the `log log Z`-rescaled prime
   denominator ratio whenever `E(ℚ)` is finite and contains at least one prime-denominator point.

## Main declarations

- `PaperLib.WeierstrassCurve.denomCount`, `PaperLib.WeierstrassCurve.primeDenomCount`,
  `PaperLib.WeierstrassCurve.denomCount_def`, `PaperLib.WeierstrassCurve.primeDenomCount_def`,
  `PaperLib.WeierstrassCurve.primeDenomCount_le_denomCount`,
  `PaperLib.WeierstrassCurve.denomCount_mono`, `PaperLib.WeierstrassCurve.one_le_denomCount`,
  `PaperLib.WeierstrassCurve.denomCount_pos`: point-denominator and prime-denominator counting
  functions and elementary inequalities.
- `PaperLib.WeierstrassCurve.exists_pos_canonicalHeight_gap`: strictly positive canonical-height
  lower bound on non-torsion rational points.
- `PaperLib.WeierstrassCurve.IsMordellWeilFreeBasis`,
  `PaperLib.WeierstrassCurve.isMordellWeilFreeBasis_iff`,
  `PaperLib.WeierstrassCurve.IsMordellWeilFreeBasis.not_isOfFinAddOrder_of_ne_zero`,
  `PaperLib.WeierstrassCurve.IsMordellWeilFreeBasis.injective_sum_zsmul`,
  `PaperLib.WeierstrassCurve.exists_isMordellWeilFreeBasis`: free generators of `E(ℚ)` modulo
  torsion.
- `PaperLib.WeierstrassCurve.exists_canonicalHeight_quadratic_bounds_of_basis`,
  `PaperLib.WeierstrassCurve.exists_pointDenom_lt_exp_of_basis`,
  `PaperLib.WeierstrassCurve.exists_mordellWeil_basis_pointDenom_lt_exp`,
  `PaperLib.WeierstrassCurve.exists_pos_sqrt_log_le_denomCount_of_rank_pos`: quadratic
  canonical-height bounds, exponential point-denominator upper bounds, and `√(log Z)` counting
  lower bound.
- `PaperLib.WeierstrassCurve.finrank_eq_one_iff_nonempty_addEquiv_torsion_prod_int`,
  `PaperLib.WeierstrassCurve.RankOneWithTorsionPrimeDenomBoundProp`,
  `PaperLib.WeierstrassCurve.rankOneWithTorsionPrimeDenomBoundProp_def`,
  `PaperLib.WeierstrassCurve.rankOneWithTorsionPrimeDenomBoundProp_iff`,
  `PaperLib.WeierstrassCurve.SubLogLogPrimeDenomDensityProp`,
  `PaperLib.WeierstrassCurve.subLogLogPrimeDenomDensityProp_def`,
  `PaperLib.WeierstrassCurve.subLogLogPrimeDenomDensityProp_iff`,
  `PaperLib.WeierstrassCurve.finite_primeDenom_set_of_finite`,
  `PaperLib.WeierstrassCurve.tendsto_primeDenom_ratio_mul_log_log_atTop_of_finite`: rank-one
  structure, open prime-denominator questions, and divergence in finite Mordell–Weil groups.
-/

public section

open Filter Height Matrix

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

/-! ### 1. Point Denominator and Prime-Denominator Counting API -/

section CountingAPI

/-- Number of rational points `P` on `E : WeierstrassCurve ℤ` with `(pointDenom E P : ℝ) ≤ Z`
(returning `0` if the sublevel set is infinite). -/
@[expose] noncomputable def denomCount (E : WeierstrassCurve ℤ) (Z : ℝ) : ℕ :=
  Set.ncard {P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z}

/-- Number of rational points `P` on `E : WeierstrassCurve ℤ` whose point denominator
`pointDenom E P` is prime and satisfies `(pointDenom E P : ℝ) ≤ Z` (returning `0` if infinite). -/
@[expose] noncomputable def primeDenomCount (E : WeierstrassCurve ℤ) (Z : ℝ) : ℕ :=
  Set.ncard {P : (E.baseChange ℚ).toAffine.Point |
    Nat.Prime (pointDenom E P) ∧ (pointDenom E P : ℝ) ≤ Z}

/-- Definitional unfolding of `PaperLib.WeierstrassCurve.denomCount`. -/
theorem denomCount_def (E : WeierstrassCurve ℤ) (Z : ℝ) :
    denomCount E Z =
      Set.ncard {P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z} :=
  rfl

/-- Definitional unfolding of `PaperLib.WeierstrassCurve.primeDenomCount`. -/
theorem primeDenomCount_def (E : WeierstrassCurve ℤ) (Z : ℝ) :
    primeDenomCount E Z =
      Set.ncard {P : (E.baseChange ℚ).toAffine.Point |
        Nat.Prime (pointDenom E P) ∧ (pointDenom E P : ℝ) ≤ Z} :=
  rfl

/-- On any finite sublevel set `{P | (pointDenom E P : ℝ) ≤ Z}`, the prime-denominator count is
at most the total denominator count `denomCount E Z`. -/
theorem primeDenomCount_le_denomCount (E : WeierstrassCurve ℤ) {Z : ℝ}
    (hfin : {P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z}.Finite) :
    primeDenomCount E Z ≤ denomCount E Z :=
  Set.ncard_le_ncard (fun _ h ↦ h.2) hfin

/-- Monotonicity of `denomCount E Z` in `Z` whenever the larger sublevel set is finite. -/
@[gcongr]
theorem denomCount_mono (E : WeierstrassCurve ℤ) {Z₁ Z₂ : ℝ} (hZ : Z₁ ≤ Z₂)
    (hfin : {P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z₂}.Finite) :
    denomCount E Z₁ ≤ denomCount E Z₂ :=
  Set.ncard_le_ncard (fun _ h ↦ le_trans h hZ) hfin

/-- When `1 ≤ Z` and `{P | (pointDenom E P : ℝ) ≤ Z}` is finite, `denomCount E Z` is strictly
positive (since `pointDenom E 0 = 1 ≤ Z`). -/
theorem denomCount_pos (E : WeierstrassCurve ℤ) {Z : ℝ} (hZ : 1 ≤ Z)
    (hfin : {P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z}.Finite) :
    0 < denomCount E Z := by
  rw [denomCount_def, Set.ncard_pos hfin]
  refine ⟨0, ?_⟩
  change (pointDenom E (0 : (E.baseChange ℚ).toAffine.Point) : ℝ) ≤ Z
  simpa using hZ

/-- When `1 ≤ Z` and `{P | (pointDenom E P : ℝ) ≤ Z}` is finite, `1 ≤ denomCount E Z`. -/
theorem one_le_denomCount (E : WeierstrassCurve ℤ) {Z : ℝ} (hZ : 1 ≤ Z)
    (hfin : {P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z}.Finite) :
    1 ≤ denomCount E Z :=
  denomCount_pos E hZ hfin

end CountingAPI

/-! ### 2. Canonical-Height Gap, Mordell–Weil Free Basis, and Quadratic Bounds -/

section MordellWeilQuadratic

private def moduleTorsionAddEquiv {G : Type*} [AddCommGroup G] :
    Submodule.torsion ℤ G ≃+ AddCommGroup.torsion G where
  toFun x := ⟨x.1, (SetLike.ext_iff.mp Submodule.torsion_int x.1).mp x.2⟩
  invFun x := ⟨x.1, (SetLike.ext_iff.mp Submodule.torsion_int x.1).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma finrank_prod_int {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ M] [Module.Finite ℤ N] :
    Module.finrank ℤ (M × N) = Module.finrank ℤ M + Module.finrank ℤ N := by
  let π : M × N →ₗ[ℤ] M := LinearMap.fst ℤ M N
  have hrn : Module.finrank ℤ ((M × N) ⧸ LinearMap.ker π) +
      Module.finrank ℤ (LinearMap.ker π) = Module.finrank ℤ (M × N) :=
    (LinearMap.ker π).finrank_quotient_add_finrank
  have hq : Module.finrank ℤ ((M × N) ⧸ LinearMap.ker π) = Module.finrank ℤ M :=
    (π.quotKerEquivOfSurjective Prod.fst_surjective).finrank_eq
  have hk : Module.finrank ℤ (LinearMap.ker π) = Module.finrank ℤ N := by
    rw [LinearMap.ker_fst]
    exact LinearMap.finrank_range_of_inj (LinearMap.inr_injective (R := ℤ) (M := M) (M₂ := N))
  omega

private lemma finite_torsion_of_fg (G : Type*) [AddCommGroup G] [hG : AddGroup.FG G] :
    Finite (AddCommGroup.torsion G) := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr hG
  have : Module.Finite ℤ (Submodule.torsion ℤ G) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hfin : Finite (Submodule.torsion ℤ G) :=
    Module.finite_of_fg_torsion (Submodule.torsion ℤ G)
      (Submodule.torsion_isTorsion (R := ℤ) (M := G))
  exact Finite.of_equiv _ (moduleTorsionAddEquiv (G := G)).toEquiv

private lemma nonempty_addEquiv_fin_finrank_prod_torsion (G : Type*) [AddCommGroup G]
    [hG : AddGroup.FG G] :
    Nonempty (G ≃+ (Fin (Module.finrank ℤ G) → ℤ) × AddCommGroup.torsion G) := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr hG
  obtain ⟨r, ⟨g⟩⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := G ⧸ Submodule.torsion ℤ G)
  obtain ⟨f, hf⟩ := Module.projective_lifting_property _ LinearMap.id
    (Submodule.torsion ℤ G).mkQ_surjective
  have hexact : LinearMap.range (Submodule.torsion ℤ G).subtype =
      LinearMap.ker (Submodule.torsion ℤ G).mkQ := by
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  let e₁ : G ≃ₗ[ℤ] Submodule.torsion ℤ G × (G ⧸ Submodule.torsion ℤ G) :=
    (lequivProdOfRightSplitExact (Submodule.torsion ℤ G).injective_subtype hexact hf).symm
  let e₂ : G ≃+ Submodule.torsion ℤ G × (Fin r →₀ ℤ) :=
    e₁.toAddEquiv.trans ((AddEquiv.refl _).prodCongr g.toAddEquiv)
  let e₃ : G ≃+ (Fin r → ℤ) × AddCommGroup.torsion G :=
    e₂.trans <| AddEquiv.prodComm.trans <|
      Finsupp.addEquivFunOnFinite.prodCongr moduleTorsionAddEquiv
  have hfinTor : Finite (AddCommGroup.torsion G) := finite_torsion_of_fg G
  have : Module.Finite ℤ (AddCommGroup.torsion G) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  have htor_rk : Module.finrank ℤ (AddCommGroup.torsion G) = 0 :=
    Module.IsTorsion.finrank_eq_zero
      (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite)
  have hr : Module.finrank ℤ G = r := by
    rw [e₃.toIntLinearEquiv.finrank_eq, finrank_prod_int, Module.finrank_fin_fun, htor_rk,
      add_zero]
  exact hr ▸ ⟨e₃⟩

private lemma exists_pos_quadratic_bounds {R : ℕ} (hR : 0 < R)
    {M : Matrix (Fin R) (Fin R) ℝ} (hM : M.PosDef) :
    ∃ c_h C_h : ℝ, 0 < c_h ∧ c_h ≤ C_h ∧
      ∀ v : Fin R → ℝ,
        c_h * (∑ i, v i ^ 2) ≤ v ⬝ᵥ M *ᵥ v ∧ v ⬝ᵥ M *ᵥ v ≤ C_h * (∑ i, v i ^ 2) := by
  let q : (Fin R → ℝ) → ℝ := fun x ↦ x ⬝ᵥ M *ᵥ x
  have hcont : Continuous q := by
    simp only [q, dotProduct, Matrix.mulVec]
    fun_prop
  have hsmul : ∀ (t : ℝ) (x : Fin R → ℝ), q (t • x) = t ^ 2 * q x := by
    intro t x
    simp only [q, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  let sphere : Set (Fin R → ℝ) := {x : Fin R → ℝ | ∑ i, x i ^ 2 = 1}
  have hsne : sphere.Nonempty := by
    refine ⟨Pi.single (M := fun _ ↦ ℝ) ⟨0, hR⟩ 1, ?_⟩
    simp [sphere, Pi.single_apply]
  have hclosed : IsClosed sphere := by
    have hcont_norm : Continuous (fun x : Fin R → ℝ ↦ ∑ i, x i ^ 2) := by fun_prop
    exact isClosed_singleton.preimage hcont_norm
  have hsub : sphere ⊆ Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1) := by
    intro x hx
    have hx1 : ∑ i, x i ^ 2 = 1 := hx
    constructor <;> intro i
    · have hle : x i ^ 2 ≤ 1 := by
        rw [← hx1]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
      nlinarith
    · have hle : x i ^ 2 ≤ 1 := by
        rw [← hx1]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
      nlinarith
  have hcomp : IsCompact sphere := isCompact_Icc.of_isClosed_subset hclosed hsub
  obtain ⟨u_min, hu_min, hmin⟩ := hcomp.exists_isMinOn hsne hcont.continuousOn
  obtain ⟨u_max, _, hmax⟩ := hcomp.exists_isMaxOn hsne hcont.continuousOn
  have hu_ne : u_min ≠ 0 := by
    intro h0
    have hsum : ∑ i : Fin R, u_min i ^ 2 = 1 := hu_min
    simp [h0] at hsum
  have hc_pos : 0 < q u_min := by
    simpa [q] using hM.dotProduct_mulVec_pos hu_ne
  refine ⟨q u_min, q u_max, hc_pos, hmax hu_min, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv
    simp [q]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hnorm_pos : 0 < ∑ i, v i ^ 2 := by
      have hi₀_pos : 0 < v i₀ ^ 2 := sq_pos_of_ne_zero hi₀
      exact lt_of_lt_of_le hi₀_pos
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i₀))
    let r : ℝ := Real.sqrt (∑ i, v i ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
    have hr_sq : r ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt hnorm_pos.le
    let u : Fin R → ℝ := r⁻¹ • v
    have hu_mem : u ∈ sphere := by
      change ∑ i, (r⁻¹ * v i) ^ 2 = 1
      have hfac : ∑ i, (r⁻¹ * v i) ^ 2 = (r ^ 2)⁻¹ * ∑ i, v i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hfac, hr_sq, inv_mul_cancel₀ hnorm_pos.ne']
    have hv_eq : v = r • u := by
      ext i
      simp [u, hr_pos.ne']
    have hqv : q v = (∑ i, v i ^ 2) * q u := by
      conv_lhs => rw [hv_eq]
      rw [hsmul, hr_sq]
    change q u_min * (∑ i, v i ^ 2) ≤ q v ∧ q v ≤ q u_max * (∑ i, v i ^ 2)
    rw [hqv]
    exact ⟨mul_comm (q u_min) _ ▸ mul_le_mul_of_nonneg_left (hmin hu_mem) hnorm_pos.le,
      mul_comm (q u_max) _ ▸ mul_le_mul_of_nonneg_left (hmax hu_mem) hnorm_pos.le⟩

/-- **Positive canonical-height gap**: on any elliptic curve `E : WeierstrassCurve ℤ` over `ℚ`,
there exists a constant `δ > 0` such that `δ ≤ P.canonicalHeight` for every non-torsion rational
point `P`. -/
theorem exists_pos_canonicalHeight_gap (E : WeierstrassCurve ℤ) [(E.baseChange ℚ).IsElliptic] :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ P : (E.baseChange ℚ).toAffine.Point, ¬ IsOfFinAddOrder P → δ ≤ P.canonicalHeight := by
  classical
  let W := (E.baseChange ℚ).toAffine
  let F₁ : Set W.Point := {P : W.Point | P.canonicalHeight ≤ 1}
  have hF₁ : F₁.Finite :=
    Northcott.finite_le (h := Affine.Point.canonicalHeight (W := W)) 1
  let S : Set W.Point := {P ∈ F₁ | ¬ IsOfFinAddOrder P}
  have hS : S.Finite := hF₁.subset fun _ h ↦ h.1
  by_cases hne : S.Nonempty
  · let T : Finset W.Point := hS.toFinset
    have hT : T.Nonempty := hS.toFinset_nonempty.mpr hne
    let vals : Finset ℝ := T.image (fun P : W.Point ↦ P.canonicalHeight)
    have hvals : vals.Nonempty := hT.image _
    refine ⟨vals.min' hvals, ?_, fun P hP ↦ ?_⟩
    · rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨P, hPT, rfl⟩ := Finset.mem_image.mp hy
      have hPS : P ∈ S := hS.mem_toFinset.mp hPT
      have hne0 : P.canonicalHeight ≠ 0 :=
        mt (Affine.Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder (W := W) P).mp hPS.2
      exact lt_of_le_of_ne P.canonicalHeight_nonneg hne0.symm
    · by_cases hle1 : P.canonicalHeight ≤ 1
      · have hPT : P ∈ T := hS.mem_toFinset.mpr ⟨hle1, hP⟩
        exact Finset.min'_le vals P.canonicalHeight (Finset.mem_image_of_mem _ hPT)
      · obtain ⟨P₀, hP₀T⟩ := hT
        have hP₀S : P₀ ∈ S := hS.mem_toFinset.mp hP₀T
        have hmin_le : vals.min' hvals ≤ P₀.canonicalHeight :=
          Finset.min'_le vals P₀.canonicalHeight (Finset.mem_image_of_mem _ hP₀T)
        exact le_trans (le_trans hmin_le hP₀S.1) (le_of_not_ge hle1)
  · refine ⟨1, one_pos, fun P hP ↦ ?_⟩
    by_contra! hlt
    exact hne ⟨P, hlt.le, hP⟩

/-- A tuple `P : Fin R → E(ℚ)` (with `R = Module.finrank ℤ E(ℚ)`) is a **Mordell–Weil free basis**
of `E` if every `Q ∈ E(ℚ)` decomposes as `(∑ i, n i • P i) + S.1` with `S` torsion and
`(∑ i, n i • P i) + S.1 = 0` forces `n = 0`. -/
def IsMordellWeilFreeBasis (E : WeierstrassCurve ℤ)
    (P : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) →
      (E.baseChange ℚ).toAffine.Point) : Prop :=
  (∀ Q : (E.baseChange ℚ).toAffine.Point,
    ∃ (n : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) → ℤ)
      (S : AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point),
      Q = (∑ i, n i • P i) + S.1) ∧
  ∀ (n : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) → ℤ)
    (S : AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point),
    (∑ i, n i • P i) + S.1 = 0 → n = 0

/-- Characterization of `PaperLib.WeierstrassCurve.IsMordellWeilFreeBasis`. -/
theorem isMordellWeilFreeBasis_iff (E : WeierstrassCurve ℤ)
    (P : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) →
      (E.baseChange ℚ).toAffine.Point) :
    IsMordellWeilFreeBasis E P ↔
      (∀ Q : (E.baseChange ℚ).toAffine.Point,
        ∃ (n : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) → ℤ)
          (S : AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point),
          Q = (∑ i, n i • P i) + S.1) ∧
      ∀ (n : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) → ℤ)
        (S : AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point),
        (∑ i, n i • P i) + S.1 = 0 → n = 0 :=
  Iff.rfl

/-- Every nonzero `ℤ`-linear combination of a Mordell–Weil free basis has infinite additive order.
-/
theorem IsMordellWeilFreeBasis.not_isOfFinAddOrder_of_ne_zero
    {E : WeierstrassCurve ℤ}
    {P : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) →
      (E.baseChange ℚ).toAffine.Point}
    (hP : IsMordellWeilFreeBasis E P)
    {n : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) → ℤ} (hn : n ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, n i • P i) := by
  intro hfin
  let S : AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point :=
    ⟨-(∑ i, n i • P i), (AddCommGroup.mem_torsion _).mpr hfin.neg⟩
  exact hn (hP.2 n S (add_neg_cancel _))

/-- The `ℤ`-linear combination map `n ↦ ∑ i, n i • P i` attached to a Mordell–Weil free basis is
injective. -/
theorem IsMordellWeilFreeBasis.injective_sum_zsmul
    {E : WeierstrassCurve ℤ}
    {P : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) →
      (E.baseChange ℚ).toAffine.Point}
    (hP : IsMordellWeilFreeBasis E P) :
    Function.Injective
      (fun n : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) → ℤ ↦ ∑ i, n i • P i) := by
  intro n₁ n₂ hEq
  have hsub : (∑ i, (n₁ i - n₂ i) • P i) +
      (0 : AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point).1 = 0 := by
    simp only [ZeroMemClass.coe_zero, add_zero, sub_smul, Finset.sum_sub_distrib, hEq, sub_self]
  have hn0 := hP.2 (n₁ - n₂) 0 hsub
  ext i
  exact sub_eq_zero.mp (congrFun hn0 i)

/-- **Existence of a Mordell–Weil free basis**: every elliptic curve `E : WeierstrassCurve ℤ` over
`ℚ` admits a Mordell–Weil free basis `P : Fin (Module.finrank ℤ E(ℚ)) → E(ℚ)`. -/
theorem exists_isMordellWeilFreeBasis (E : WeierstrassCurve ℤ) [(E.baseChange ℚ).IsElliptic] :
    ∃ P, IsMordellWeilFreeBasis E P := by
  classical
  let G := (E.baseChange ℚ).toAffine.Point
  have : AddGroup.FG G := WeierstrassCurve.Affine.fg_point_of_numberField
  obtain ⟨e⟩ := nonempty_addEquiv_fin_finrank_prod_torsion G
  let π₁ : G →+ (Fin (Module.finrank ℤ G) → ℤ) := (AddMonoidHom.fst _ _).comp e.toAddMonoidHom
  let π₂ : G →+ AddCommGroup.torsion G := (AddMonoidHom.snd _ _).comp e.toAddMonoidHom
  let P : Fin (Module.finrank ℤ G) → G := fun i ↦ e.symm (Pi.single i 1, 0)
  have hπ₁_P : ∀ i, π₁ (P i) = Pi.single i 1 := fun i ↦ by
    simp [π₁, P]
  have hπ₂_P : ∀ i, π₂ (P i) = 0 := fun i ↦ by
    simp [π₂, P]
  refine ⟨P, ⟨fun Q ↦ ?_, fun n S hsum ↦ ?_⟩⟩
  · let t₀ : G := e.symm (0, π₂ Q)
    have ht₀ : IsOfFinAddOrder t₀ := by
      have ht : IsOfFinAddOrder (π₂ Q).1 := (π₂ Q).2
      rw [isOfFinAddOrder_iff_nsmul_eq_zero] at ht ⊢
      obtain ⟨m, hm, hmt⟩ := ht
      refine ⟨m, hm, e.injective ?_⟩
      rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero]
      ext
      · simp
      · simpa using hmt
    refine ⟨π₁ Q, ⟨t₀, (AddCommGroup.mem_torsion _).mpr ht₀⟩, e.injective (Prod.ext ?_ ?_)⟩
    · change π₁ Q = π₁ ((∑ j, π₁ Q j • P j) + t₀)
      rw [map_add, map_sum]
      simp_rw [map_zsmul, hπ₁_P]
      ext i
      simp [π₁, t₀, Pi.single_apply]
    · change π₂ Q = π₂ ((∑ j, π₁ Q j • P j) + t₀)
      simp_rw [map_add, map_sum, map_zsmul, hπ₂_P]
      simp [π₂, t₀]
  · have h1 := congrArg π₁ hsum
    rw [map_add, map_sum, map_zero] at h1
    have htor : π₁ S.1 = 0 := by
      obtain ⟨m, hm, hmS⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp S.2
      have hm1 : m • π₁ S.1 = 0 := by
        rw [← map_nsmul, hmS, map_zero]
      ext i
      have hi : (m : ℤ) * π₁ S.1 i = 0 := by
        have := congrFun hm1 i
        simpa [nsmul_eq_mul] using this
      exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
    rw [htor, add_zero] at h1
    ext i
    have hi := congrFun h1 i
    simpa [map_zsmul, hπ₁_P, Pi.single_apply] using hi

/-- **Two-sided quadratic bounds on the Néron–Tate canonical height**: for any Mordell–Weil free
basis `P`, there exist `0 < c_h ≤ C_h` such that
`c_h * ∑ i, (n i)² ≤ canonicalHeight ((∑ i, n i • P i) + S.1) ≤ C_h * ∑ i, (n i)²`
for all `n : Fin R → ℤ` and all torsion points `S`. -/
theorem exists_canonicalHeight_quadratic_bounds_of_basis (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic]
    {P : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) →
      (E.baseChange ℚ).toAffine.Point}
    (hP : IsMordellWeilFreeBasis E P) :
    ∃ c_h C_h : ℝ, 0 < c_h ∧ c_h ≤ C_h ∧
      ∀ (n : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) → ℤ)
        (S : AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point),
        c_h * (∑ i, (n i : ℝ) ^ 2) ≤ ((∑ i, n i • P i) + S.1).canonicalHeight ∧
        ((∑ i, n i • P i) + S.1).canonicalHeight ≤ C_h * (∑ i, (n i : ℝ) ^ 2) := by
  classical
  let W := (E.baseChange ℚ).toAffine
  let G := W.Point
  let h_naive : G → ℝ := WeierstrassCurve.Affine.Point.naiveHeight (W := W)
  have hh : Height.IsApproxParallelogramHeight h_naive :=
    Height.isApproxParallelogramHeight_naiveHeight W
  have hcanon_eq : ∀ (n : Fin (Module.finrank ℤ G) → ℤ) (S : AddCommGroup.torsion G),
      ((∑ i, n i • P i) + S.1).canonicalHeight =
        Height.abelianNeronTateModTorsion hh
          (Submodule.Quotient.mk (∑ i, n i • P i))
          (Submodule.Quotient.mk (∑ i, n i • P i)) := by
    intro n S
    have hS_mem : S.1 ∈ Submodule.torsion ℤ G :=
      (SetLike.ext_iff.mp Submodule.torsion_int S.1).mpr S.2
    have hmk : (Submodule.Quotient.mk ((∑ i, n i • P i) + S.1) :
        G ⧸ Submodule.torsion ℤ G) = Submodule.Quotient.mk (∑ i, n i • P i) := by
      rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr hS_mem, add_zero]
    rw [← Height.abelianCanonicalHeight_naiveHeight_eq_canonicalHeight W,
      ← Height.abelianNeronTatePairing_self hh, ← Height.abelianNeronTateModTorsion_mk hh, hmk]
  by_cases hR0 : Module.finrank ℤ G = 0
  · refine ⟨1, 1, one_pos, le_rfl, fun n S ↦ ?_⟩
    have hsum0 : (∑ i : Fin (Module.finrank ℤ G), (n i : ℝ) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
    have hpt0 : (∑ i : Fin (Module.finrank ℤ G), n i • P i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
    have hcanon0 : ((∑ i, n i • P i) + S.1).canonicalHeight = 0 := by
      rw [hpt0, zero_add]
      exact Affine.Point.canonicalHeight_eq_zero_of_isOfFinAddOrder S.2
    rw [hsum0, hcanon0]
    norm_num
  · have hR_pos : 0 < Module.finrank ℤ G := Nat.pos_of_ne_zero hR0
    let QMod := G ⧸ Submodule.torsion ℤ G
    let mkQ : G →ₗ[ℤ] QMod := (Submodule.torsion ℤ G).mkQ
    let v : Fin (Module.finrank ℤ G) → QMod := fun i ↦ mkQ (P i)
    have hli : LinearIndependent ℤ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmk : mkQ (∑ i, g i • P i) = 0 := by
        simpa [v, map_sum, map_zsmul] using hg
      change (Submodule.Quotient.mk (∑ i, g i • P i) : QMod) = 0 at hmk
      rw [Submodule.Quotient.mk_eq_zero] at hmk
      have htor : IsOfFinAddOrder (∑ i, g i • P i) :=
        (SetLike.ext_iff.mp Submodule.torsion_int _).mp hmk
      let S : AddCommGroup.torsion G :=
        ⟨-(∑ i, g i • P i), (AddCommGroup.mem_torsion _).mpr htor.neg⟩
      have hg0 := hP.2 g S (add_neg_cancel _)
      exact fun i ↦ congrFun hg0 i
    have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
      intro x _
      induction x using Submodule.Quotient.induction_on with
      | _ Q =>
        obtain ⟨n, S, rfl⟩ := hP.1 Q
        have hS_mem : S.1 ∈ Submodule.torsion ℤ G :=
          (SetLike.ext_iff.mp Submodule.torsion_int S.1).mpr S.2
        have hx_eq : (Submodule.Quotient.mk ((∑ i, n i • P i) + S.1) : QMod) =
            ∑ i, n i • v i := by
          rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr hS_mem, add_zero]
          change mkQ (∑ i, n i • P i) = ∑ i, n i • mkQ (P i)
          simp [map_sum]
        rw [hx_eq]
        exact Submodule.sum_smul_mem _ n fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
    let b' : Module.Basis (Fin (Module.finrank ℤ G)) ℤ QMod := Module.Basis.mk hli hsp
    have hGram := Height.posDef_abelianNeronTateGramMatrix hh b'
    obtain ⟨c_h, C_h, hc_pos, hc_le, hquad⟩ := exists_pos_quadratic_bounds hR_pos hGram
    refine ⟨c_h, C_h, hc_pos, hc_le, fun n S ↦ ?_⟩
    have hb'_eq : b'.equivFun.symm n = (Submodule.Quotient.mk (∑ i, n i • P i) : QMod) := by
      rw [Module.Basis.equivFun_symm_apply]
      change ∑ i, n i • b' i = mkQ (∑ i, n i • P i)
      simp [b', v, map_sum]
    have hdot := Height.abelianNeronTateGramMatrix_dotProduct_mulVec hh b' n n
    rw [hb'_eq, ← hcanon_eq n S] at hdot
    have hv := hquad (fun i ↦ (n i : ℝ))
    rw [hdot] at hv
    exact hv

end MordellWeilQuadratic

/-! ### 3. Exponential Denominator Upper Bound and Rank-Positive Counting Lower Bound -/

section CountingLowerBound

/-- **Exponential denominator upper bound for a given Mordell–Weil free basis**: there exists
`C₀ > 0` such that `(pointDenom E ((∑ i, n i • P i) + S.1) : ℝ) < Real.exp (C₀ * ∑ i, (n i)²)`
whenever `1 ≤ ∑ i, (n i)²`. -/
theorem exists_pointDenom_lt_exp_of_basis (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic]
    {P : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) →
      (E.baseChange ℚ).toAffine.Point}
    (hP : IsMordellWeilFreeBasis E P) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) → ℤ)
        (S : AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point),
        1 ≤ (∑ i, (n i : ℝ) ^ 2) →
        (pointDenom E ((∑ i, n i • P i) + S.1) : ℝ) < Real.exp (C₀ * ∑ i, (n i : ℝ) ^ 2) := by
  obtain ⟨D, hD_nonneg, hD⟩ := exists_two_mul_log_pointDenom_le_canonicalHeight_add E
  obtain ⟨c_h, C_h, hc_pos, hc_le, hQuad⟩ :=
    exists_canonicalHeight_quadratic_bounds_of_basis E hP
  have hCh_pos : 0 < C_h := lt_of_lt_of_le hc_pos hc_le
  refine ⟨(C_h + D + 1) / 2, by positivity, fun n S hn ↦ ?_⟩
  let Q := (∑ i, n i • P i) + S.1
  have hQ_pos : (0 : ℝ) < (pointDenom E Q : ℝ) := Nat.cast_pos.mpr (pointDenom_pos E Q)
  have hlog_lt : Real.log (pointDenom E Q : ℝ) <
      (C_h + D + 1) / 2 * ∑ i, (n i : ℝ) ^ 2 := by
    have h1 := hD Q
    have h2 := (hQuad n S).2
    have hD_mul : D ≤ D * ∑ i, (n i : ℝ) ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hn hD_nonneg
    have hsum_pos : (0 : ℝ) < ∑ i, (n i : ℝ) ^ 2 := lt_of_lt_of_le one_pos hn
    linarith [h1, h2, hD_mul, hsum_pos]
  rw [← Real.exp_log hQ_pos]
  exact Real.exp_lt_exp.mpr hlog_lt

/-- **Existence of a Mordell–Weil free basis with exponential denominator upper bound**. -/
theorem exists_mordellWeil_basis_pointDenom_lt_exp (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic] :
    ∃ (P : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) →
        (E.baseChange ℚ).toAffine.Point) (C₀ : ℝ),
      IsMordellWeilFreeBasis E P ∧ 0 < C₀ ∧
      ∀ (n : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) → ℤ)
        (S : AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point),
        1 ≤ (∑ i, (n i : ℝ) ^ 2) →
        (pointDenom E ((∑ i, n i • P i) + S.1) : ℝ) < Real.exp (C₀ * ∑ i, (n i : ℝ) ^ 2) := by
  obtain ⟨P, hP⟩ := exists_isMordellWeilFreeBasis E
  obtain ⟨C₀, hC₀, hbound⟩ := exists_pointDenom_lt_exp_of_basis E hP
  exact ⟨P, C₀, hP, hC₀, hbound⟩

/-- **Rank-positive point-denominator counting lower bound**: if `1 ≤ Module.finrank ℤ E(ℚ)` and
the sublevel sets `{P | (pointDenom E P : ℝ) ≤ Z}` are finite, then there exists `c > 0` such that
`c * Real.sqrt (Real.log Z) ≤ denomCount E Z` for all `Z ≥ 3`. -/
theorem exists_pos_sqrt_log_le_denomCount_of_rank_pos (E : WeierstrassCurve ℤ)
    [(E.baseChange ℚ).IsElliptic]
    (hR : 1 ≤ Module.finrank ℤ (E.baseChange ℚ).toAffine.Point)
    (hfin : ∀ Z : ℝ, {P : (E.baseChange ℚ).toAffine.Point | (pointDenom E P : ℝ) ≤ Z}.Finite) :
    ∃ c : ℝ, 0 < c ∧ ∀ Z : ℝ, 3 ≤ Z → c * Real.sqrt (Real.log Z) ≤ (denomCount E Z : ℝ) := by
  classical
  obtain ⟨P, C₀, hP, hC₀, hbound⟩ := exists_mordellWeil_basis_pointDenom_lt_exp E
  let c : ℝ := (Real.sqrt C₀)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hC₀)
  refine ⟨c, hc_pos, fun Z hZ ↦ ?_⟩
  have hZ_pos : 0 < Z := by linarith
  have hexp1 : Real.exp 1 < Z := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hZ
  have hlogZ_pos : 0 < Real.log Z := lt_trans one_pos ((Real.lt_log_iff_exp_lt hZ_pos).mpr hexp1)
  let M : ℝ := c * Real.sqrt (Real.log Z)
  have hM_pos : 0 < M := mul_pos hc_pos (Real.sqrt_pos.mpr hlogZ_pos)
  let k : ℕ := ⌊M⌋₊
  let I : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)
  let i₀ : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) := ⟨0, hR⟩
  let φ : ℤ → (E.baseChange ℚ).toAffine.Point := fun m ↦ m • P i₀
  have hφ_inj : Function.Injective φ := by
    intro m₁ m₂ hm
    have hsum : (∑ i, (Pi.single (M := fun _ ↦ ℤ) i₀ m₁) i • P i) =
        ∑ i, (Pi.single (M := fun _ ↦ ℤ) i₀ m₂) i • P i := by
      simpa [φ] using hm
    have hvec := hP.injective_sum_zsmul hsum
    simpa using congrFun hvec i₀
  have hI_mem : ∀ m ∈ I, (pointDenom E (φ m) : ℝ) ≤ Z := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    by_cases hm0 : m = 0
    · subst hm0
      simp only [φ, zero_zsmul, pointDenom_zero, Nat.cast_one]
      linarith
    · let n : Fin (Module.finrank ℤ (E.baseChange ℚ).toAffine.Point) → ℤ :=
        Pi.single (M := fun _ ↦ ℤ) i₀ m
      have hsum_sq : (∑ i, (n i : ℝ) ^ 2) = (m : ℝ) ^ 2 := by
        simp [n, Pi.single_apply]
      have hm_sq_ge : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hm_int : (1 : ℤ) ≤ m ^ 2 := by
          rcases lt_or_gt_of_ne hm0 with hlt | hgt <;> nlinarith
        exact_mod_cast hm_int
      have hpt_eq : (∑ i, n i • P i) +
          (0 : AddCommGroup.torsion (E.baseChange ℚ).toAffine.Point).1 = φ m := by
        simp [n, φ]
      have hlt_exp := hbound n 0 (hsum_sq ▸ hm_sq_ge)
      rw [hpt_eq, hsum_sq] at hlt_exp
      have habs_m : |(m : ℝ)| ≤ M := by
        have hm_real : -(k : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ (k : ℝ) := by
          exact ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
        exact (abs_le.mpr hm_real).trans (Nat.floor_le hM_pos.le)
      have hm_sq_le : C₀ * (m : ℝ) ^ 2 ≤ Real.log Z := by
        have hsq : (m : ℝ) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (m : ℝ)]
          exact sq_le_sq' (by linarith [abs_nonneg (m : ℝ)]) habs_m
        have hM_sq : M ^ 2 = C₀⁻¹ * Real.log Z := by
          simp only [M, c, mul_pow, inv_pow, Real.sq_sqrt hC₀.le, Real.sq_sqrt hlogZ_pos.le]
        have hmul := mul_le_mul_of_nonneg_left (hsq.trans_eq hM_sq) hC₀.le
        rwa [← mul_assoc, mul_inv_cancel₀ hC₀.ne', one_mul] at hmul
      exact hlt_exp.le.trans ((Real.exp_le_exp.mpr hm_sq_le).trans_eq (Real.exp_log hZ_pos))
  have hsub : ((I.image φ : Finset (E.baseChange ℚ).toAffine.Point) :
      Set (E.baseChange ℚ).toAffine.Point) ⊆
      {Q : (E.baseChange ℚ).toAffine.Point | (pointDenom E Q : ℝ) ≤ Z} := by
    intro Q hQ
    rw [Finset.mem_coe, Finset.mem_image] at hQ
    obtain ⟨m, hm, rfl⟩ := hQ
    exact hI_mem m hm
  have hcard_le : 2 * k + 1 ≤ denomCount E Z := by
    have hI_card : I.card = 2 * k + 1 := by
      rw [Int.card_Icc]
      omega
    have himg_card : (I.image φ).card = 2 * k + 1 := by
      rw [Finset.card_image_of_injective I hφ_inj, hI_card]
    rw [denomCount_def, ← himg_card, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (hfin Z)
  have hM_le : M ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    have hk_lt : M < (k : ℝ) + 1 := Nat.lt_floor_add_one M
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast
    linarith [hk_lt, hk_nonneg]
  exact hM_le.trans (by exact_mod_cast hcard_le)

end CountingLowerBound

/-! ### 4. Rank-One Decomposition, Open Prime-Denominator Questions, and Finite Groups -/

section OpenQuestionsAndFiniteRatio

/-- An elliptic curve `E` over `ℚ` has Mordell–Weil rank `1` if and only if `E.toAffine.Point` is
isomorphic to `AddCommGroup.torsion E.toAffine.Point × ℤ`. -/
theorem finrank_eq_one_iff_nonempty_addEquiv_torsion_prod_int (E : WeierstrassCurve ℚ)
    [E.IsElliptic] :
    Module.finrank ℤ E.toAffine.Point = 1 ↔
      Nonempty (E.toAffine.Point ≃+ AddCommGroup.torsion E.toAffine.Point × ℤ) := by
  let G := E.toAffine.Point
  have : AddGroup.FG G := WeierstrassCurve.Affine.fg_point_of_numberField
  have hfinTor : Finite (AddCommGroup.torsion G) := finite_torsion_of_fg G
  have : Module.Finite ℤ (AddCommGroup.torsion G) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  have htor_rk : Module.finrank ℤ (AddCommGroup.torsion G) = 0 :=
    Module.IsTorsion.finrank_eq_zero
      (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite)
  constructor
  · intro hr
    obtain ⟨e⟩ := nonempty_addEquiv_fin_finrank_prod_torsion G
    have hfin1 : (Fin (Module.finrank ℤ G) → ℤ) ≃+ ℤ :=
      (AddEquiv.cast (M := fun n : ℕ ↦ Fin n → ℤ) hr).trans (AddEquiv.funUnique (Fin 1) ℤ)
    exact ⟨(e.trans (hfin1.prodCongr (AddEquiv.refl _))).trans AddEquiv.prodComm⟩
  · rintro ⟨e⟩
    rw [e.toIntLinearEquiv.finrank_eq, finrank_prod_int, htor_rk, Module.finrank_self, zero_add]

/-- **Open question (prime-denominator density in rank `1` with torsion)** (Rydin Myerson, 2023):
for every elliptic curve `E : WeierstrassCurve ℤ` over `ℚ` of Mordell–Weil rank `1`, do there
exist `K_E > 0` and `Z₀ ≥ 3` such that
`primeDenomCount E Z / denomCount E Z ≤ K_E / Real.log (Real.log Z)` for all `Z ≥ Z₀`? -/
@[expose] def RankOneWithTorsionPrimeDenomBoundProp : Prop :=
  ∀ (E : WeierstrassCurve ℤ) [(E.baseChange ℚ).IsElliptic],
    Module.finrank ℤ (E.baseChange ℚ).toAffine.Point = 1 →
      ∃ (K_E Z₀ : ℝ), 0 < K_E ∧ 3 ≤ Z₀ ∧ ∀ Z : ℝ, Z₀ ≤ Z →
        (primeDenomCount E Z : ℝ) / (denomCount E Z : ℝ) ≤ K_E / Real.log (Real.log Z)

/-- Definitional unfolding of
`PaperLib.WeierstrassCurve.RankOneWithTorsionPrimeDenomBoundProp`. -/
theorem rankOneWithTorsionPrimeDenomBoundProp_def :
    RankOneWithTorsionPrimeDenomBoundProp =
      ∀ (E : WeierstrassCurve ℤ) [(E.baseChange ℚ).IsElliptic],
        Module.finrank ℤ (E.baseChange ℚ).toAffine.Point = 1 →
          ∃ (K_E Z₀ : ℝ), 0 < K_E ∧ 3 ≤ Z₀ ∧ ∀ Z : ℝ, Z₀ ≤ Z →
            (primeDenomCount E Z : ℝ) / (denomCount E Z : ℝ) ≤ K_E / Real.log (Real.log Z) :=
  rfl

/-- Logical unfolding of `PaperLib.WeierstrassCurve.RankOneWithTorsionPrimeDenomBoundProp`. -/
theorem rankOneWithTorsionPrimeDenomBoundProp_iff :
    RankOneWithTorsionPrimeDenomBoundProp ↔
      ∀ (E : WeierstrassCurve ℤ) [(E.baseChange ℚ).IsElliptic],
        Module.finrank ℤ (E.baseChange ℚ).toAffine.Point = 1 →
          ∃ (K_E Z₀ : ℝ), 0 < K_E ∧ 3 ≤ Z₀ ∧ ∀ Z : ℝ, Z₀ ≤ Z →
            (primeDenomCount E Z : ℝ) / (denomCount E Z : ℝ) ≤ K_E / Real.log (Real.log Z) :=
  Iff.rfl

/-- **Open question (sub-`(\log \log Z)^{-1}` prime-denominator density)** (Rydin Myerson, 2023):
for every elliptic curve `E : WeierstrassCurve ℤ` over `ℚ` admitting infinitely many rational
points of prime denominator, does
`primeDenomCount E Z / (denomCount E Z / log (log Z)) → 0` as `Z → ∞`? -/
@[expose] def SubLogLogPrimeDenomDensityProp : Prop :=
  ∀ (E : WeierstrassCurve ℤ) [(E.baseChange ℚ).IsElliptic],
    Set.Infinite {P : (E.baseChange ℚ).toAffine.Point | Nat.Prime (pointDenom E P)} →
      Filter.Tendsto
        (fun Z : ℝ ↦
          (primeDenomCount E Z : ℝ) / ((denomCount E Z : ℝ) / Real.log (Real.log Z)))
        Filter.atTop (nhds 0)

/-- Definitional unfolding of `PaperLib.WeierstrassCurve.SubLogLogPrimeDenomDensityProp`. -/
theorem subLogLogPrimeDenomDensityProp_def :
    SubLogLogPrimeDenomDensityProp =
      ∀ (E : WeierstrassCurve ℤ) [(E.baseChange ℚ).IsElliptic],
        Set.Infinite {P : (E.baseChange ℚ).toAffine.Point | Nat.Prime (pointDenom E P)} →
          Filter.Tendsto
            (fun Z : ℝ ↦
              (primeDenomCount E Z : ℝ) / ((denomCount E Z : ℝ) / Real.log (Real.log Z)))
            Filter.atTop (nhds 0) :=
  rfl

/-- Logical unfolding of `PaperLib.WeierstrassCurve.SubLogLogPrimeDenomDensityProp`. -/
theorem subLogLogPrimeDenomDensityProp_iff :
    SubLogLogPrimeDenomDensityProp ↔
      ∀ (E : WeierstrassCurve ℤ) [(E.baseChange ℚ).IsElliptic],
        Set.Infinite {P : (E.baseChange ℚ).toAffine.Point | Nat.Prime (pointDenom E P)} →
          Filter.Tendsto
            (fun Z : ℝ ↦
              (primeDenomCount E Z : ℝ) / ((denomCount E Z : ℝ) / Real.log (Real.log Z)))
            Filter.atTop (nhds 0) :=
  Iff.rfl

/-- When the rational point group `(E.baseChange ℚ).toAffine.Point` is finite, the set of rational
points with prime denominator is finite. -/
theorem finite_primeDenom_set_of_finite (E : WeierstrassCurve ℤ)
    (hfin : {_P : (E.baseChange ℚ).toAffine.Point | True}.Finite) :
    {P : (E.baseChange ℚ).toAffine.Point | Nat.Prime (pointDenom E P)}.Finite :=
  hfin.subset fun _ _ ↦ trivial

/-- **Divergence of the `log log Z`-rescaled prime-denominator ratio for finite Mordell–Weil
groups**: when `(E.baseChange ℚ).toAffine.Point` is finite and contains at least one point `P₀` of
prime denominator, `primeDenomCount E Z / (denomCount E Z / log (log Z)) → +∞` as `Z → +∞`. -/
theorem tendsto_primeDenom_ratio_mul_log_log_atTop_of_finite (E : WeierstrassCurve ℤ)
    (hfin : {_P : (E.baseChange ℚ).toAffine.Point | True}.Finite)
    {P₀ : (E.baseChange ℚ).toAffine.Point} (hP₀ : Nat.Prime (pointDenom E P₀)) :
    Filter.Tendsto
      (fun Z : ℝ ↦
        (primeDenomCount E Z : ℝ) / ((denomCount E Z : ℝ) / Real.log (Real.log Z)))
      Filter.atTop Filter.atTop := by
  classical
  let G := (E.baseChange ℚ).toAffine.Point
  let T : Finset G := hfin.toFinset
  let dens : Finset ℕ := T.image (pointDenom E)
  have hdens : dens.Nonempty :=
    ⟨pointDenom E 0, Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr trivial)⟩
  let M_max : ℕ := dens.max' hdens
  let M : ℕ := {_P : G | True}.ncard
  let k : ℕ := {P : G | Nat.Prime (pointDenom E P)}.ncard
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr ⟨0, trivial⟩)
  have hfin_prime : {P : G | Nat.Prime (pointDenom E P)}.Finite :=
    finite_primeDenom_set_of_finite E hfin
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hfin_prime).mpr ⟨P₀, hP₀⟩)
  have hlim : Filter.Tendsto (fun Z : ℝ ↦ ((k : ℝ) / (M : ℝ)) * Real.log (Real.log Z))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos hk_pos hM_pos)
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨max (M_max : ℝ) (Real.exp 3), fun Z hZ ↦ ?_⟩)
  have hle_max : (M_max : ℝ) ≤ Z := (le_max_left _ _).trans hZ
  have hexp3 : Real.exp 3 ≤ Z := (le_max_right _ _).trans hZ
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.exp_pos 3) hexp3
  have hlog_ge3 : 3 ≤ Real.log Z := (Real.le_log_iff_exp_le hZ_pos).mpr hexp3
  have hlog_pos : 0 < Real.log Z := by linarith
  have hloglog_gt1 : 1 < Real.log (Real.log Z) :=
    (Real.lt_log_iff_exp_lt hlog_pos).mpr
      (lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hlog_ge3)
  have hloglog_pos : 0 < Real.log (Real.log Z) := by linarith
  have hall_le : ∀ P : G, (pointDenom E P : ℝ) ≤ Z := fun P ↦ by
    have hP_le : pointDenom E P ≤ M_max :=
      Finset.le_max' dens (pointDenom E P)
        (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr trivial))
    exact (Nat.cast_le.mpr hP_le).trans hle_max
  have hdenom_eq : denomCount E Z = M := by
    rw [denomCount_def]
    congr 1
    ext P
    simp [hall_le P]
  have hprime_eq : primeDenomCount E Z = k := by
    rw [primeDenomCount_def]
    congr 1
    ext P
    dsimp only [G]
    simp [hall_le P]
  dsimp only
  rw [hdenom_eq, hprime_eq]
  field_simp [hM_pos.ne', hloglog_pos.ne']

end OpenQuestionsAndFiniteRatio

end PaperLib.WeierstrassCurve

end
