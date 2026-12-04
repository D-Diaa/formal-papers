module

public import PaperLib.Geometry.Lie.CartanConnection.Basic
public import PaperLib.Geometry.Manifold.CartanCalculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Cartan Torsion and Curvature, Bianchi Identities, Palatini Linearization, and Dynamic Calculus

On a smooth manifold `M` modeled on a real normed space `E` via a model with corners `I`, this
module develops Cartan's first and second structure equations, the curvature operator `D²` laws and
First and Second Bianchi Identities, Palatini quadratic perturbation and directional derivative
formulas, covariant Lie derivatives and Cartan homotopy identities, and time-space exterior
derivative commutation together with the Dynamic Bianchi Identities:

1. **Cartan torsion and curvature two-forms, flatness, and compatibility**:
   `torsion` (`T = D_ω e`), `curvature` (`Ω = dω + ω ∧ₘ ω`), preservation of skew-symmetry
   (`IsSkewForm.curvature`), two-dimensional scalar and three-dimensional axial reductions
   (`curvature_finTwoSkewFormEquiv`, `torsion_finTwoSkewFormEquiv`,
   `curvature_finThreeAxialFormEquiv`), and the predicates `IsTorsionFree`, `IsFlat`, and
   `IsCompatible`.
2. **Curvature operator `D²` identities and First and Second Bianchi Identities**:
   `extCovDeriv_extCovDeriv`, `dualExtCovDeriv_dualExtCovDeriv`, and
   `endExtCovDeriv_endExtCovDeriv` across arbitrary form degrees (with cast-free low-degree
   specializations), together with `first_bianchi` (`D_ω T = Ω ∧ᵥ e`) and `second_bianchi`
   (`D^End_ω Ω = 0`).
3. **Palatini quadratic perturbation and linearization formulas**:
   exact quadratic expansions `torsion_add_smul` and `curvature_add_smul` in a real perturbation
   parameter `τ : ℝ`, and pointwise `HasDerivAt` linearization theorems
   `hasDerivAt_torsion_apply` and `hasDerivAt_curvature_apply`.
4. **Covariant Lie derivatives and Cartan homotopy identities**:
   `covLieDeriv`, `dualCovLieDeriv`, and `endCovLieDeriv`, comparison with `SmoothForm.lieDeriv`,
   the connection Lie-derivative formula
   `lieDeriv_connection_eq_interior_curvature_add_endExtCovDeriv`, localized `C^∞(M, ℝ)`-rescaling
   laws, and covariant Cartan homotopy identities on torsion and curvature.
5. **Jointly smooth time-dependent forms and Dynamic Bianchi Identities**:
   `IsJointlySmoothForm`, `smoothTimeDeriv`, time-space Schwarz commutation
   `mextDerivₗ_smoothTimeDeriv` on boundaryless manifolds, time Leibniz rule for wedges, and
   `dynamic_first_bianchi` and `dynamic_second_bianchi`.

## Main declarations

- `PaperLib.CartanConnection.torsion`, `PaperLib.CartanConnection.curvature`,
  `PaperLib.CartanConnection.IsSkewForm.curvature`,
  `PaperLib.CartanConnection.curvature_finTwoSkewFormEquiv`,
  `PaperLib.CartanConnection.torsion_finTwoSkewFormEquiv`,
  `PaperLib.CartanConnection.curvature_finThreeAxialFormEquiv`,
  `PaperLib.CartanConnection.IsTorsionFree`, `PaperLib.CartanConnection.IsFlat`,
  `PaperLib.CartanConnection.IsCompatible`.
- `PaperLib.CartanConnection.extCovDeriv_extCovDeriv`,
  `PaperLib.CartanConnection.dualExtCovDeriv_dualExtCovDeriv`,
  `PaperLib.CartanConnection.endExtCovDeriv_endExtCovDeriv`,
  `PaperLib.CartanConnection.first_bianchi`, `PaperLib.CartanConnection.second_bianchi`.
- `PaperLib.CartanConnection.torsion_add_smul`, `PaperLib.CartanConnection.curvature_add_smul`,
  `PaperLib.CartanConnection.hasDerivAt_torsion_apply`,
  `PaperLib.CartanConnection.hasDerivAt_curvature_apply`.
- `PaperLib.CartanConnection.covLieDeriv`, `PaperLib.CartanConnection.dualCovLieDeriv`,
  `PaperLib.CartanConnection.endCovLieDeriv`,
  `PaperLib.CartanConnection.covLieDeriv_eq_lieDeriv_add`,
  `PaperLib.CartanConnection.covLieDeriv_one_eq_lieDeriv_add`,
  `PaperLib.CartanConnection.lieDeriv_connection_eq_interior_curvature_add_endExtCovDeriv`,
  `PaperLib.CartanConnection.covLieDeriv_smul_coframe`,
  `PaperLib.CartanConnection.lieDeriv_smul_connection`,
  `PaperLib.CartanConnection.extCovDeriv_interior_torsion`,
  `PaperLib.CartanConnection.endExtCovDeriv_interior_curvature`.
- `PaperLib.CartanConnection.IsJointlySmoothForm`, `PaperLib.CartanConnection.smoothTimeDeriv`,
  `PaperLib.CartanConnection.hasDerivAt_smoothTimeDeriv`,
  `PaperLib.CartanConnection.smoothTimeDeriv_wedge`,
  `PaperLib.CartanConnection.mextDerivₗ_smoothTimeDeriv`,
  `PaperLib.CartanConnection.dynamic_first_bianchi`,
  `PaperLib.CartanConnection.dynamic_second_bianchi`.

## References

- R. W. Sharpe, *Differential Geometry: Cartan's Generalization of Klein's Erlangen Program*,
  Springer-Verlag, New York (2000).
- A. Čap and J. Slovák, *Parabolic Geometries I*, American Mathematical Society (2009),
  doi:10.1090/surv/154.
- S. Kobayashi, *Transformation Groups in Differential Geometry*, Springer-Verlag, Berlin (1972),
  doi:10.1007/978-3-642-61981-6.
-/

public section

open Bundle Filter Set TauCeti
open scoped Manifold Matrix Topology

namespace PaperLib.CartanConnection

/-! ### Cartan torsion and curvature two-forms, flatness, and compatibility -/

section TorsionAndCurvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {ι : Type*} [Fintype ι]

private lemma cast_self_eq {n : ℕ} (h : n = n) (φ : SmoothForm I M ℝ n) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h φ = φ := by
  have hr : h = rfl := Subsingleton.elim h rfl
  rw [hr]; rfl

private lemma mextDerivₗ_mextDerivₗ_eq_zero {p : ℕ} (φ : SmoothForm I M ℝ p) :
    mextDerivₗ I (p + 1) (mextDerivₗ I p φ) = 0 :=
  LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I p) φ

/-- Cartan's torsion two-form `T(e, ω) = D_ω e` of a moving coframe `e` and matrix connection
one-form `ω`, with components `T i = d(e i) + (ω ∧ᵥ e) i`. -/
noncomputable def torsion (e : ι → SmoothForm I M ℝ 1)
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) : ι → SmoothForm I M ℝ 2 :=
  extCovDeriv ω e
/-- Defining equation `torsion e ω = extCovDeriv ω e`. -/
theorem torsion_def (e : ι → SmoothForm I M ℝ 1) (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    torsion e ω = extCovDeriv ω e := by rfl
@[simp, grind =] theorem torsion_apply (e : ι → SmoothForm I M ℝ 1)
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) (i : ι) :
    torsion e ω i = mextDerivₗ I 1 (e i) + matVecWedge ω e i := extCovDeriv_one_apply ω e i
@[simp, grind =] theorem torsion_zero_left (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    torsion (0 : ι → SmoothForm I M ℝ 1) ω = 0 := extCovDeriv_zero ω
@[simp, grind =] theorem torsion_zero_right (e : ι → SmoothForm I M ℝ 1) :
    torsion e (0 : Matrix ι ι (SmoothForm I M ℝ 1)) = fun i ↦ mextDerivₗ I 1 (e i) :=
  extCovDeriv_zero_conn e
@[simp, grind =] theorem torsion_add_left (e₁ e₂ : ι → SmoothForm I M ℝ 1)
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    torsion (e₁ + e₂) ω = torsion e₁ ω + torsion e₂ ω := extCovDeriv_add ω e₁ e₂
@[simp, grind =] theorem torsion_neg_left (e : ι → SmoothForm I M ℝ 1)
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) : torsion (-e) ω = -torsion e ω := extCovDeriv_neg ω e
@[simp, grind =] theorem torsion_sub_left (e₁ e₂ : ι → SmoothForm I M ℝ 1)
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    torsion (e₁ - e₂) ω = torsion e₁ ω - torsion e₂ ω := extCovDeriv_sub ω e₁ e₂
@[simp, grind =] theorem torsion_smul_left (c : ℝ) (e : ι → SmoothForm I M ℝ 1)
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    torsion (c • e) ω = c • torsion e ω := extCovDeriv_smul c ω e
/-- Affine shift `T(e, ω + η) = T(e, ω) + η ∧ᵥ e` of `torsion` in the connection argument. -/
theorem torsion_add_right (e : ι → SmoothForm I M ℝ 1) (ω η : Matrix ι ι (SmoothForm I M ℝ 1)) :
    torsion e (ω + η) = torsion e ω + matVecWedge η e :=
  funext fun i ↦ by rw [torsion_def, extCovDeriv_add_conn, cast_self_eq, torsion_def, Pi.add_apply]
/-- Cartan's curvature two-form `Ω(ω)` of a matrix connection one-form `ω`, with entries
`Ω(ω) i j = d(ω i j) + (ω ∧ₘ ω) i j`. -/
noncomputable def curvature (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    Matrix ι ι (SmoothForm I M ℝ 2) :=
  Matrix.of fun i j ↦ mextDerivₗ I 1 (ω i j) + matWedge ω ω i j
/-- Defining equation for `curvature`. -/
theorem curvature_def (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    curvature ω = Matrix.of fun i j ↦ mextDerivₗ I 1 (ω i j) + matWedge ω ω i j := by rfl
@[simp, grind =] theorem curvature_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1)) (i j : ι) :
    curvature ω i j = mextDerivₗ I 1 (ω i j) + matWedge ω ω i j := by rfl
@[simp, grind =] theorem curvature_zero :
    curvature (0 : Matrix ι ι (SmoothForm I M ℝ 1)) = 0 := Matrix.ext fun _ _ ↦ by simp

/-- Skew-symmetry preservation for Cartan curvature: if `ω` is skew-symmetric (`𝔰𝔬(ι)`-valued),
then `curvature ω` is skew-symmetric (`Ω(ω)ᵀ = -Ω(ω)`). -/
theorem IsSkewForm.curvature {ω : Matrix ι ι (SmoothForm I M ℝ 1)} (hω : IsSkewForm ω) :
    IsSkewForm (PaperLib.CartanConnection.curvature ω) := by
  rw [isSkewForm_iff] at hω ⊢
  intro i j; rw [curvature_apply, curvature_apply, hω i j, map_neg]
  have hw : matWedge ω ω j i = -matWedge ω ω i j := by
    rw [matWedge_apply, matWedge_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hω k j, hω i k, LinearMap.map_neg₂, map_neg, neg_neg, wedge_one_comm]
  rw [hw]; abel

omit [Fintype ι] in
/-- Two-dimensional abelian curvature reduction: under `finTwoSkewFormEquiv`, the `2 × 2` skew
curvature of `finTwoSkewFormEquiv ω` equals `finTwoSkewFormEquiv (dω)` since `ω ∧ₘ ω = 0`. -/
@[grind =] theorem curvature_finTwoSkewFormEquiv (ω : SmoothForm I M ℝ 1) :
    curvature (finTwoSkewFormEquiv ω).1 = (finTwoSkewFormEquiv (mextDerivₗ I 1 ω)).1 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [curvature_apply, matWedge_finTwoSkewFormEquiv_self_one, Matrix.zero_apply, add_zero]
  fin_cases i <;> fin_cases j <;> simp

omit [Fintype ι] in
/-- Two-dimensional coframe torsion formula under `finTwoSkewFormEquiv`. -/
@[grind =] theorem torsion_finTwoSkewFormEquiv (e : Fin 2 → SmoothForm I M ℝ 1)
    (ω : SmoothForm I M ℝ 1) :
    torsion e (finTwoSkewFormEquiv ω).1 =
      ![mextDerivₗ I 1 (e 0) + SmoothForm.wedge ω (e 1),
        mextDerivₗ I 1 (e 1) - SmoothForm.wedge ω (e 0)] := by
  funext i; rw [torsion_apply, matVecWedge_finTwoSkewFormEquiv_apply]
  fin_cases i <;> simp [sub_eq_add_neg]

omit [Fintype ι] in
/-- Three-dimensional axial curvature reduction: for `w : Fin 3 → SmoothForm I M ℝ 1`, the
curvature of `finThreeAxialFormEquiv w` corresponds to `dw + (1 / 2) • (ŵ ∧ᵥ w)`. -/
theorem curvature_finThreeAxialFormEquiv (w : Fin 3 → SmoothForm I M ℝ 1) :
    curvature (finThreeAxialFormEquiv w).1 =
      (finThreeAxialFormEquiv (fun i ↦ mextDerivₗ I 1 (w i) +
        (1 / 2 : ℝ) • matVecWedge (finThreeAxialFormEquiv w).1 w i)).1 := by
  have hskew : IsSkewForm (curvature (finThreeAxialFormEquiv w).1) :=
    (mem_skewFormSubmodule.mp (finThreeAxialFormEquiv w).2).curvature
  have hhalf (a b : SmoothForm I M ℝ 1) :
      (1 / 2 : ℝ) • (SmoothForm.wedge a b - SmoothForm.wedge b a) = SmoothForm.wedge a b := by
    rw [wedge_one_comm b a, sub_neg_eq_add, ← two_smul ℝ (SmoothForm.wedge a b), smul_smul]
    norm_num
  let L : skewFormSubmodule I M (Fin 3) 2 :=
    ⟨curvature (finThreeAxialFormEquiv w).1, mem_skewFormSubmodule.mpr hskew⟩
  have hLR : L = finThreeAxialFormEquiv (fun i ↦ mextDerivₗ I 1 (w i) +
      (1 / 2 : ℝ) • matVecWedge (finThreeAxialFormEquiv w).1 w i) := by
    refine finThreeAxialFormEquiv.symm.injective ?_
    rw [finThreeAxialFormEquiv.symm_apply_apply, finThreeAxialFormEquiv_symm_apply]
    funext i; fin_cases i
    · change curvature (finThreeAxialFormEquiv w).1 1 2 =
        mextDerivₗ I 1 (w 0) + (1 / 2 : ℝ) • matVecWedge (finThreeAxialFormEquiv w).1 w 0
      rw [curvature_apply, matWedge_apply, matVecWedge_apply, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [finThreeAxialFormEquiv_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, map_neg, LinearMap.neg_apply, map_zero,
        LinearMap.zero_apply, zero_add, add_zero, ← sub_eq_add_neg, hhalf (w 2) (w 1)]; abel
    · change curvature (finThreeAxialFormEquiv w).1 2 0 =
        mextDerivₗ I 1 (w 1) + (1 / 2 : ℝ) • matVecWedge (finThreeAxialFormEquiv w).1 w 1
      rw [curvature_apply, matWedge_apply, matVecWedge_apply, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [finThreeAxialFormEquiv_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, map_neg, LinearMap.neg_apply, neg_neg, map_zero,
        LinearMap.zero_apply, zero_add, add_zero]
      rw [add_comm (-SmoothForm.wedge (w 2) (w 0)), ← sub_eq_add_neg, hhalf (w 0) (w 2)]
    · change curvature (finThreeAxialFormEquiv w).1 0 1 =
        mextDerivₗ I 1 (w 2) + (1 / 2 : ℝ) • matVecWedge (finThreeAxialFormEquiv w).1 w 2
      rw [curvature_apply, matWedge_apply, matVecWedge_apply, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [finThreeAxialFormEquiv_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, map_neg, LinearMap.neg_apply, map_zero,
        LinearMap.zero_apply, add_zero, ← sub_eq_add_neg, hhalf (w 1) (w 0)]; abel
  exact congr_arg Subtype.val hLR

/-- A coframe-connection pair `(e, ω)` is torsion-free when `torsion e ω = 0`. -/
def IsTorsionFree (e : ι → SmoothForm I M ℝ 1) (ω : Matrix ι ι (SmoothForm I M ℝ 1)) : Prop :=
  torsion e ω = 0
@[simp, grind =] theorem isTorsionFree_iff {e : ι → SmoothForm I M ℝ 1}
    {ω : Matrix ι ι (SmoothForm I M ℝ 1)} : IsTorsionFree e ω ↔ torsion e ω = 0 := Iff.rfl

/-- A matrix connection one-form `ω` is flat when `curvature ω = 0`. -/
def IsFlat (ω : Matrix ι ι (SmoothForm I M ℝ 1)) : Prop := curvature ω = 0
@[simp, grind =] theorem isFlat_iff {ω : Matrix ι ι (SmoothForm I M ℝ 1)} :
    IsFlat ω ↔ curvature ω = 0 := Iff.rfl
theorem isFlat_zero : IsFlat (0 : Matrix ι ι (SmoothForm I M ℝ 1)) := by simp

/-- A moving coframe `e` and matrix connection one-form `ω` are Cartan-compatible when both the
torsion `T(e, ω)` and curvature `Ω(ω)` vanish identically on `M`. -/
def IsCompatible (e : ι → SmoothForm I M ℝ 1) (ω : Matrix ι ι (SmoothForm I M ℝ 1)) : Prop :=
  torsion e ω = 0 ∧ curvature ω = 0
@[simp, grind =] theorem isCompatible_iff {e : ι → SmoothForm I M ℝ 1}
    {ω : Matrix ι ι (SmoothForm I M ℝ 1)} :
    IsCompatible e ω ↔ torsion e ω = 0 ∧ curvature ω = 0 := Iff.rfl

/-- `IsCompatible e ω` is equivalent to `IsTorsionFree e ω ∧ IsFlat ω`. -/
theorem isCompatible_iff_isTorsionFree_and_isFlat {e : ι → SmoothForm I M ℝ 1}
    {ω : Matrix ι ι (SmoothForm I M ℝ 1)} :
    IsCompatible e ω ↔ IsTorsionFree e ω ∧ IsFlat ω := Iff.rfl

end TorsionAndCurvature

/-! ### Curvature operator `D²` identities and First and Second Bianchi Identities -/

section BianchiIdentities
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {ι : Type*} [Fintype ι]

private lemma mextDerivₗ_matVecWedge_one {p : ℕ} (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (α : ι → SmoothForm I M ℝ p) (i : ι) :
    mextDerivₗ I (1 + p) (matVecWedge ω α i) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 2 + p = 1 + p + 1 by omega) (matVecWedge (ω.map (mextDerivₗ I 1)) α i) -
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 1 + (p + 1) = 1 + p + 1 by omega)
        (matVecWedge ω (fun k ↦ mextDerivₗ I p (α k)) i) := by
  rw [matVecWedge_apply, map_sum, matVecWedge_apply, matVecWedge_apply, map_sum, map_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [SmoothForm.mextDerivₗ_wedge (ω i k) (α k), pow_one, neg_one_smul, sub_eq_add_neg,
    Matrix.map_apply]

/-- **Vector curvature operator identity**: for any smooth vector-valued `p`-form `α`,
`(D_ω (D_ω α)) i = cast ((curvature ω ∧ᵥ α) i)`. -/
theorem extCovDeriv_extCovDeriv {p : ℕ} (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (α : ι → SmoothForm I M ℝ p) (i : ι) :
    extCovDeriv ω (extCovDeriv ω α) i =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 2 + p = p + 1 + 1 by omega) (matVecWedge (curvature ω) α i) := by
  let c {a b : ℕ} (h : a = b) := LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h
  rw [extCovDeriv_def, extCovDeriv_def]; dsimp only
  rw [map_add, mextDerivₗ_mextDerivₗ_eq_zero, zero_add,
    SmoothForm.mextDerivₗ_cast (Nat.add_comm 1 p), mextDerivₗ_matVecWedge_one,
    map_sub, SmoothForm.cast_cast, SmoothForm.cast_cast]
  have h2 : matVecWedge ω (fun k ↦ mextDerivₗ I p (α k) +
      c (Nat.add_comm 1 p) (matVecWedge ω α k)) i =
      matVecWedge ω (fun k ↦ mextDerivₗ I p (α k)) i +
        c (show 2 + p = 1 + (p + 1) by omega) (matVecWedge (matWedge ω ω) α i) := by
    change matVecWedge ω ((fun k ↦ mextDerivₗ I p (α k)) +
      fun k ↦ c (Nat.add_comm 1 p) (matVecWedge ω α k)) i = _
    rw [matVecWedge_add_right, Pi.add_apply]; congr 1
    have hsum : matVecWedge ω (fun r ↦ c (Nat.add_comm 1 p) (matVecWedge ω α r)) i =
        c (show 1 + (1 + p) = 1 + (p + 1) by omega) (matVecWedge ω (matVecWedge ω α) i) := by
      rw [matVecWedge_apply, matVecWedge_apply, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦
        wedge_cast_right (Nat.add_comm 1 p) (show 1 + (1 + p) = 1 + (p + 1) by omega) _ _
    rw [hsum, congr_fun (matWedge_matVecWedge ω ω α) i, SmoothForm.cast_cast]
  have hcurv : curvature ω = ω.map (mextDerivₗ I 1) + matWedge ω ω := Matrix.ext fun _ _ ↦ rfl
  rw [h2, map_add, SmoothForm.cast_cast, hcurv, matVecWedge_add_left, Pi.add_apply, map_add]
  abel

/-- Cast-free vector curvature operator identity in degree `0`:
`D_ω (D_ω α) = curvature ω ∧ᵥ α`. -/
theorem extCovDeriv_extCovDeriv_zero (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (α : ι → SmoothForm I M ℝ 0) :
    extCovDeriv ω (extCovDeriv ω α) = matVecWedge (curvature ω) α :=
  funext fun i ↦ (extCovDeriv_extCovDeriv ω α i).trans (cast_self_eq _ _)

/-- Cast-free vector curvature operator identity in degree `1`:
`D_ω (D_ω α) = curvature ω ∧ᵥ α`. -/
theorem extCovDeriv_extCovDeriv_one (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (α : ι → SmoothForm I M ℝ 1) :
    extCovDeriv ω (extCovDeriv ω α) = matVecWedge (curvature ω) α :=
  funext fun i ↦ (extCovDeriv_extCovDeriv ω α i).trans (cast_self_eq _ _)

/-- **Dual covector curvature operator identity**: for any smooth covector-valued `p`-form `β`,
`D*_ω (D*_ω β) = -(β ᵥ∧ curvature ω)`. -/
theorem dualExtCovDeriv_dualExtCovDeriv {p : ℕ} (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (β : ι → SmoothForm I M ℝ p) :
    dualExtCovDeriv ω (dualExtCovDeriv ω β) = -vecMatWedge β (curvature ω) := by
  funext i; rw [dualExtCovDeriv_eq_sub_vecMatWedge, dualExtCovDeriv_eq_sub_vecMatWedge]; dsimp only
  have hd : mextDerivₗ I (p + 1) (vecMatWedge β ω i) =
      vecMatWedge (fun k ↦ mextDerivₗ I p (β k)) ω i +
        (-1 : ℝ) ^ p • vecMatWedge β (ω.map (mextDerivₗ I 1)) i := by
    rw [vecMatWedge_apply, map_sum, vecMatWedge_apply, vecMatWedge_apply, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SmoothForm.mextDerivₗ_wedge (β k) (ω k i), cast_self_eq, cast_self_eq, Matrix.map_apply]
  have hv : vecMatWedge (fun k ↦ mextDerivₗ I p (β k) - (-1 : ℝ) ^ p • vecMatWedge β ω k) ω i =
      vecMatWedge (fun k ↦ mextDerivₗ I p (β k)) ω i -
        (-1 : ℝ) ^ p • vecMatWedge β (matWedge ω ω) i := by
    change vecMatWedge ((fun k ↦ mextDerivₗ I p (β k)) - (-1 : ℝ) ^ p • vecMatWedge β ω) ω i = _
    rw [vecMatWedge_sub_left, vecMatWedge_smul_left, Pi.sub_apply, Pi.smul_apply,
      congr_fun (vecMatWedge_matWedge β ω ω) i, cast_self_eq]
  have hcurv : curvature ω = ω.map (mextDerivₗ I 1) + matWedge ω ω := Matrix.ext fun _ _ ↦ rfl
  have hsq : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
  rw [map_sub, map_smul, mextDerivₗ_mextDerivₗ_eq_zero, zero_sub, hd, hv, pow_succ, mul_neg_one,
    neg_smul, sub_neg_eq_add, smul_add, smul_sub, smul_smul, smul_smul, hsq, one_smul, one_smul,
    Pi.neg_apply, hcurv, vecMatWedge_add_right, Pi.add_apply]
  abel

private lemma matWedge_cast_left_apply {a a' b : ℕ} (ha : a = a') (hab : a + b = a' + b)
    (M₁ : Matrix ι ι (SmoothForm I M ℝ a)) (M₂ : Matrix ι ι (SmoothForm I M ℝ b)) (i j : ι) :
    matWedge (M₁.map (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) ha))
      M₂ i j =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hab
        (matWedge M₁ M₂ i j) := by
  subst ha
  have hm : M₁.map (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) rfl) = M₁ :=
    Matrix.ext fun r s ↦ cast_self_eq rfl (M₁ r s)
  rw [hm, cast_self_eq hab]

private lemma matWedge_cast_right_apply {a b b' : ℕ} (hb : b = b') (hab : a + b = a + b')
    (M₁ : Matrix ι ι (SmoothForm I M ℝ a)) (M₂ : Matrix ι ι (SmoothForm I M ℝ b)) (i j : ι) :
    matWedge M₁ (M₂.map (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hb))
      i j =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hab
        (matWedge M₁ M₂ i j) := by
  subst hb
  have hm : M₂.map (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) rfl) = M₂ :=
    Matrix.ext fun r s ↦ cast_self_eq rfl (M₂ r s)
  rw [hm, cast_self_eq hab]

private lemma mextDerivₗ_endExtCovDeriv_apply {p : ℕ} (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ p)) (i j : ι) :
    mextDerivₗ I (p + 1) (endExtCovDeriv ω A i j) =
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 2 + p = p + 1 + 1 by omega)
        (matWedge (ω.map (mextDerivₗ I (M := M) (F := ℝ) 1)) A i j) -
       LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm 1 (p + 1))
        (matWedge ω (A.map (mextDerivₗ I (M := M) (F := ℝ) p)) i j)) -
      (-1 : ℝ) ^ p • (matWedge (A.map (mextDerivₗ I (M := M) (F := ℝ) p)) ω i j +
        (-1 : ℝ) ^ p • matWedge A (ω.map (mextDerivₗ I (M := M) (F := ℝ) 1)) i j) := by
  have hd_inner : mextDerivₗ I (1 + p) (matWedge ω A i j) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 2 + p = 1 + p + 1 by omega)
        (matWedge (ω.map (mextDerivₗ I (M := M) (F := ℝ) 1)) A i j) -
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 1 + (p + 1) = 1 + p + 1 by omega)
        (matWedge ω (A.map (mextDerivₗ I (M := M) (F := ℝ) p)) i j) := by
    rw [matWedge_apply, map_sum, matWedge_apply, matWedge_apply, map_sum, map_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SmoothForm.mextDerivₗ_wedge (ω i k) (A k j), pow_one, neg_one_smul, sub_eq_add_neg,
      Matrix.map_apply, Matrix.map_apply]
  have hd_left : mextDerivₗ I (p + 1)
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
        (matWedge ω A i j)) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 2 + p = p + 1 + 1 by omega)
        (matWedge (ω.map (mextDerivₗ I (M := M) (F := ℝ) 1)) A i j) -
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm 1 (p + 1))
        (matWedge ω (A.map (mextDerivₗ I (M := M) (F := ℝ) p)) i j) := by
    rw [SmoothForm.mextDerivₗ_cast (Nat.add_comm 1 p), hd_inner, map_sub,
      SmoothForm.cast_cast, SmoothForm.cast_cast]
  have hd_right : mextDerivₗ I (p + 1) (matWedge A ω i j) =
      matWedge (A.map (mextDerivₗ I (M := M) (F := ℝ) p)) ω i j +
        (-1 : ℝ) ^ p • matWedge A (ω.map (mextDerivₗ I (M := M) (F := ℝ) 1)) i j := by
    rw [matWedge_apply, map_sum, matWedge_apply, matWedge_apply, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SmoothForm.mextDerivₗ_wedge (A i k) (ω k j), cast_self_eq, cast_self_eq,
      Matrix.map_apply, Matrix.map_apply]
  have hinner : endExtCovDeriv ω A i j =
      mextDerivₗ I p (A i j) +
        LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.add_comm 1 p)
          (matWedge ω A i j) - (-1 : ℝ) ^ p • matWedge A ω i j := by
    rw [endExtCovDeriv_eq_add_matWedge_sub, Matrix.sub_apply, Matrix.add_apply,
      Matrix.map_apply, Matrix.map_apply, Matrix.smul_apply]
  rw [hinner, map_sub, map_add, map_smul, mextDerivₗ_mextDerivₗ_eq_zero, zero_add, hd_left,
    hd_right]

private lemma matWedge_endExtCovDeriv_left {p : ℕ} (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ p)) (i j : ι) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
      (Nat.add_comm 1 (p + 1)) (matWedge ω (endExtCovDeriv ω A) i j) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm 1 (p + 1)) (matWedge ω (A.map (mextDerivₗ I (M := M) (F := ℝ) p)) i j) +
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 2 + p = p + 1 + 1 by omega) (matWedge (matWedge ω ω) A i j) -
      (-1 : ℝ) ^ p • LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm 1 (p + 1)) (matWedge ω (matWedge A ω) i j) := by
  rw [endExtCovDeriv_eq_add_matWedge_sub, matWedge_sub_right, matWedge_add_right,
    matWedge_smul_right, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, map_sub,
    map_add, map_smul]; congr 2
  rw [matWedge_cast_right_apply (Nat.add_comm 1 p) (show 1 + (1 + p) = 1 + (p + 1) by omega),
    matWedge_assoc ω ω A, Matrix.map_apply, SmoothForm.cast_cast, SmoothForm.cast_cast]

private lemma matWedge_endExtCovDeriv_right {p : ℕ} (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ p)) (i j : ι) :
    matWedge (endExtCovDeriv ω A) ω i j =
      matWedge (A.map (mextDerivₗ I (M := M) (F := ℝ) p)) ω i j +
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm 1 (p + 1)) (matWedge ω (matWedge A ω) i j) -
      (-1 : ℝ) ^ p • matWedge A (matWedge ω ω) i j := by
  rw [endExtCovDeriv_eq_add_matWedge_sub, matWedge_sub_left, matWedge_add_left,
    matWedge_smul_left, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    matWedge_assoc A ω ω, Matrix.map_apply, cast_self_eq]; congr 2
  rw [matWedge_cast_left_apply (Nat.add_comm 1 p) (show 1 + p + 1 = p + 1 + 1 by omega),
    matWedge_assoc ω A ω, Matrix.map_apply, SmoothForm.cast_cast]

/-- **Endomorphism curvature operator identity**: for any smooth matrix-valued `p`-form `A`,
`D^End_ω (D^End_ω A) = cast (curvature ω ∧ₘ A) - A ∧ₘ curvature ω`. -/
theorem endExtCovDeriv_endExtCovDeriv {p : ℕ} (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ p)) :
    endExtCovDeriv ω (endExtCovDeriv ω A) =
      (matWedge (curvature ω) A).map
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
          (show 2 + p = p + 1 + 1 by omega)) -
        matWedge A (curvature ω) := by
  refine Matrix.ext fun i j ↦ ?_
  have hcurv : curvature ω = ω.map (mextDerivₗ I (M := M) (F := ℝ) 1) + matWedge ω ω :=
    Matrix.ext fun _ _ ↦ rfl
  have hsq : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
  have hL0 := congr_arg (fun M ↦ M i j) (endExtCovDeriv_eq_add_matWedge_sub ω (endExtCovDeriv ω A))
  dsimp only [Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply] at hL0
  have hR0 : ((matWedge (curvature ω) A).map
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 2 + p = p + 1 + 1 by omega)) - matWedge A (curvature ω)) i j =
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 2 + p = p + 1 + 1 by omega)
        (matWedge (ω.map (mextDerivₗ I (M := M) (F := ℝ) 1)) A i j) +
       LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 2 + p = p + 1 + 1 by omega) (matWedge (matWedge ω ω) A i j)) -
      (matWedge A (ω.map (mextDerivₗ I (M := M) (F := ℝ) 1)) i j +
        matWedge A (matWedge ω ω) i j) := by
    rw [Matrix.sub_apply, Matrix.map_apply, hcurv, matWedge_add_left, matWedge_add_right,
      Matrix.add_apply, Matrix.add_apply, map_add]
  apply SmoothBundleForm.ext; intro x v
  let ev (φ : SmoothForm I M ℝ (p + 1 + 1)) : ℝ := φ.1 x v
  have h1 := congr_arg ev hL0
  have h2 := congr_arg ev (mextDerivₗ_endExtCovDeriv_apply ω A i j)
  have h3 := congr_arg ev (matWedge_endExtCovDeriv_left ω A i j)
  have h4 := congr_arg ev (matWedge_endExtCovDeriv_right ω A i j)
  have h5 := congr_arg ev hR0
  simp only [ev, Submodule.coe_sub, SmoothForm.add_toRoughForm, Submodule.coe_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    at h1 h2 h3 h4 h5
  refine h1.trans (Eq.trans ?_ h5.symm)
  rw [h2, h3, h4, pow_succ]
  linear_combination -(matWedge A (ω.map (mextDerivₗ I (M := M) (F := ℝ) 1)) i j).1 x v * hsq -
    (matWedge A (matWedge ω ω) i j).1 x v * hsq

/-- Cast-free endomorphism curvature operator identity in degree `0`. -/
theorem endExtCovDeriv_endExtCovDeriv_zero (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ 0)) :
    endExtCovDeriv ω (endExtCovDeriv ω A) =
      matWedge (curvature ω) A - matWedge A (curvature ω) := by
  rw [endExtCovDeriv_endExtCovDeriv]; refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, cast_self_eq]

/-- Cast-free endomorphism curvature operator identity in degree `1`. -/
theorem endExtCovDeriv_endExtCovDeriv_one (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (A : Matrix ι ι (SmoothForm I M ℝ 1)) :
    endExtCovDeriv ω (endExtCovDeriv ω A) =
      matWedge (curvature ω) A - matWedge A (curvature ω) := by
  rw [endExtCovDeriv_endExtCovDeriv]; refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, cast_self_eq]

/-- **First Bianchi Identity**: `D_ω (torsion e ω) = curvature ω ∧ᵥ e`. -/
theorem first_bianchi (e : ι → SmoothForm I M ℝ 1) (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    extCovDeriv ω (torsion e ω) = matVecWedge (curvature ω) e := extCovDeriv_extCovDeriv_one ω e

@[grind =] theorem extCovDeriv_torsion_apply (e : ι → SmoothForm I M ℝ 1)
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) (i : ι) :
    extCovDeriv ω (torsion e ω) i = matVecWedge (curvature ω) e i :=
  congr_fun (first_bianchi e ω) i

/-- If `ω` is flat (`curvature ω = 0`), then the torsion is covariantly closed (`D_ω T = 0`). -/
theorem IsFlat.extCovDeriv_torsion {ω : Matrix ι ι (SmoothForm I M ℝ 1)} (hω : IsFlat ω)
    (e : ι → SmoothForm I M ℝ 1) : extCovDeriv ω (torsion e ω) = 0 := by
  rw [first_bianchi, isFlat_iff.mp hω, matVecWedge_zero_left]

/-- Algebraic Bianchi identity in the torsion-free case: `curvature ω ∧ᵥ e = 0`. -/
theorem IsTorsionFree.matVecWedge_curvature {e : ι → SmoothForm I M ℝ 1}
    {ω : Matrix ι ι (SmoothForm I M ℝ 1)} (he : IsTorsionFree e ω) :
    matVecWedge (curvature ω) e = 0 := by
  rw [← first_bianchi, isTorsionFree_iff.mp he, extCovDeriv_zero]

/-- **Second Bianchi Identity**: Cartan's curvature two-form is covariantly closed,
`D^End_ω (curvature ω) = 0`. -/
@[simp, grind =] theorem second_bianchi (ω : Matrix ι ι (SmoothForm I M ℝ 1)) :
    endExtCovDeriv ω (curvature ω) = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [endExtCovDeriv_two_apply, Matrix.zero_apply]
  have hd : mextDerivₗ I 2 (curvature ω i j) =
      matWedge (ω.map (mextDerivₗ I 1)) ω i j - matWedge ω (ω.map (mextDerivₗ I 1)) i j := by
    rw [curvature_apply, map_add, mextDerivₗ_mextDerivₗ_eq_zero, zero_add, matWedge_apply,
      map_sum, matWedge_apply, matWedge_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [SmoothForm.mextDerivₗ_wedge (ω i k) (ω k j), cast_self_eq, cast_self_eq, pow_one,
      neg_one_smul, sub_eq_add_neg, Matrix.map_apply, Matrix.map_apply]
  have hcurv : curvature ω = ω.map (mextDerivₗ I 1) + matWedge ω ω := Matrix.ext fun _ _ ↦ rfl
  rw [hd]
  conv_lhs =>
    rw [hcurv, matWedge_add_right, matWedge_add_left, Matrix.add_apply, Matrix.add_apply,
      matWedge_assoc_one ω ω ω]
  abel

/-- Entrywise Second Bianchi Identity `(D^End_ω Ω) i j = 0`. -/
theorem endExtCovDeriv_curvature_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1)) (i j : ι) :
    endExtCovDeriv ω (curvature ω) i j = 0 := by rw [second_bianchi, Matrix.zero_apply]

end BianchiIdentities

/-! ### Palatini quadratic perturbation and linearization formulas -/

section PalatiniVariation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {ι : Type*} [Fintype ι]

private lemma hasDerivAt_quad {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b c : V) (τ₀ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ a + τ • b + (τ ^ 2) • c) (b + (2 * τ₀) • c) τ₀ := by
  have h1 := (hasDerivAt_const τ₀ a).add ((hasDerivAt_id τ₀).smul_const b)
  rw [zero_add, one_smul] at h1
  have h2 : HasDerivAt (fun τ : ℝ ↦ (τ ^ 2) • c) ((2 * τ₀) • c) τ₀ := by
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
      (hasDerivAt_pow 2 τ₀).smul_const c
  exact h1.add h2
private lemma quad_smoothForm_apply {k : ℕ} (a b c : SmoothForm I M ℝ k) (τ : ℝ) (x : M) :
    (a + τ • b + (τ ^ 2) • c).1 x = a.1 x + τ • b.1 x + (τ ^ 2) • c.1 x := by
  rw [SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm, Submodule.coe_smul,
    Submodule.coe_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
private lemma hasDerivAt_smoothForm_quad {k : ℕ} {f : ℝ → SmoothForm I M ℝ k}
    {a b c : SmoothForm I M ℝ k} (hf : ∀ τ, f τ = a + τ • b + (τ ^ 2) • c) (x : M) (τ₀ : ℝ) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] ℝ) (fun τ : ℝ ↦ (f τ).1 x)
      (b.1 x + (2 * τ₀) • c.1 x) τ₀ := by
  have heq : (fun τ : ℝ ↦ (f τ).1 x) = fun τ : ℝ ↦ a.1 x + τ • b.1 x + (τ ^ 2) • c.1 x :=
    funext fun τ ↦ by rw [hf τ, quad_smoothForm_apply]
  rw [heq]; exact hasDerivAt_quad (V := E [⋀^Fin k]→L[ℝ] ℝ) _ _ _ τ₀
private lemma hasDerivAt_smoothForm_quad_eval {k : ℕ} {f : ℝ → SmoothForm I M ℝ k}
    {a b c : SmoothForm I M ℝ k} (hf : ∀ τ, f τ = a + τ • b + (τ ^ 2) • c) (x : M)
    (v : Fin k → TangentSpace I x) :
    HasDerivAt (fun τ : ℝ ↦ (f τ).1 x v) (b.1 x v) 0 := by
  have heq : (fun τ : ℝ ↦ (f τ).1 x v) = fun τ : ℝ ↦ a.1 x v + τ • b.1 x v + (τ ^ 2) • c.1 x v :=
    funext fun τ ↦ by
      rw [hf τ, quad_smoothForm_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.smul_apply]
  rw [heq]; simpa only [mul_zero, zero_smul, add_zero] using hasDerivAt_quad (V := ℝ) _ _ _ 0

/-- **Palatini quadratic expansion of torsion**: for any `τ : ℝ`,
`T(e + τ • δe, ω + τ • δω) = T(e, ω) + τ • (D_ω δe + δω ∧ᵥ e) + τ² • (δω ∧ᵥ δe)`. -/
theorem torsion_add_smul (e δe : ι → SmoothForm I M ℝ 1)
    (ω δω : Matrix ι ι (SmoothForm I M ℝ 1)) (τ : ℝ) :
    torsion (e + τ • δe) (ω + τ • δω) =
      torsion e ω + τ • (extCovDeriv ω δe + matVecWedge δω e) + (τ ^ 2) • matVecWedge δω δe := by
  funext i
  simp only [torsion_apply, extCovDeriv_one_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    matVecWedge_add_left, matVecWedge_add_right, matVecWedge_smul_left, matVecWedge_smul_right,
    smul_add, smul_smul, sq]; abel
@[grind =] theorem torsion_add_smul_apply (e δe : ι → SmoothForm I M ℝ 1)
    (ω δω : Matrix ι ι (SmoothForm I M ℝ 1)) (τ : ℝ) (i : ι) :
    torsion (e + τ • δe) (ω + τ • δω) i =
      torsion e ω i + τ • (extCovDeriv ω δe i + matVecWedge δω e i) +
        (τ ^ 2) • matVecWedge δω δe i := congr_fun (torsion_add_smul e δe ω δω τ) i

/-- **Palatini quadratic expansion of curvature**: for any `τ : ℝ`,
`Ω(ω + τ • δω) = Ω(ω) + τ • D^End_ω δω + τ² • (δω ∧ₘ δω)`. -/
theorem curvature_add_smul (ω δω : Matrix ι ι (SmoothForm I M ℝ 1)) (τ : ℝ) :
    curvature (ω + τ • δω) =
      curvature ω + τ • endExtCovDeriv ω δω + (τ ^ 2) • matWedge δω δω := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [curvature_apply, endExtCovDeriv_one_apply, Matrix.add_apply, Matrix.smul_apply,
    map_add, map_smul, matWedge_add_left, matWedge_add_right, matWedge_smul_left,
    matWedge_smul_right, smul_add, smul_smul, sq]; abel
@[grind =] theorem curvature_add_smul_apply (ω δω : Matrix ι ι (SmoothForm I M ℝ 1)) (τ : ℝ)
    (i j : ι) :
    curvature (ω + τ • δω) i j =
      curvature ω i j + τ • endExtCovDeriv ω δω i j + (τ ^ 2) • matWedge δω δω i j :=
  congr_arg (fun A ↦ A i j) (curvature_add_smul ω δω τ)

/-- Pointwise derivative in `τ` of Cartan torsion along `(e + τ • δe, ω + τ • δω)` at `τ₀ : ℝ`. -/
theorem hasDerivAt_torsion_apply_at (e δe : ι → SmoothForm I M ℝ 1)
    (ω δω : Matrix ι ι (SmoothForm I M ℝ 1)) (i : ι) (x : M) (τ₀ : ℝ) :
    HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ) (fun τ : ℝ ↦ (torsion (e + τ • δe) (ω + τ • δω) i).1 x)
      ((extCovDeriv ω δe i + matVecWedge δω e i).1 x +
        (2 * τ₀) • (matVecWedge δω δe i).1 x) τ₀ :=
  hasDerivAt_smoothForm_quad (fun τ ↦ torsion_add_smul_apply e δe ω δω τ i) x τ₀

/-- **Palatini first variation of torsion** at `τ = 0`. -/
theorem hasDerivAt_torsion_apply (e δe : ι → SmoothForm I M ℝ 1)
    (ω δω : Matrix ι ι (SmoothForm I M ℝ 1)) (i : ι) (x : M) :
    HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ) (fun τ : ℝ ↦ (torsion (e + τ • δe) (ω + τ • δω) i).1 x)
      ((extCovDeriv ω δe i + matVecWedge δω e i).1 x) 0 := by
  simpa only [mul_zero, zero_smul, add_zero] using hasDerivAt_torsion_apply_at e δe ω δω i x 0

/-- **Palatini first variation of torsion evaluated on tangent vectors** at `τ = 0`. -/
theorem hasDerivAt_torsion_eval (e δe : ι → SmoothForm I M ℝ 1)
    (ω δω : Matrix ι ι (SmoothForm I M ℝ 1)) (i : ι) (x : M) (v : Fin 2 → TangentSpace I x) :
    HasDerivAt (fun τ : ℝ ↦ (torsion (e + τ • δe) (ω + τ • δω) i).1 x v)
      ((extCovDeriv ω δe i + matVecWedge δω e i).1 x v) 0 :=
  hasDerivAt_smoothForm_quad_eval (fun τ ↦ torsion_add_smul_apply e δe ω δω τ i) x v

/-- Pointwise derivative in `τ` of Cartan curvature along `ω + τ • δω` at `τ₀ : ℝ`. -/
theorem hasDerivAt_curvature_apply_at (ω δω : Matrix ι ι (SmoothForm I M ℝ 1)) (i j : ι) (x : M)
    (τ₀ : ℝ) :
    HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ) (fun τ : ℝ ↦ (curvature (ω + τ • δω) i j).1 x)
      ((endExtCovDeriv ω δω i j).1 x + (2 * τ₀) • (matWedge δω δω i j).1 x) τ₀ :=
  hasDerivAt_smoothForm_quad (fun τ ↦ curvature_add_smul_apply ω δω τ i j) x τ₀

/-- **Palatini first variation of curvature** at `τ = 0`. -/
theorem hasDerivAt_curvature_apply (ω δω : Matrix ι ι (SmoothForm I M ℝ 1)) (i j : ι) (x : M) :
    HasDerivAt (F := E [⋀^Fin 2]→L[ℝ] ℝ) (fun τ : ℝ ↦ (curvature (ω + τ • δω) i j).1 x)
      ((endExtCovDeriv ω δω i j).1 x) 0 := by
  simpa only [mul_zero, zero_smul, add_zero] using hasDerivAt_curvature_apply_at ω δω i j x 0

/-- **Palatini first variation of curvature evaluated on tangent vectors** at `τ = 0`. -/
theorem hasDerivAt_curvature_eval (ω δω : Matrix ι ι (SmoothForm I M ℝ 1)) (i j : ι) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    HasDerivAt (fun τ : ℝ ↦ (curvature (ω + τ • δω) i j).1 x v)
      ((endExtCovDeriv ω δω i j).1 x v) 0 :=
  hasDerivAt_smoothForm_quad_eval (fun τ ↦ curvature_add_smul_apply ω δω τ i j) x v

end PalatiniVariation

/-! ### Covariant Lie derivatives and Cartan homotopy identities -/

section CovariantLieDeriv
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ι : Type*} [Fintype ι]

private lemma interior_cast {a b : ℕ} (h : a + 1 = b + 1) (φ : SmoothForm I M ℝ (a + 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h φ).interior X =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_right_cancel h) (φ.interior X) := by
  have hab : a = b := Nat.add_right_cancel h; subst hab; rw [cast_self_eq, cast_self_eq]
private lemma interior_one_apply_zero (α : SmoothForm I M ℝ 1)
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (u : Fin 0 → TangentSpace I x) :
    (α.interior X).1 x u = α.evalVectorField X x := by
  rw [SmoothForm.interior_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec]
  exact congr_arg (α.1 x) (funext fun j ↦ by fin_cases j; rfl)
private lemma wedge_interior_one_right {p : ℕ} (ψ : SmoothForm I M ℝ p) (α : SmoothForm I M ℝ 1)
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothForm.wedge ψ (α.interior X) = α.evalVectorField X • ψ := by
  apply SmoothBundleForm.ext; intro x v
  rw [SmoothForm.wedge_apply_zero_right, interior_one_apply_zero,
    SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, mul_comm]
private lemma cast_wedge_interior_one_left {p : ℕ} (α : SmoothForm I M ℝ 1) (ψ : SmoothForm I M ℝ p)
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) (Nat.zero_add p)
      (SmoothForm.wedge (α.interior X) ψ) = α.evalVectorField X • ψ := by
  rw [wedge_comm_cast (α.interior X) ψ, zero_mul, pow_zero, one_smul, SmoothForm.cast_cast,
    cast_self_eq, wedge_interior_one_right]
private lemma interior_wedge_one_zero (α : SmoothForm I M ℝ 1) (ψ : SmoothForm I M ℝ 0)
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (SmoothForm.wedge α ψ).interior X = α.evalVectorField X • ψ := by
  apply SmoothBundleForm.ext; intro x v
  rw [SmoothForm.interior_apply, SmoothForm.wedge_apply_zero_right,
    SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, Subsingleton.elim v 0,
    ← SmoothForm.interior_apply, interior_one_apply_zero]
private lemma interior_cast_wedge_one_succ {l : ℕ} (α : SmoothForm I M ℝ 1)
    (ψ : SmoothForm I M ℝ (l + 1)) (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
      (Nat.add_comm 1 (l + 1)) (SmoothForm.wedge α ψ)).interior X =
      α.evalVectorField X • ψ - LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm 1 l) (SmoothForm.wedge α (ψ.interior X)) := by
  rw [interior_cast (Nat.add_comm 1 (l + 1))]
  have hinter : (SmoothForm.wedge α ψ).interior X =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 0 + (l + 1) = 1 + l by omega) (SmoothForm.wedge (α.interior X) ψ) -
        SmoothForm.wedge α (ψ.interior X) := by
    apply SmoothBundleForm.ext; intro x u
    have hraw := RoughForm.interior_wedge_apply (k := 0) (l := l) X α.1 ψ.1 x u
    rw [pow_one, neg_one_smul, ← sub_eq_add_neg] at hraw
    simpa only [SmoothForm.coe_interior, SmoothForm.coe_wedge, Submodule.coe_sub, Pi.sub_apply,
      ContinuousAlternatingMap.sub_apply, SmoothForm.cast_apply] using hraw
  rw [hinter, map_sub, SmoothForm.cast_cast, cast_wedge_interior_one_left]
private lemma interior_wedge_succ_one {l : ℕ} (ψ : SmoothForm I M ℝ (l + 1))
    (α : SmoothForm I M ℝ 1) (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (-1 : ℝ) ^ (l + 1) • (SmoothForm.wedge ψ α).interior X =
      α.evalVectorField X • ψ - (-1 : ℝ) ^ l • SmoothForm.wedge (ψ.interior X) α := by
  have hsq : (-1 : ℝ) ^ (l + 1) * (-1 : ℝ) ^ (l + 1) = 1 := by rw [← mul_pow]; norm_num
  rw [wedge_comm_cast ψ α, mul_one, SmoothForm.interior_smul, smul_smul, hsq, one_smul,
    interior_cast_wedge_one_succ, wedge_comm_cast (ψ.interior X) α, mul_one, smul_smul,
    ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_smul]
private lemma interior_sum {γ : Type*} {n : ℕ} (s : Finset γ)
    (φ : γ → SmoothForm I M ℝ (n + 1)) (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (∑ c ∈ s, φ c).interior X = ∑ c ∈ s, (φ c).interior X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothForm.interior_add,
      ih]

/-- **Vector covariant Lie derivative** `L^{D_ω}_X α = ι_X(D_ω α) + D_ω(ι_X α)` of an `ι`-tuple of
smooth `p`-forms along a smooth vector field `X` (with `ι_X = 0` in degree `0`). -/
noncomputable def covLieDeriv (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ {p : ℕ}, (ι → SmoothForm I M ℝ p) → (ι → SmoothForm I M ℝ p)
  | 0, α => fun i ↦ (extCovDeriv ω α i).interior X
  | _ + 1, α => fun i ↦ (extCovDeriv ω α i).interior X + extCovDeriv ω (fun k ↦ (α k).interior X) i
@[simp, grind =] theorem covLieDeriv_zero_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (α : ι → SmoothForm I M ℝ 0) (i : ι) :
    covLieDeriv ω X α i = (extCovDeriv ω α i).interior X := by rfl
@[simp, grind =] theorem covLieDeriv_succ_apply {p : ℕ} (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : ι → SmoothForm I M ℝ (p + 1)) (i : ι) :
    covLieDeriv ω X α i =
      (extCovDeriv ω α i).interior X + extCovDeriv ω (fun k ↦ (α k).interior X) i := by rfl

/-- **Dual covector covariant Lie derivative** `L^{D*_ω}_X β = ι_X(D*_ω β) + D*_ω(ι_X β)` of an
`ι`-tuple of smooth `p`-forms along a smooth vector field `X`. -/
noncomputable def dualCovLieDeriv (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ {p : ℕ}, (ι → SmoothForm I M ℝ p) → (ι → SmoothForm I M ℝ p)
  | 0, β => fun i ↦ (dualExtCovDeriv ω β i).interior X
  | _ + 1, β => fun i ↦
      (dualExtCovDeriv ω β i).interior X + dualExtCovDeriv ω (fun k ↦ (β k).interior X) i
@[simp, grind =] theorem dualCovLieDeriv_zero_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (β : ι → SmoothForm I M ℝ 0) (i : ι) :
    dualCovLieDeriv ω X β i = (dualExtCovDeriv ω β i).interior X := by rfl
@[simp, grind =] theorem dualCovLieDeriv_succ_apply {p : ℕ} (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯)
    (β : ι → SmoothForm I M ℝ (p + 1)) (i : ι) :
    dualCovLieDeriv ω X β i =
      (dualExtCovDeriv ω β i).interior X + dualExtCovDeriv ω (fun k ↦ (β k).interior X) i := by rfl

/-- **Endomorphism covariant Lie derivative**
`L^{D^End_ω}_X A = ι_X(D^End_ω A) + D^End_ω(ι_X A)` of a square matrix of smooth `p`-forms along a
smooth vector field `X`. -/
noncomputable def endCovLieDeriv (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ {p : ℕ}, Matrix ι ι (SmoothForm I M ℝ p) → Matrix ι ι (SmoothForm I M ℝ p)
  | 0, A => Matrix.of fun i j ↦ (endExtCovDeriv ω A i j).interior X
  | _ + 1, A => Matrix.of fun i j ↦
      (endExtCovDeriv ω A i j).interior X +
        endExtCovDeriv ω (Matrix.of fun a b ↦ (A a b).interior X) i j
@[simp, grind =] theorem endCovLieDeriv_zero_apply (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : Matrix ι ι (SmoothForm I M ℝ 0)) (i j : ι) :
    endCovLieDeriv ω X A i j = (endExtCovDeriv ω A i j).interior X := by rfl
@[simp, grind =] theorem endCovLieDeriv_succ_apply {p : ℕ} (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : Matrix ι ι (SmoothForm I M ℝ (p + 1))) (i j : ι) :
    endCovLieDeriv ω X A i j =
      (endExtCovDeriv ω A i j).interior X +
        endExtCovDeriv ω (Matrix.of fun a b ↦ (A a b).interior X) i j := by rfl

private lemma sum_interior_cast_wedge_one_succ {l : ℕ} (φ : ι → SmoothForm I M ℝ 1)
    (ψ : ι → SmoothForm I M ℝ (l + 1)) (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (∑ k, (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
      (Nat.add_comm 1 (l + 1)) (SmoothForm.wedge (φ k) (ψ k))).interior X) =
      (∑ k, (φ k).evalVectorField X • ψ k) -
        ∑ k, LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
          (Nat.add_comm 1 l) (SmoothForm.wedge (φ k) ((ψ k).interior X)) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ interior_cast_wedge_one_succ (φ k) (ψ k) X

/-- **Comparison between `covLieDeriv` and `SmoothForm.lieDeriv`** across all degrees `p`:
`(L^{D_ω}_X α) i = L_X (α i) + ∑ k, (ι_X (ω i k)) • α k`. -/
theorem covLieDeriv_eq_lieDeriv_add {p : ℕ} (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (α : ι → SmoothForm I M ℝ p) (i : ι) :
    covLieDeriv ω X α i = SmoothForm.lieDeriv X (α i) + ∑ k, (ω i k).evalVectorField X • α k := by
  cases p with
  | zero =>
    rw [covLieDeriv_zero_apply, extCovDeriv_zero_deg_apply, SmoothForm.interior_add,
      ← SmoothForm.lieDeriv_zero_eq_interior_mextDeriv, matVecWedge_apply, interior_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ interior_wedge_one_zero (ω i k) (α k) X
  | succ l =>
    rw [covLieDeriv_succ_apply, extCovDeriv_apply, extCovDeriv_apply, SmoothForm.interior_add,
      interior_sum, SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
      sum_interior_cast_wedge_one_succ (ω i) α X]; abel

/-- Comparison between `covLieDeriv` and `SmoothForm.lieDeriv` on smooth one-forms. -/
theorem covLieDeriv_one_eq_lieDeriv_add (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (α : ι → SmoothForm I M ℝ 1) (i : ι) :
    covLieDeriv ω X α i = SmoothForm.lieDeriv X (α i) + ∑ k, (ω i k).evalVectorField X • α k :=
  covLieDeriv_eq_lieDeriv_add ω X α i

/-- Wedge-form comparison `(L^{D_ω}_X α) i = L_X (α i) + ∑ k, (ι_X (ω i k)) ∧ α k` on smooth
one-forms. -/
theorem covLieDeriv_one_eq_lieDeriv_add_wedge (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (α : ι → SmoothForm I M ℝ 1) (i : ι) :
    covLieDeriv ω X α i =
      SmoothForm.lieDeriv X (α i) + ∑ k, SmoothForm.wedge ((ω i k).interior X) (α k) := by
  rw [covLieDeriv_one_eq_lieDeriv_add]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← cast_wedge_interior_one_left (ω i k) (α k) X, cast_self_eq]

/-- **Comparison between `dualCovLieDeriv` and `SmoothForm.lieDeriv`** across all degrees `p`:
`(L^{D*_ω}_X β) i = L_X (β i) - ∑ k, (ι_X (ω k i)) • β k`. -/
theorem dualCovLieDeriv_eq_lieDeriv_sub {p : ℕ} (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (β : ι → SmoothForm I M ℝ p) (i : ι) :
    dualCovLieDeriv ω X β i =
      SmoothForm.lieDeriv X (β i) - ∑ k, (ω k i).evalVectorField X • β k := by
  cases p with
  | zero =>
    rw [dualCovLieDeriv_zero_apply, dualExtCovDeriv_zero_deg_apply, SmoothForm.interior_sub,
      ← SmoothForm.lieDeriv_zero_eq_interior_mextDeriv, interior_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ interior_wedge_one_zero (ω k i) (β k) X
  | succ l =>
    rw [dualCovLieDeriv_succ_apply, dualExtCovDeriv_apply, dualExtCovDeriv_apply,
      SmoothForm.interior_sub, interior_sum, SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
      sum_interior_cast_wedge_one_succ (fun k ↦ ω k i) β X]; abel

/-- **Comparison between `endCovLieDeriv` and `SmoothForm.lieDeriv`** across all degrees `p`:
`(L^{D^End_ω}_X A) i j = L_X (A i j) + ∑ k, (ι_X (ω i k)) • A k j - ∑ k, (ι_X (ω k j)) • A i k`. -/
theorem endCovLieDeriv_eq_lieDeriv_add_sub {p : ℕ} (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯)
    (A : Matrix ι ι (SmoothForm I M ℝ p)) (i j : ι) :
    endCovLieDeriv ω X A i j =
      SmoothForm.lieDeriv X (A i j) + ∑ k, (ω i k).evalVectorField X • A k j -
        ∑ k, (ω k j).evalVectorField X • A i k := by
  cases p with
  | zero =>
    rw [endCovLieDeriv_zero_apply, endExtCovDeriv_zero_deg_apply, SmoothForm.interior_sub,
      SmoothForm.interior_add, ← SmoothForm.lieDeriv_zero_eq_interior_mextDeriv, matWedge_apply,
      matWedge_apply, interior_sum, interior_sum]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun k _ ↦ interior_wedge_one_zero (ω i k) (A k j) X
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [wedge_comm_cast (A i k) (ω k j), zero_mul, pow_zero, one_smul, cast_self_eq,
        interior_wedge_one_zero]
  | succ l =>
    rw [endCovLieDeriv_succ_apply, endExtCovDeriv_apply, endExtCovDeriv_apply,
      SmoothForm.interior_sub, SmoothForm.interior_add, SmoothForm.interior_smul, interior_sum,
      interior_sum, SmoothForm.lieDeriv_eq_interior_mextDeriv_add]
    simp only [Matrix.of_apply]
    have h2 : (-1 : ℝ) ^ (l + 1) • (∑ k, (SmoothForm.wedge (A i k) (ω k j)).interior X) =
        (∑ k, (ω k j).evalVectorField X • A i k) -
          (-1 : ℝ) ^ l • ∑ k, SmoothForm.wedge ((A i k).interior X) (ω k j) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ interior_wedge_succ_one (A i k) (ω k j) X
    rw [sum_interior_cast_wedge_one_succ (ω i) (fun k ↦ A k j) X, h2]; abel

/-- **Cartan connection Lie-derivative identity**:
`L_X (ω i j) = ι_X (curvature ω i j) + (D^End_ω (ι_X ω)) i j`. -/
theorem lieDeriv_connection_eq_interior_curvature_add_endExtCovDeriv
    (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (i j : ι) :
    SmoothForm.lieDeriv X (ω i j) =
      (curvature ω i j).interior X +
        endExtCovDeriv ω (Matrix.of fun a b ↦ (ω a b).interior X) i j := by
  rw [curvature_apply, SmoothForm.interior_add, matWedge_apply, interior_sum,
    endExtCovDeriv_zero_deg_apply, Matrix.of_apply, matWedge_apply, matWedge_apply,
    SmoothForm.lieDeriv_eq_interior_mextDeriv_add]
  have hcurv : (∑ k, (SmoothForm.wedge (ω i k) (ω k j)).interior X) =
      (∑ k, (ω i k).evalVectorField X • ω k j) - ∑ k, (ω k j).evalVectorField X • ω i k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc := interior_cast_wedge_one_succ (l := 0) (ω i k) (ω k j) X
    rw [cast_self_eq, cast_self_eq, wedge_interior_one_right] at hc; exact hc
  have hl : (∑ k, SmoothForm.wedge (ω i k) (Matrix.of (fun a b ↦ (ω a b).interior X) k j)) =
      ∑ k, (ω k j).evalVectorField X • ω i k := by
    simp only [Matrix.of_apply, wedge_interior_one_right]
  have hr : (∑ k, SmoothForm.wedge (Matrix.of (fun a b ↦ (ω a b).interior X) i k) (ω k j)) =
      ∑ k, (ω i k).evalVectorField X • ω k j :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.of_apply, ← cast_wedge_interior_one_left (ω i k) (ω k j) X, cast_self_eq]
  rw [hcurv, hl, hr]; abel

/-- **Localized scalar-rescaling identity on the coframe**: for `φ ∈ C^∞(M, ℝ)`,
`(L^{D_ω}_{φ • X} e) i = φ • ι_X(T i) + (D_ω(φ • ι_X e)) i`. -/
theorem covLieDeriv_smul_coframe (e : ι → SmoothForm I M ℝ 1)
    (ω : Matrix ι ι (SmoothForm I M ℝ 1)) (φ : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯)
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (i : ι) :
    covLieDeriv ω (φ • X) e i =
      φ • (torsion e ω i).interior X + extCovDeriv ω (fun k ↦ φ • (e k).interior X) i := by
  rw [covLieDeriv_succ_apply, ← torsion_def, SmoothForm.interior_smul_contMDiffMap_field]
  congr 1; congr 2; funext k
  exact SmoothForm.interior_smul_contMDiffMap_field φ (e k) X

/-- **Localized scalar-rescaling identity on the connection**: for `φ ∈ C^∞(M, ℝ)`,
`L_{φ • X} (ω i j) = φ • ι_X(Ω i j) + (D^End_ω(φ • ι_X ω)) i j`. -/
theorem lieDeriv_smul_connection (ω : Matrix ι ι (SmoothForm I M ℝ 1)) (φ : C^(⊤ : ℕ∞)⟮I, M; ℝ⟯)
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (i j : ι) :
    SmoothForm.lieDeriv (φ • X) (ω i j) =
      φ • (curvature ω i j).interior X +
        endExtCovDeriv ω (Matrix.of fun a b ↦ φ • (ω a b).interior X) i j := by
  rw [lieDeriv_connection_eq_interior_curvature_add_endExtCovDeriv,
    SmoothForm.interior_smul_contMDiffMap_field]
  congr 2; refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.of_apply, Matrix.of_apply, SmoothForm.interior_smul_contMDiffMap_field]

/-- **Covariant Cartan homotopy identity on torsion**:
`(D_ω (ι_X T)) i = (L^{D_ω}_X T) i - ι_X ((Ω ∧ᵥ e) i)`. -/
theorem extCovDeriv_interior_torsion (e : ι → SmoothForm I M ℝ 1)
    (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (i : ι) :
    extCovDeriv ω (fun k ↦ (torsion e ω k).interior X) i =
      covLieDeriv ω X (torsion e ω) i - (matVecWedge (curvature ω) e i).interior X := by
  rw [covLieDeriv_succ_apply, extCovDeriv_torsion_apply]; abel

/-- **Covariant Cartan homotopy identity on curvature**:
`(D^End_ω (ι_X Ω)) i j = (L^{D^End_ω}_X Ω) i j`. -/
theorem endExtCovDeriv_interior_curvature (ω : Matrix ι ι (SmoothForm I M ℝ 1))
    (X : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (i j : ι) :
    endExtCovDeriv ω (Matrix.of fun a b ↦ (curvature ω a b).interior X) i j =
      endCovLieDeriv ω X (curvature ω) i j := by
  rw [endCovLieDeriv_succ_apply, endExtCovDeriv_curvature_apply, SmoothForm.interior_zero, zero_add]

end CovariantLieDeriv

/-! ### Jointly smooth time-dependent forms, `∂_t d = d ∂_t`, and Dynamic Bianchi Identities -/

section DynamicBianchi
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- A one-parameter family `α : ℝ → SmoothForm I M ℝ k` is jointly smooth on `ℝ × M` when its
section map `(t, x) ↦ (x, (α t) x)` into the alternating bundle is `C^∞` on `ℝ × M`. -/
def IsJointlySmoothForm {k : ℕ} (α : ℝ → SmoothForm I M ℝ k) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) (⊤ : ℕ∞)
    (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Bundle.Trivial M ℝ y)
      p.2 ((α p.1).1 p.2))

/-- Defining characterization of `IsJointlySmoothForm`. -/
@[grind =] theorem isJointlySmoothForm_def {k : ℕ} (α : ℝ → SmoothForm I M ℝ k) :
    IsJointlySmoothForm α ↔
      ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) (⊤ : ℕ∞)
        (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Bundle.Trivial M ℝ y)
          p.2 ((α p.1).1 p.2)) := Iff.rfl

private lemma contMDiff_roughFamily_iff_inChartAt {k : ℕ} (Φ : ℝ → RoughForm I M ℝ k) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) (⊤ : ℕ∞)
      (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Bundle.Trivial M ℝ y)
        p.2 (Φ p.1 p.2)) ↔
      ∀ (t₀ : ℝ) (x₀ : M),
        ContDiffWithinAt ℝ (⊤ : ℕ∞) (fun q : ℝ × E ↦ RoughForm.inChartAt (Φ q.1) x₀ q.2)
          (Set.univ ×ˢ Set.range I) (t₀, extChartAt I x₀ x₀) := by
  constructor
  · intro h t₀ x₀
    have hp := h (t₀, x₀)
    rw [contMDiffAt_continuousAlternatingMap_bundle] at hp
    let q₀ : ℝ × E := (t₀, extChartAt I x₀ x₀)
    let ψ : ℝ × E → ℝ × M := fun q ↦ (q.1, (extChartAt I x₀).symm q.2)
    have hψ_pt : ψ q₀ = (t₀, x₀) := Prod.ext rfl (extChartAt_to_inv x₀)
    have hsymm : ContMDiffWithinAt 𝓘(ℝ, E) I (⊤ : ℕ∞) (extChartAt I x₀).symm
        (Set.range I) (extChartAt I x₀ x₀) :=
      (contMDiffOn_extChartAt_symm x₀ (extChartAt I x₀ x₀)
        (mem_extChartAt_target x₀)).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x₀)
    have hψ : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) (⊤ : ℕ∞) ψ
        (Set.univ ×ˢ Set.range I) q₀ := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact contMDiffWithinAt_fst.prodMk (hsymm.comp q₀ contMDiffWithinAt_snd mapsTo_snd_prod)
    have hp2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) (⊤ : ℕ∞)
        (fun p : ℝ × M ↦ ContinuousAlternatingMap.inCoordinates E ℝ x₀ p.2 x₀ p.2 (Φ p.1 p.2))
        (ψ q₀) := by rw [hψ_pt]; exact hp.2
    have hflat : ContDiffWithinAt ℝ (⊤ : ℕ∞)
        ((fun p : ℝ × M ↦ ContinuousAlternatingMap.inCoordinates E ℝ x₀ p.2 x₀ p.2 (Φ p.1 p.2)) ∘ ψ)
        (Set.univ ×ˢ Set.range I) q₀ := by
      simpa only [contMDiffWithinAt_iff_contDiffWithinAt] using hp2.comp_contMDiffWithinAt q₀ hψ
    have heq : (fun q : ℝ × E ↦ RoughForm.inChartAt (Φ q.1) x₀ q.2)
        =ᶠ[𝓝[Set.univ ×ˢ Set.range I] q₀]
        ((fun p : ℝ × M ↦ ContinuousAlternatingMap.inCoordinates E ℝ x₀ p.2 x₀ p.2 (Φ p.1 p.2)) ∘
          ψ) := by
      have hmem : Set.univ ×ˢ (extChartAt I x₀).target ∈ 𝓝[Set.univ ×ˢ Set.range I] q₀ := by
        rw [nhdsWithin_prod_eq, nhdsWithin_univ]
        exact Filter.prod_mem_prod Filter.univ_mem (extChartAt_target_mem_nhdsWithin x₀)
      filter_upwards [hmem] with q hq
      simp only [Function.comp_apply, ψ]
      rw [RoughForm.inCoordinates_eq_inChartAt (Φ q.1) ((extChartAt I x₀).map_target hq.2),
        (extChartAt I x₀).right_inv hq.2]
    exact hflat.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ⟨trivial, mem_range_self _⟩)
  · intro h ⟨t₀, x₀⟩
    rw [contMDiffAt_continuousAlternatingMap_bundle]; refine ⟨contMDiffAt_snd, ?_⟩
    let q₀ : ℝ × E := (t₀, extChartAt I x₀ x₀)
    have hG_mdiff : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ) (⊤ : ℕ∞)
        (fun q : ℝ × E ↦ RoughForm.inChartAt (Φ q.1) x₀ q.2) (Set.univ ×ˢ Set.range I) q₀ :=
      contMDiffWithinAt_iff_contDiffWithinAt.mpr (h t₀ x₀)
    let φc : ℝ × M → ℝ × E := fun p ↦ (p.1, extChartAt I x₀ p.2)
    have hφc : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) (⊤ : ℕ∞) φc (t₀, x₀) :=
      contMDiffAt_fst.prodMk_space
        ((contMDiffAt_extChartAt (I := I) (x := x₀)).comp (t₀, x₀) contMDiffAt_snd)
    have hmaps : MapsTo φc (Set.univ ×ˢ (extChartAt I x₀).source) (Set.univ ×ˢ Set.range I) :=
      fun p hp ↦ ⟨trivial, extChartAt_target_subset_range x₀ ((extChartAt I x₀).map_source hp.2)⟩
    have hsrc : Set.univ ×ˢ (extChartAt I x₀).source ∈ 𝓝 (t₀, x₀) := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod Filter.univ_mem (extChartAt_source_mem_nhds x₀)
    refine ((hG_mdiff.comp (t₀, x₀) hφc.contMDiffWithinAt hmaps).contMDiffAt
      hsrc).congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with p hp
    exact RoughForm.inCoordinates_eq_inChartAt (Φ p.1) hp.2

private lemma isJointlySmoothForm_iff_inChartAt {k : ℕ} (α : ℝ → SmoothForm I M ℝ k) :
    IsJointlySmoothForm α ↔ ∀ (t₀ : ℝ) (x₀ : M),
      ContDiffWithinAt ℝ (⊤ : ℕ∞) (fun q : ℝ × E ↦ RoughForm.inChartAt (α q.1).1 x₀ q.2)
        (Set.univ ×ˢ Set.range I) (t₀, extChartAt I x₀ x₀) :=
  (isJointlySmoothForm_def α).trans (contMDiff_roughFamily_iff_inChartAt fun t ↦ (α t).1)

/-- Constant families of smooth forms are jointly smooth on `ℝ × M`. -/
theorem isJointlySmoothForm_const {k : ℕ} (φ : SmoothForm I M ℝ k) :
    IsJointlySmoothForm (fun _ : ℝ ↦ φ) := φ.contMDiff.comp contMDiff_snd
@[simp] theorem isJointlySmoothForm_zero {k : ℕ} :
    IsJointlySmoothForm (0 : ℝ → SmoothForm I M ℝ k) := isJointlySmoothForm_const 0

/-- Jointly smooth form families are closed under addition, negation, subtraction, and scalar
multiplication. -/
theorem IsJointlySmoothForm.add {k : ℕ} {α β : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) (hβ : IsJointlySmoothForm β) :
    IsJointlySmoothForm (fun t ↦ α t + β t) := by
  rw [isJointlySmoothForm_iff_inChartAt] at hα hβ ⊢; intro t₀ x₀
  simpa only [SmoothForm.add_toRoughForm, RoughForm.inChartAt_add, Pi.add_apply] using
    (hα t₀ x₀).add (hβ t₀ x₀)
theorem IsJointlySmoothForm.neg {k : ℕ} {α : ℝ → SmoothForm I M ℝ k} (hα : IsJointlySmoothForm α) :
    IsJointlySmoothForm (fun t ↦ -α t) := by
  rw [isJointlySmoothForm_iff_inChartAt] at hα ⊢; intro t₀ x₀
  simpa only [SmoothForm.neg_toRoughForm, RoughForm.inChartAt_neg, Pi.neg_apply] using
    (hα t₀ x₀).neg
theorem IsJointlySmoothForm.sub {k : ℕ} {α β : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) (hβ : IsJointlySmoothForm β) :
    IsJointlySmoothForm (fun t ↦ α t - β t) := by simpa only [sub_eq_add_neg] using hα.add hβ.neg
theorem IsJointlySmoothForm.smul {k : ℕ} (c : ℝ) {α : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) : IsJointlySmoothForm (fun t ↦ c • α t) := by
  rw [isJointlySmoothForm_iff_inChartAt] at hα ⊢; intro t₀ x₀
  simpa only [Submodule.coe_smul, RoughForm.inChartAt_smul, Pi.smul_apply] using
    (hα t₀ x₀).const_smul c

/-- Jointly smooth form families are closed under finite sums. -/
theorem IsJointlySmoothForm.sum {γ : Type*} {k : ℕ} (s : Finset γ)
    {α : γ → ℝ → SmoothForm I M ℝ k} (hα : ∀ c ∈ s, IsJointlySmoothForm (α c)) :
    IsJointlySmoothForm (fun t ↦ ∑ c ∈ s, α c t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isJointlySmoothForm_const 0
  | @insert a u ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hα a (Finset.mem_insert_self a u)).add (ih fun c hc ↦ hα c (Finset.mem_insert_of_mem hc))

/-- Jointly smooth form families are closed under the wedge product. -/
theorem IsJointlySmoothForm.wedge {k l : ℕ} {α : ℝ → SmoothForm I M ℝ k}
    {β : ℝ → SmoothForm I M ℝ l} (hα : IsJointlySmoothForm α) (hβ : IsJointlySmoothForm β) :
    IsJointlySmoothForm (fun t ↦ SmoothForm.wedge (α t) (β t)) := by
  rw [isJointlySmoothForm_iff_inChartAt] at hα hβ ⊢; intro t₀ x₀
  let B := ContinuousAlternatingMap.pairedWedgeCLM (E := E) (k := k) (l := l)
    (ContinuousLinearMap.mul ℝ ℝ)
  have hB := (B.contDiff.comp_contDiffWithinAt (hα t₀ x₀)).clm_apply (hβ t₀ x₀)
  refine hB.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_) ?_ <;>
    (dsimp only [Function.comp_apply];
     rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.inChartAt_wedgeWith,
       ContinuousAlternatingMap.pairedWedgeCLM_apply])

/-- Spatial exterior differentiation `mextDerivₗ I k` preserves joint smoothness on `ℝ × M`. -/
theorem IsJointlySmoothForm.mextDerivₗ {k : ℕ} {α : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) : IsJointlySmoothForm (fun t ↦ TauCeti.mextDerivₗ I k (α t)) := by
  rw [isJointlySmoothForm_iff_inChartAt] at hα ⊢; intro t₀ x₀
  let V := E [⋀^Fin k]→L[ℝ] ℝ
  let G : ℝ × E → V := fun q ↦ RoughForm.inChartAt (α q.1).1 x₀ q.2
  let S : Set (ℝ × E) := Set.univ ×ˢ Set.range I
  let q₀ : ℝ × E := (t₀, extChartAt I x₀ x₀)
  have hG : ContDiffWithinAt ℝ (⊤ : ℕ∞) G S q₀ := hα t₀ x₀
  let L : ((ℝ × E) →L[ℝ] V) →L[ℝ] E [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).comp
      ((ContinuousLinearMap.compL ℝ E (ℝ × E) V).flip (ContinuousLinearMap.inr ℝ ℝ E))
  have hLG : ContDiffWithinAt ℝ (⊤ : ℕ∞) (fun q ↦ L (fderivWithin ℝ G S q)) S q₀ :=
    L.contDiff.comp_contDiffWithinAt (hG.fderivWithin_right
      (uniqueDiffOn_univ.prod I.uniqueDiffOn) (by simp) ⟨trivial, mem_range_self _⟩)
  have hmemT : Set.univ ×ˢ (extChartAt I x₀).target ∈ 𝓝[S] q₀ := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact Filter.prod_mem_prod Filter.univ_mem (extChartAt_target_mem_nhdsWithin x₀)
  have hevG : ∀ᶠ q in 𝓝[S] q₀, ContDiffWithinAt ℝ 1 G S q := by
    simpa only [insert_eq_of_mem (show q₀ ∈ S from ⟨trivial, mem_range_self _⟩)] using
      (hG.of_le (by simp)).eventually (by simp : (1 : WithTop ℕ∞) ≠ (⊤ : ℕ∞))
  have heq : (fun q : ℝ × E ↦ RoughForm.inChartAt (TauCeti.mextDerivₗ I k (α q.1)).1 x₀ q.2)
      =ᶠ[𝓝[S] q₀] fun q ↦ L (fderivWithin ℝ G S q) := by
    filter_upwards [hmemT, hevG, self_mem_nhdsWithin] with q hqT hqG hqS
    have hdG : HasFDerivWithinAt G (fderivWithin ℝ G S q) S q :=
      (hqG.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hinr : HasFDerivWithinAt (fun z : E ↦ (q.1, z)) (ContinuousLinearMap.inr ℝ ℝ E)
        (Set.range I) q.2 :=
      ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)).hasFDerivWithinAt
    have hmaps : MapsTo (fun z : E ↦ (q.1, z)) (Set.range I) S := fun _ hz ↦ ⟨trivial, hz⟩
    have hcomp := (hdG.comp q.2 hinr hmaps).fderivWithin (I.uniqueDiffOn q.2 hqS.2)
    dsimp only [G, Function.comp_def] at hcomp
    rw [TauCeti.mextDerivₗ_apply,
      ((α q.1).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq x₀ hqT.2]
    change ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin ℝ (RoughForm.inChartAt (α q.1).1 x₀) (Set.range I) q.2) = _
    rw [hcomp]; rfl
  exact hLG.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ⟨trivial, mem_range_self _⟩)

private noncomputable def rawTimeDeriv {k : ℕ} (α : ℝ → SmoothForm I M ℝ k) (t : ℝ) :
    RoughForm I M ℝ k := fun x ↦ deriv (F := E [⋀^Fin k]→L[ℝ] ℝ) (fun s : ℝ ↦ (α s).1 x) t

private lemma hasDerivAt_rawTimeDeriv {k : ℕ} {α : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) (t : ℝ) (x : M) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] ℝ) (fun s : ℝ ↦ (α s).1 x) (rawTimeDeriv α t x) t := by
  have hchart := (isJointlySmoothForm_iff_inChartAt α).mp hα t x
  have hmaps : MapsTo (fun s : ℝ ↦ (id s, extChartAt I x x)) Set.univ (Set.univ ×ˢ Set.range I) :=
    fun _ _ ↦ ⟨trivial, mem_range_self _⟩
  have hslice : ContDiffWithinAt ℝ (⊤ : ℕ∞) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (fun s : ℝ ↦ RoughForm.inChartAt (α s).1 x (extChartAt I x x)) Set.univ t :=
    hchart.comp t (contDiffWithinAt_id.prodMk contDiffWithinAt_const) hmaps
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (fun s : ℝ ↦ RoughForm.inChartAt (α s).1 x (extChartAt I x x)) t :=
    contDiffWithinAt_univ.mp hslice
  have heq : (fun s : ℝ ↦ RoughForm.inChartAt (α s).1 x (extChartAt I x x)) = fun s ↦ (α s).1 x :=
    funext fun s ↦ RoughForm.inChartAt_extChartAt_self (α s).1 x
  exact ((heq ▸ h1).differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_inChartAt_rawTimeDeriv {k : ℕ} {α : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) (x₀ : M) (z : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ RoughForm.inChartAt (α s).1 x₀ z)
      (RoughForm.inChartAt (rawTimeDeriv α t) x₀ z) t := by
  let Lz : (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin k)
      (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (Set.range I) z)
  have hLz (φ : RoughForm I M ℝ k) :
      RoughForm.inChartAt φ x₀ z = Lz (φ ((extChartAt I x₀).symm z)) := by
    ext v; exact RoughForm.inChartAt_apply φ x₀ z v
  simp_rw [hLz]; exact Lz.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_rawTimeDeriv hα t _)

private lemma inChartAt_rawTimeDeriv_eventuallyEq {k : ℕ} {α : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) (t₀ : ℝ) (x₀ : M) :
    (fun q : ℝ × E ↦ RoughForm.inChartAt (rawTimeDeriv α q.1) x₀ q.2)
      =ᶠ[𝓝[Set.univ ×ˢ Set.range I] (t₀, extChartAt I x₀ x₀)]
      fun q : ℝ × E ↦
        fderivWithin ℝ (fun p : ℝ × E ↦ RoughForm.inChartAt (α p.1).1 x₀ p.2)
          (Set.univ ×ˢ Set.range I) q (1, 0) := by
  let S : Set (ℝ × E) := Set.univ ×ˢ Set.range I
  let q₀ : ℝ × E := (t₀, extChartAt I x₀ x₀)
  let G : ℝ × E → E [⋀^Fin k]→L[ℝ] ℝ := fun p ↦ RoughForm.inChartAt (α p.1).1 x₀ p.2
  have hG : ContDiffWithinAt ℝ (⊤ : ℕ∞) G S q₀ :=
    (isJointlySmoothForm_iff_inChartAt α).mp hα t₀ x₀
  have hevG : ∀ᶠ q in 𝓝[S] q₀, ContDiffWithinAt ℝ 1 G S q := by
    simpa only [insert_eq_of_mem (show q₀ ∈ S from ⟨trivial, mem_range_self _⟩)] using
      (hG.of_le (by simp)).eventually (by simp : (1 : WithTop ℕ∞) ≠ (⊤ : ℕ∞))
  filter_upwards [hevG, self_mem_nhdsWithin] with q hqG hqS
  have hdG : HasFDerivWithinAt G (fderivWithin ℝ G S q) S q :=
    (hqG.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hinl : HasDerivAt (fun s : ℝ ↦ (s, q.2)) ((1 : ℝ), (0 : E)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hmemS : ∀ᶠ s : ℝ in 𝓝 q.1, (id s, q.2) ∈ S :=
    Filter.Eventually.of_forall fun _ ↦ ⟨trivial, hqS.2⟩
  have hd_slice := hdG.comp_hasDerivAt q.1 hinl hmemS
  dsimp only [G, Function.comp_def] at hd_slice
  exact (hasDerivAt_inChartAt_rawTimeDeriv hα x₀ q.2 q.1).unique hd_slice

private lemma contMDiff_rawTimeDeriv {k : ℕ} {α : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) (⊤ : ℕ∞)
      (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] Bundle.Trivial M ℝ y)
        p.2 (rawTimeDeriv α p.1 p.2)) := by
  rw [contMDiff_roughFamily_iff_inChartAt]; intro t₀ x₀
  let G : ℝ × E → E [⋀^Fin k]→L[ℝ] ℝ := fun p ↦ RoughForm.inChartAt (α p.1).1 x₀ p.2
  have hG := (isJointlySmoothForm_iff_inChartAt α).mp hα t₀ x₀
  let ev10 := ContinuousLinearMap.apply ℝ (E [⋀^Fin k]→L[ℝ] ℝ) ((1 : ℝ), (0 : E))
  have hFG := ev10.contDiff.comp_contDiffWithinAt (hG.fderivWithin_right (m := (⊤ : ℕ∞))
    (uniqueDiffOn_univ.prod I.uniqueDiffOn) (by simp) ⟨trivial, mem_range_self _⟩)
  have heq := inChartAt_rawTimeDeriv_eventuallyEq hα t₀ x₀
  exact hFG.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ⟨trivial, mem_range_self _⟩)

/-- **Smooth time derivative** `∂_t α` of a jointly smooth one-parameter family of `k`-forms `α`
at time `t : ℝ`, bundled as a `SmoothForm I M ℝ k`. -/
noncomputable def smoothTimeDeriv {k : ℕ} (α : ℝ → SmoothForm I M ℝ k)
    (hα : IsJointlySmoothForm α) (t : ℝ) : SmoothForm I M ℝ k :=
  ⟨rawTimeDeriv α t, by
    rw [mem_smoothBundleForms, isSmoothBundleForm_def]
    exact (contMDiff_rawTimeDeriv hα).comp (contMDiff_const.prodMk contMDiff_id)⟩

/-- Pointwise defining formula `(smoothTimeDeriv α hα t).1 x = deriv (fun s ↦ (α s).1 x) t`. -/
theorem smoothTimeDeriv_apply {k : ℕ} (α : ℝ → SmoothForm I M ℝ k)
    (hα : IsJointlySmoothForm α) (t : ℝ) (x : M) :
    (smoothTimeDeriv α hα t).1 x =
      deriv (F := E [⋀^Fin k]→L[ℝ] ℝ) (fun s : ℝ ↦ (α s).1 x) t := by rfl

/-- Pointwise `HasDerivAt` specification for `smoothTimeDeriv`. -/
theorem hasDerivAt_smoothTimeDeriv {k : ℕ} (α : ℝ → SmoothForm I M ℝ k)
    (hα : IsJointlySmoothForm α) (t : ℝ) (x : M) :
    HasDerivAt (F := E [⋀^Fin k]→L[ℝ] ℝ) (fun s ↦ (α s).1 x)
      ((smoothTimeDeriv α hα t).1 x) t := hasDerivAt_rawTimeDeriv hα t x

/-- The smooth time derivative of a jointly smooth form family is again jointly smooth on
`ℝ × M`. -/
theorem IsJointlySmoothForm.smoothTimeDeriv {k : ℕ} {α : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) :
    IsJointlySmoothForm (PaperLib.CartanConnection.smoothTimeDeriv α hα) :=
  contMDiff_rawTimeDeriv hα

private lemma smoothTimeDeriv_eq_of_hasDerivAt {k : ℕ} {α : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) {t : ℝ} {β : SmoothForm I M ℝ k}
    (h : ∀ x : M, HasDerivAt (F := E [⋀^Fin k]→L[ℝ] ℝ) (fun s ↦ (α s).1 x) (β.1 x) t) :
    smoothTimeDeriv α hα t = β :=
  Subtype.ext <| funext fun x ↦ (hasDerivAt_smoothTimeDeriv α hα t x).unique (h x)

@[simp, grind =] theorem smoothTimeDeriv_const {k : ℕ} (φ : SmoothForm I M ℝ k)
    (hφ : IsJointlySmoothForm (fun _ : ℝ ↦ φ)) (t : ℝ) :
    smoothTimeDeriv (fun _ : ℝ ↦ φ) hφ t = 0 :=
  smoothTimeDeriv_eq_of_hasDerivAt hφ fun x ↦ hasDerivAt_const (F := E [⋀^Fin k]→L[ℝ] ℝ) t (φ.1 x)
@[simp, grind =] theorem smoothTimeDeriv_add {k : ℕ} {α β : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) (hβ : IsJointlySmoothForm β)
    (hαβ : IsJointlySmoothForm (fun s ↦ α s + β s)) (t : ℝ) :
    smoothTimeDeriv (fun s ↦ α s + β s) hαβ t =
      smoothTimeDeriv α hα t + smoothTimeDeriv β hβ t :=
  smoothTimeDeriv_eq_of_hasDerivAt hαβ fun x ↦
    (hasDerivAt_smoothTimeDeriv α hα t x).add (hasDerivAt_smoothTimeDeriv β hβ t x)
@[simp, grind =] theorem smoothTimeDeriv_neg {k : ℕ} {α : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) (hneg : IsJointlySmoothForm (fun s ↦ -α s)) (t : ℝ) :
    smoothTimeDeriv (fun s ↦ -α s) hneg t = -smoothTimeDeriv α hα t :=
  smoothTimeDeriv_eq_of_hasDerivAt hneg fun x ↦ (hasDerivAt_smoothTimeDeriv α hα t x).neg
@[simp, grind =] theorem smoothTimeDeriv_sub {k : ℕ} {α β : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) (hβ : IsJointlySmoothForm β)
    (hαβ : IsJointlySmoothForm (fun s ↦ α s - β s)) (t : ℝ) :
    smoothTimeDeriv (fun s ↦ α s - β s) hαβ t =
      smoothTimeDeriv α hα t - smoothTimeDeriv β hβ t :=
  smoothTimeDeriv_eq_of_hasDerivAt hαβ fun x ↦
    (hasDerivAt_smoothTimeDeriv α hα t x).sub (hasDerivAt_smoothTimeDeriv β hβ t x)
@[simp, grind =] theorem smoothTimeDeriv_smul {k : ℕ} (c : ℝ) {α : ℝ → SmoothForm I M ℝ k}
    (hα : IsJointlySmoothForm α) (hcα : IsJointlySmoothForm (fun s ↦ c • α s)) (t : ℝ) :
    smoothTimeDeriv (fun s ↦ c • α s) hcα t = c • smoothTimeDeriv α hα t :=
  smoothTimeDeriv_eq_of_hasDerivAt hcα fun x ↦
    (hasDerivAt_smoothTimeDeriv α hα t x).const_smul c

/-- Linearity of `smoothTimeDeriv` across finite sums of jointly smooth form families. -/
theorem smoothTimeDeriv_sum {γ : Type*} {k : ℕ} (u : Finset γ)
    {α : γ → ℝ → SmoothForm I M ℝ k} (hα : ∀ c, IsJointlySmoothForm (α c))
    (hsum : IsJointlySmoothForm (fun s ↦ ∑ c ∈ u, α c s)) (t : ℝ) :
    smoothTimeDeriv (fun s ↦ ∑ c ∈ u, α c s) hsum t =
      ∑ c ∈ u, smoothTimeDeriv (α c) (hα c) t := by
  classical
  revert hsum
  induction u using Finset.induction_on with
  | empty => intro hsum; simpa only [Finset.sum_empty] using smoothTimeDeriv_const 0 hsum t
  | @insert a v ha ih =>
    intro hsum
    have hvsum : IsJointlySmoothForm (fun s ↦ ∑ c ∈ v, α c s) :=
      IsJointlySmoothForm.sum v fun c _ ↦ hα c
    rw [Finset.sum_insert ha, ← ih hvsum]
    refine smoothTimeDeriv_eq_of_hasDerivAt hsum fun x ↦ ?_
    have h1 := hasDerivAt_smoothTimeDeriv (α a) (hα a) t x
    have h2 := hasDerivAt_smoothTimeDeriv (fun s ↦ ∑ c ∈ v, α c s) hvsum t x
    exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
      congr_arg (fun φ : SmoothForm I M ℝ k ↦ (φ.1 x : E [⋀^Fin k]→L[ℝ] ℝ))
        (Finset.sum_insert ha))

/-- **Time Leibniz rule for `SmoothForm.wedge`**:
`∂_t(α_t ∧ β_t) = (∂_t α_t) ∧ β_t + α_t ∧ (∂_t β_t)`. -/
theorem smoothTimeDeriv_wedge {k l : ℕ} {α : ℝ → SmoothForm I M ℝ k}
    {β : ℝ → SmoothForm I M ℝ l} (hα : IsJointlySmoothForm α) (hβ : IsJointlySmoothForm β)
    (hαβ : IsJointlySmoothForm (fun s ↦ SmoothForm.wedge (α s) (β s))) (t : ℝ) :
    smoothTimeDeriv (fun s ↦ SmoothForm.wedge (α s) (β s)) hαβ t =
      SmoothForm.wedge (smoothTimeDeriv α hα t) (β t) +
        SmoothForm.wedge (α t) (smoothTimeDeriv β hβ t) := by
  refine Subtype.ext <| funext fun x ↦ ?_
  let z : E := extChartAt I x x
  let B := ContinuousAlternatingMap.pairedWedgeCLM (E := E) (k := k) (l := l)
    (ContinuousLinearMap.mul ℝ ℝ)
  have hVal (φ : SmoothForm I M ℝ k) (ψ : SmoothForm I M ℝ l) :
      RoughForm.inChartAt (SmoothForm.wedge φ ψ).1 x z =
        B (RoughForm.inChartAt φ.1 x z) (RoughForm.inChartAt ψ.1 x z) := by
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.inChartAt_wedgeWith,
      ContinuousAlternatingMap.pairedWedgeCLM_apply]
  have hd := ((B.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_inChartAt_rawTimeDeriv hα x z t)).clm_apply
    (hasDerivAt_inChartAt_rawTimeDeriv hβ x z t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ hVal (α s) (β s))
  have heq := (hasDerivAt_inChartAt_rawTimeDeriv hαβ x z t).unique hd
  let LHS : RoughForm I M ℝ (k + l) :=
    (smoothTimeDeriv (fun s ↦ SmoothForm.wedge (α s) (β s)) hαβ t).1
  let RHS : RoughForm I M ℝ (k + l) :=
    (SmoothForm.wedge (smoothTimeDeriv α hα t) (β t) +
      SmoothForm.wedge (α t) (smoothTimeDeriv β hβ t)).1
  have hR : RoughForm.inChartAt RHS x z =
      B (RoughForm.inChartAt (rawTimeDeriv α t) x z) (RoughForm.inChartAt (β t).1 x z) +
        ((B ∘ fun s ↦ RoughForm.inChartAt (α s).1 x z) t)
          (RoughForm.inChartAt (rawTimeDeriv β t) x z) := by
    dsimp only [RHS, Function.comp_apply, smoothTimeDeriv]
    rw [SmoothForm.add_toRoughForm, RoughForm.inChartAt_add, Pi.add_apply, hVal, hVal]
  have hEqChart : RoughForm.inChartAt LHS x z = RoughForm.inChartAt RHS x z := by
    dsimp only [LHS, smoothTimeDeriv]; rw [heq, hR]
  exact (RoughForm.inChartAt_extChartAt_self LHS x).symm.trans
    (hEqChart.trans (RoughForm.inChartAt_extChartAt_self RHS x))

/-- **Schwarz commutation of `mextDerivₗ` and `smoothTimeDeriv`** on a smooth manifold without
boundary: `d(∂_t α_t) = ∂_t(d α_t)`. -/
theorem mextDerivₗ_smoothTimeDeriv [I.Boundaryless] {k : ℕ}
    (α : ℝ → SmoothForm I M ℝ k) (hα : IsJointlySmoothForm α)
    (hα_d : IsJointlySmoothForm (fun s ↦ mextDerivₗ I k (α s))) (t : ℝ) :
    mextDerivₗ I k (smoothTimeDeriv α hα t) =
      smoothTimeDeriv (fun s ↦ mextDerivₗ I k (α s)) hα_d t := by
  refine Subtype.ext <| funext fun x₀ ↦ ?_
  let z₀ : E := extChartAt I x₀ x₀
  let V := E [⋀^Fin k]→L[ℝ] ℝ
  let G : ℝ × E → V := fun q ↦ RoughForm.inChartAt (α q.1).1 x₀ q.2
  have hSuniv : (Set.univ ×ˢ Set.range I : Set (ℝ × E)) = Set.univ := by
    rw [I.range_eq_univ, Set.univ_prod_univ]
  have hG : ContDiffAt ℝ (⊤ : ℕ∞) G (t, z₀) := by
    have h0 := (isJointlySmoothForm_iff_inChartAt α).mp hα t x₀
    rwa [hSuniv, contDiffWithinAt_univ] at h0
  have hevG : ∀ᶠ q in 𝓝 (t, z₀), ContDiffAt ℝ 1 G q :=
    (hG.of_le (by simp)).eventually (by simp : (1 : WithTop ℕ∞) ≠ (⊤ : ℕ∞))
  have hdFG : DifferentiableAt ℝ (fderiv ℝ G) (t, z₀) :=
    (hG.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
  let ev10 : ((ℝ × E) →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : E))
  have heq_sp : RoughForm.inChartAt (smoothTimeDeriv α hα t).1 x₀ =ᶠ[𝓝 z₀]
      fun z : E ↦ ev10 (fderiv ℝ G (t, z)) := by
    have heq0 := inChartAt_rawTimeDeriv_eventuallyEq hα t x₀
    rw [hSuniv, nhdsWithin_univ] at heq0
    filter_upwards [((continuousAt_const : ContinuousAt (fun _ : E ↦ t) z₀).prodMk
      continuousAt_id).preimage_mem_nhds
      (heq0.mono fun q hq ↦ by simpa only [fderivWithin_univ] using hq)] with z hz
    exact hz
  have hfderiv_sp : fderiv ℝ (RoughForm.inChartAt (smoothTimeDeriv α hα t).1 x₀) z₀ =
      ev10.comp ((fderiv ℝ (fderiv ℝ G) (t, z₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
    have hinr : HasFDerivAt (fun z : E ↦ (t, z)) (ContinuousLinearMap.inr ℝ ℝ E) z₀ :=
      (hasFDerivAt_const t z₀).prodMk (hasFDerivAt_id z₀)
    exact heq_sp.fderiv_eq.trans (ev10.hasFDerivAt.comp z₀ (hdFG.hasFDerivAt.comp z₀ hinr)).fderiv
  let Lproj : ((ℝ × E) →L[ℝ] V) →L[ℝ] E [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).comp
      ((ContinuousLinearMap.compL ℝ E (ℝ × E) V).flip (ContinuousLinearMap.inr ℝ ℝ E))
  have heq_tm : (fun s : ℝ ↦ (mextDerivₗ I k (α s)).1 x₀) =ᶠ[𝓝 t]
      fun s : ℝ ↦ Lproj (fderiv ℝ G (s, z₀)) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds hevG] with s hs
    have hs' : ContDiffAt ℝ 1 G (s, z₀) := hs
    have hinr : HasFDerivAt (fun z : E ↦ (s, z)) (ContinuousLinearMap.inr ℝ ℝ E) z₀ :=
      (hasFDerivAt_const s z₀).prodMk (hasFDerivAt_id z₀)
    have hfs : fderiv ℝ (RoughForm.inChartAt (α s).1 x₀) z₀ =
        (fderiv ℝ G (s, z₀)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      ((hs'.differentiableAt one_ne_zero).hasFDerivAt.comp z₀ hinr).fderiv
    rw [mextDerivₗ_apply, mextDeriv_def, I.range_eq_univ, extDerivWithin_univ]
    change ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (RoughForm.inChartAt (α s).1 x₀) z₀) = _
    rw [hfs]; rfl
  have hinl : HasDerivAt (fun s : ℝ ↦ (s, z₀)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z₀)
  have hd_tm : HasDerivAt (F := E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
      (fun s : ℝ ↦ (mextDerivₗ I k (α s)).1 x₀) (Lproj (fderiv ℝ (fderiv ℝ G) (t, z₀) (1, 0))) t :=
    (Lproj.hasFDerivAt.comp_hasDerivAt t
      (hdFG.hasFDerivAt.comp_hasDerivAt t hinl)).congr_of_eventuallyEq heq_tm
  have hRHS := (hasDerivAt_smoothTimeDeriv (fun s ↦ mextDerivₗ I k (α s)) hα_d t x₀).unique hd_tm
  have hsymm : ev10.comp ((fderiv ℝ (fderiv ℝ G) (t, z₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) =
      (fderiv ℝ (fderiv ℝ G) (t, z₀) (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    ext w v
    exact DFunLike.congr_fun ((hG.isSymmSndFDerivAt (by simp)).eq ((0 : ℝ), w) ((1 : ℝ), (0 : E))) v
  rw [hRHS, mextDerivₗ_apply, mextDeriv_def, I.range_eq_univ, extDerivWithin_univ]
  change ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (RoughForm.inChartAt (smoothTimeDeriv α hα t).1 x₀) z₀) = _
  rw [hfderiv_sp, hsymm]; rfl

/-- Joint smoothness of `torsion (e t) (ω t) i` for jointly smooth coframe and connection
families. -/
theorem IsJointlySmoothForm.torsion {ι : Type*} [Fintype ι]
    {e : ℝ → ι → SmoothForm I M ℝ 1} {ω : ℝ → Matrix ι ι (SmoothForm I M ℝ 1)}
    (he : ∀ i, IsJointlySmoothForm (fun t ↦ e t i))
    (hω : ∀ i j, IsJointlySmoothForm (fun t ↦ ω t i j)) (i : ι) :
    IsJointlySmoothForm (fun t ↦ PaperLib.CartanConnection.torsion (e t) (ω t) i) := by
  have heq : (fun t ↦ PaperLib.CartanConnection.torsion (e t) (ω t) i) =
      fun t ↦ TauCeti.mextDerivₗ I 1 (e t i) + ∑ k, SmoothForm.wedge (ω t i k) (e t k) :=
    funext fun t ↦ by rw [torsion_apply, matVecWedge_apply]
  rw [heq]
  exact (he i).mextDerivₗ.add (IsJointlySmoothForm.sum Finset.univ fun k _ ↦ (hω i k).wedge (he k))

/-- Joint smoothness of `curvature (ω t) i j` for a jointly smooth connection family. -/
theorem IsJointlySmoothForm.curvature {ι : Type*} [Fintype ι]
    {ω : ℝ → Matrix ι ι (SmoothForm I M ℝ 1)}
    (hω : ∀ i j, IsJointlySmoothForm (fun t ↦ ω t i j)) (i j : ι) :
    IsJointlySmoothForm (fun t ↦ PaperLib.CartanConnection.curvature (ω t) i j) := by
  have heq : (fun t ↦ PaperLib.CartanConnection.curvature (ω t) i j) =
      fun t ↦ TauCeti.mextDerivₗ I 1 (ω t i j) + ∑ k, SmoothForm.wedge (ω t i k) (ω t k j) :=
    funext fun t ↦ by rw [curvature_apply, matWedge_apply]
  rw [heq]
  exact (hω i j).mextDerivₗ.add
    (IsJointlySmoothForm.sum Finset.univ fun k _ ↦ (hω i k).wedge (hω k j))

private lemma smoothTimeDeriv_structure_eq [I.Boundaryless] {ι : Type*} [Fintype ι]
    {F₀ : ℝ → SmoothForm I M ℝ 2} {f : ℝ → SmoothForm I M ℝ 1}
    {g h : ℝ → ι → SmoothForm I M ℝ 1}
    (hf : IsJointlySmoothForm f) (hg : ∀ k, IsJointlySmoothForm (fun s ↦ g s k))
    (hh : ∀ k, IsJointlySmoothForm (fun s ↦ h s k)) (hF₀ : IsJointlySmoothForm F₀)
    (heq : ∀ s, F₀ s = mextDerivₗ I 1 (f s) + ∑ k, SmoothForm.wedge (g s k) (h s k)) (t : ℝ) :
    smoothTimeDeriv F₀ hF₀ t =
      mextDerivₗ I 1 (smoothTimeDeriv f hf t) +
        (∑ k, SmoothForm.wedge (smoothTimeDeriv (fun s ↦ g s k) (hg k) t) (h t k)) +
        ∑ k, SmoothForm.wedge (g t k) (smoothTimeDeriv (fun s ↦ h s k) (hh k) t) := by
  have hsum_js : IsJointlySmoothForm (fun s ↦ ∑ k, SmoothForm.wedge (g s k) (h s k)) :=
    IsJointlySmoothForm.sum Finset.univ fun k _ ↦ (hg k).wedge (hh k)
  have h1 : smoothTimeDeriv F₀ hF₀ t =
      smoothTimeDeriv (fun s ↦ mextDerivₗ I 1 (f s)) hf.mextDerivₗ t +
        smoothTimeDeriv (fun s ↦ ∑ k, SmoothForm.wedge (g s k) (h s k)) hsum_js t := by
    refine smoothTimeDeriv_eq_of_hasDerivAt hF₀ fun x ↦ ?_
    have hd1 := hasDerivAt_smoothTimeDeriv (fun s ↦ mextDerivₗ I 1 (f s)) hf.mextDerivₗ t x
    have hd2 := hasDerivAt_smoothTimeDeriv
      (fun s ↦ ∑ k, SmoothForm.wedge (g s k) (h s k)) hsum_js t x
    exact (hd1.add hd2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
      congr_arg (fun φ : SmoothForm I M ℝ 2 ↦ (φ.1 x : E [⋀^Fin 2]→L[ℝ] ℝ)) (heq s))
  have h2 : smoothTimeDeriv (fun s ↦ ∑ k, SmoothForm.wedge (g s k) (h s k)) hsum_js t =
      ∑ k, (SmoothForm.wedge (smoothTimeDeriv (fun s ↦ g s k) (hg k) t) (h t k) +
        SmoothForm.wedge (g t k) (smoothTimeDeriv (fun s ↦ h s k) (hh k) t)) :=
    (smoothTimeDeriv_sum Finset.univ (fun k ↦ (hg k).wedge (hh k)) hsum_js t).trans
      (Finset.sum_congr rfl fun k _ ↦ smoothTimeDeriv_wedge (hg k) (hh k) _ t)
  rw [h1, ← mextDerivₗ_smoothTimeDeriv f hf hf.mextDerivₗ t, h2, Finset.sum_add_distrib, add_assoc]

/-- **Dynamic First Bianchi Identity**: on a smooth manifold without boundary, for jointly smooth
time-dependent coframe `e` and connection `ω` with velocities `J_t i = ∂_t (e_t i)` and
`K_t i j = ∂_t (ω_t i j)`, one has `∂_t (T_t i) = (D_{ω_t} J_t) i + (K_t ∧ᵥ e_t) i`. -/
theorem dynamic_first_bianchi [I.Boundaryless] {ι : Type*} [Fintype ι]
    (e : ℝ → ι → SmoothForm I M ℝ 1) (ω : ℝ → Matrix ι ι (SmoothForm I M ℝ 1))
    (he : ∀ i, IsJointlySmoothForm (fun t ↦ e t i))
    (hω : ∀ i j, IsJointlySmoothForm (fun t ↦ ω t i j)) (i : ι)
    (hT : IsJointlySmoothForm (fun t ↦ torsion (e t) (ω t) i)) (t : ℝ) :
    smoothTimeDeriv (fun s ↦ torsion (e s) (ω s) i) hT t =
      extCovDeriv (ω t) (fun k ↦ smoothTimeDeriv (fun s ↦ e s k) (he k) t) i +
        matVecWedge (Matrix.of fun a b ↦ smoothTimeDeriv (fun s ↦ ω s a b) (hω a b) t)
          (e t) i := by
  rw [smoothTimeDeriv_structure_eq (he i) (hω i) he hT
    (fun s ↦ by rw [torsion_apply, matVecWedge_apply]) t,
    extCovDeriv_one_apply, matVecWedge_apply, matVecWedge_apply]
  simp only [Matrix.of_apply]; abel

/-- **Dynamic Second Bianchi Identity**: on a smooth manifold without boundary, for a jointly smooth
time-dependent connection `ω` with velocity `K_t i j = ∂_t (ω_t i j)`, one has
`∂_t (Ω_t i j) = (D^End_{ω_t} K_t) i j`. -/
theorem dynamic_second_bianchi [I.Boundaryless] {ι : Type*} [Fintype ι]
    (ω : ℝ → Matrix ι ι (SmoothForm I M ℝ 1))
    (hω : ∀ i j, IsJointlySmoothForm (fun t ↦ ω t i j)) (i j : ι)
    (hΩ : IsJointlySmoothForm (fun t ↦ curvature (ω t) i j)) (t : ℝ) :
    smoothTimeDeriv (fun s ↦ curvature (ω s) i j) hΩ t =
      endExtCovDeriv (ω t)
        (Matrix.of fun a b ↦ smoothTimeDeriv (fun s ↦ ω s a b) (hω a b) t) i j := by
  rw [smoothTimeDeriv_structure_eq (hω i j) (hω i) (fun k ↦ hω k j) hΩ
    (fun s ↦ by rw [curvature_apply, matWedge_apply]) t,
    endExtCovDeriv_one_apply, Matrix.of_apply, matWedge_apply, matWedge_apply]
  simp only [Matrix.of_apply]; abel

end DynamicBianchi

end PaperLib.CartanConnection
