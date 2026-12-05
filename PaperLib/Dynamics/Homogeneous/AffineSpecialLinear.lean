module

public import PaperLib.Dynamics.Homogeneous.SanovTorusAction
public import PaperLib.Dynamics.Homogeneous.SanovZariskiDensity
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SpinOppenheim
public import TauCeti.Geometry.Lie.Subgroup.Embedded

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BorelHarishChandra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactness.Compact
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Group.ProperlyDiscontinuous

/-!
# Affine Special Linear Lie Group, Lattice Structure, and Torus Fiber Descent

This module constructs the affine special linear group
$\mathrm{ASL}_d(\mathbb{R}) = \mathrm{SL}_d(\mathbb{R}) \ltimes \mathbb{R}^d$ as a connected
finite-dimensional $C^\infty$ real Lie group (via its closed block-matrix embedding into
$\mathrm{GL}_{d+1}(\mathbb{R})$), proves that
$\mathrm{ASL}_d(\mathbb{Z}) = \mathrm{SL}_d(\mathbb{Z}) \ltimes \mathbb{Z}^d$ is a
finite-covolume measure lattice, builds the closed $\mathrm{SL}_d(\mathbb{Z})$-equivariant torus
fiber embedding
$\mathbb{T}^d \hookrightarrow \mathrm{ASL}_d(\mathbb{R})/\mathrm{ASL}_d(\mathbb{Z})$,
and proves the closed-additive-subgroup dichotomy and finite-orbit rational-torsion descent for
Zariski-dense subgroups of $\mathrm{SL}_d(\mathbb{Z})$, strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Dynamics.BenoistQuint.AffineSL`
- `PaperLib.Dynamics.BenoistQuint.affineSLMatrix`
- `PaperLib.Dynamics.BenoistQuint.affineSLToGL`
- `PaperLib.Dynamics.BenoistQuint.affineSLSubgroup`
- `PaperLib.Dynamics.BenoistQuint.affineSLLieModel`
- `PaperLib.Dynamics.BenoistQuint.affineSLHomeomorphProd`
- `PaperLib.Dynamics.BenoistQuint.affineSLLinearHom`
- `PaperLib.Dynamics.BenoistQuint.affineSLIntSubgroup`
- `PaperLib.Dynamics.BenoistQuint.torusToAffineSLQuotient`

## Main results

- `PaperLib.Dynamics.BenoistQuint.isClosed_affineSLSubgroup`
- `PaperLib.Dynamics.BenoistQuint.connectedSpace_affineSL`
- `PaperLib.Dynamics.BenoistQuint.continuous_affineSLLinearHom`
- `PaperLib.Dynamics.BenoistQuint.exists_haar_isMeasureLattice_affineSLIntSubgroup`
- `PaperLib.Dynamics.BenoistQuint.isClosedEmbedding_torusToAffineSLQuotient`
- `PaperLib.Dynamics.BenoistQuint.torusToAffineSLQuotient_smul`
- `PaperLib.Dynamics.BenoistQuint.torusToAffineSLQuotient_trans_smul`
- `PaperLib.Dynamics.BenoistQuint.mem_range_torusToAffineSLQuotient_iff`
- `PaperLib.Dynamics.BenoistQuint.eq_top_or_discrete_of_closed_zariskiDense_invariant`
- `PaperLib.Dynamics.BenoistQuint.isRationalTorusPoint_of_finite_orbit_zariskiDense`

## References

* Y. Benoist and J.-F. Quint, *Mesures stationnaires et fermés invariants des espaces homogènes*,
  Ann. of Math. (2) 174 (2011), no. 2, 1111–1162, DOI `10.4007/annals.2011.174.2.8`.
* Y. Benoist and J.-F. Quint, *Stationary measures and invariant subsets of homogeneous spaces
  (III)*, Ann. of Math. (2) 178 (2013), no. 3, 1017–1059, DOI `10.4007/annals.2013.178.3.5`.
* A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. (2) 75
  (1962), no. 3, 485–535, DOI `10.2307/1970210`.
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal Manifold MatrixGroups NNReal Pointwise

namespace PaperLib.Dynamics.BenoistQuint

/-! ### 1. The Affine Special Linear Group $\mathrm{ASL}_d(\mathbb{R})$ -/

section AffineSLGroup

/-- The affine special linear group $\mathrm{ASL}_d(\mathbb{R}) =
\mathrm{SL}_d(\mathbb{R}) \ltimes \mathbb{R}^d$, whose elements are pairs `(A, v)` acting on
$\mathbb{R}^d$ by $x \mapsto A x + v$. -/
@[ext]
structure AffineSL (d : ℕ) where
  /-- Unimodular linear part $A \in \mathrm{SL}_d(\mathbb{R})$. -/
  linear : SpecialLinearGroup (Fin d) ℝ
  /-- Translation vector $v \in \mathbb{R}^d$. -/
  trans : Fin d → ℝ

private lemma sl_coe_mul {d : ℕ} (a b : SpecialLinearGroup (Fin d) ℝ) :
    ((a * b : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) =
      (a : Matrix (Fin d) (Fin d) ℝ) * (b : Matrix (Fin d) (Fin d) ℝ) := rfl

private lemma sl_coe_one {d : ℕ} :
    ((1 : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = 1 := rfl

instance instGroupAffineSL (d : ℕ) : Group (AffineSL d) where
  one := ⟨1, 0⟩
  mul g h :=
    ⟨g.linear * h.linear, g.trans + (g.linear : Matrix (Fin d) (Fin d) ℝ).mulVec h.trans⟩
  inv g := ⟨g.linear⁻¹, -((g.linear⁻¹ : SpecialLinearGroup (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ).mulVec g.trans⟩
  mul_assoc a b c := by
    refine AffineSL.ext (mul_assoc _ _ _) ?_
    change (a.trans + (a.linear : Matrix (Fin d) (Fin d) ℝ).mulVec b.trans) +
        ((a.linear * b.linear : SpecialLinearGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ).mulVec c.trans =
      a.trans + (a.linear : Matrix (Fin d) (Fin d) ℝ).mulVec
        (b.trans + (b.linear : Matrix (Fin d) (Fin d) ℝ).mulVec c.trans)
    rw [Matrix.mulVec_add, sl_coe_mul, Matrix.mulVec_mulVec, add_assoc]
  one_mul a := by
    refine AffineSL.ext (one_mul _) ?_
    change (0 : Fin d → ℝ) +
        ((1 : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).mulVec a.trans = a.trans
    rw [zero_add, sl_coe_one, Matrix.one_mulVec]
  mul_one a := by
    refine AffineSL.ext (mul_one _) ?_
    change a.trans + (a.linear : Matrix (Fin d) (Fin d) ℝ).mulVec 0 = a.trans
    rw [Matrix.mulVec_zero, add_zero]
  inv_mul_cancel a := by
    refine AffineSL.ext (inv_mul_cancel _) ?_
    change -((a.linear⁻¹ : SpecialLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).mulVec a.trans +
      ((a.linear⁻¹ : SpecialLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).mulVec a.trans = 0
    exact neg_add_cancel _

@[simp] theorem affineSL_one_linear (d : ℕ) : (1 : AffineSL d).linear = 1 := by rfl

@[simp] theorem affineSL_one_trans (d : ℕ) : (1 : AffineSL d).trans = 0 := by rfl

@[simp] theorem affineSL_mul_linear {d : ℕ} (g h : AffineSL d) :
    (g * h).linear = g.linear * h.linear := by rfl

@[simp] theorem affineSL_mul_trans {d : ℕ} (g h : AffineSL d) :
    (g * h).trans = g.trans + (g.linear : Matrix (Fin d) (Fin d) ℝ).mulVec h.trans := by rfl

@[simp] theorem affineSL_inv_linear {d : ℕ} (g : AffineSL d) :
    g⁻¹.linear = g.linear⁻¹ := by rfl

@[simp] theorem affineSL_inv_trans {d : ℕ} (g : AffineSL d) :
    g⁻¹.trans = -((g.linear⁻¹ : SpecialLinearGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ).mulVec g.trans := by rfl

/-- Canonical equivalence `AffineSL d ≃ SL(d, ℝ) × (Fin d → ℝ)`. -/
def affineSLEquivProd (d : ℕ) :
    AffineSL d ≃ SpecialLinearGroup (Fin d) ℝ × (Fin d → ℝ) where
  toFun g := (g.linear, g.trans)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instTopologicalSpaceAffineSL (d : ℕ) : TopologicalSpace (AffineSL d) :=
  TopologicalSpace.induced (affineSLEquivProd d) inferInstance

/-- Homeomorphism identifying `AffineSL d` with the product space
`SL(d, ℝ) × (Fin d → ℝ)`. -/
def affineSLHomeomorphProd (d : ℕ) :
    AffineSL d ≃ₜ SpecialLinearGroup (Fin d) ℝ × (Fin d → ℝ) where
  toEquiv := affineSLEquivProd d
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp] theorem affineSLHomeomorphProd_apply {d : ℕ} (g : AffineSL d) :
    affineSLHomeomorphProd d g = (g.linear, g.trans) := by rfl

@[simp] theorem affineSLHomeomorphProd_symm_apply {d : ℕ}
    (p : SpecialLinearGroup (Fin d) ℝ × (Fin d → ℝ)) :
    (affineSLHomeomorphProd d).symm p = ⟨p.1, p.2⟩ := by rfl

instance instT2SpaceAffineSL (d : ℕ) : T2Space (AffineSL d) := by
  have _ : T2Space (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (T2Space (Fin d → Fin d → ℝ))
  have _ : T2Space (SpecialLinearGroup (Fin d) ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.t2Space
  exact (affineSLHomeomorphProd d).isEmbedding.t2Space

instance instSecondCountableTopologyAffineSL (d : ℕ) : SecondCountableTopology (AffineSL d) :=
  (affineSLHomeomorphProd d).isInducing.secondCountableTopology

instance instLocallyCompactSpaceAffineSL (d : ℕ) : LocallyCompactSpace (AffineSL d) := by
  have _ : LocallyCompactSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin d → Fin d → ℝ))
  have _ : LocallyCompactSpace (SpecialLinearGroup (Fin d) ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  exact (affineSLHomeomorphProd d).isClosedEmbedding.locallyCompactSpace

/-- `AffineSL d` is connected for every `d : ℕ`. -/
instance connectedSpace_affineSL (d : ℕ) : ConnectedSpace (AffineSL d) := by
  have _ : ConnectedSpace (SpecialLinearGroup (Fin d) ℝ) :=
    Dynamics.connectedSpace_specialLinearGroup d
  exact (affineSLHomeomorphProd d).symm.surjective.connectedSpace
    (affineSLHomeomorphProd d).symm.continuous

instance instIsTopologicalGroupAffineSL (d : ℕ) : IsTopologicalGroup (AffineSL d) where
  continuous_mul := by
    have hlin : Continuous (fun p : AffineSL d × AffineSL d ↦ p.1.linear * p.2.linear) :=
      ((continuous_fst.comp (affineSLHomeomorphProd d).continuous).comp continuous_fst).mul
        ((continuous_fst.comp (affineSLHomeomorphProd d).continuous).comp continuous_snd)
    have htr : Continuous (fun p : AffineSL d × AffineSL d ↦
        p.1.trans + (p.1.linear : Matrix (Fin d) (Fin d) ℝ).mulVec p.2.trans) := by
      have h1 : Continuous (fun p : AffineSL d × AffineSL d ↦ p.1.trans) :=
        (continuous_snd.comp (affineSLHomeomorphProd d).continuous).comp continuous_fst
      have hmat : Continuous (fun g : AffineSL d ↦ (g.linear : Matrix (Fin d) (Fin d) ℝ)) :=
        Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.comp
          (continuous_fst.comp (affineSLHomeomorphProd d).continuous)
      have hvec : Continuous (fun p : AffineSL d × AffineSL d ↦ p.2.trans) :=
        (continuous_snd.comp (affineSLHomeomorphProd d).continuous).comp continuous_snd
      refine h1.add (continuous_pi fun i ↦ ?_)
      change Continuous (fun p : AffineSL d × AffineSL d ↦
        ∑ j : Fin d, (p.1.linear : Matrix (Fin d) (Fin d) ℝ) i j * p.2.trans j)
      have hent : ∀ j : Fin d,
          Continuous (fun p : AffineSL d × AffineSL d ↦
            (p.1.linear : Matrix (Fin d) (Fin d) ℝ) i j) := fun j ↦
        ((continuous_apply j).comp ((continuous_apply i).comp hmat)).comp continuous_fst
      have hvj : ∀ j : Fin d, Continuous (fun p : AffineSL d × AffineSL d ↦ p.2.trans j) :=
        fun j ↦ (continuous_apply j).comp hvec
      fun_prop
    exact (affineSLHomeomorphProd d).isInducing.continuous_iff.mpr (hlin.prodMk htr)
  continuous_inv := by
    have hlin : Continuous (fun g : AffineSL d ↦ g.linear⁻¹) :=
      (continuous_fst.comp (affineSLHomeomorphProd d).continuous).inv
    have htr : Continuous (fun g : AffineSL d ↦
        -((g.linear⁻¹ : SpecialLinearGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ).mulVec g.trans) := by
      refine Continuous.neg (continuous_pi fun i ↦ ?_)
      change Continuous (fun g : AffineSL d ↦
        ∑ j : Fin d, ((g.linear⁻¹ : SpecialLinearGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ) i j * g.trans j)
      have hent : ∀ j : Fin d,
          Continuous (fun g : AffineSL d ↦
            ((g.linear⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) i j) :=
        fun j ↦ (continuous_apply j).comp ((continuous_apply i).comp
          (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.comp hlin))
      have hvj : ∀ j : Fin d, Continuous (fun g : AffineSL d ↦ g.trans j) := fun j ↦
        (continuous_apply j).comp (continuous_snd.comp (affineSLHomeomorphProd d).continuous)
      fun_prop
    exact (affineSLHomeomorphProd d).isInducing.continuous_iff.mpr (hlin.prodMk htr)

/-- Canonical Borel measurable space on `AffineSL d`. -/
instance instMeasurableSpaceAffineSL (d : ℕ) : MeasurableSpace (AffineSL d) :=
  borel (AffineSL d)

instance instBorelSpaceAffineSL (d : ℕ) : BorelSpace (AffineSL d) := ⟨rfl⟩

/-- Linear subgroup embedding `SL_d(ℝ) →* AffineSL d`, sending `A ↦ (A, 0)`. -/
def affineSLLinearHom (d : ℕ) : SpecialLinearGroup (Fin d) ℝ →* AffineSL d where
  toFun A := ⟨A, 0⟩
  map_one' := rfl
  map_mul' _ _ := by
    refine AffineSL.ext rfl ?_
    change (0 : Fin d → ℝ) = 0 + _
    rw [Matrix.mulVec_zero, add_zero]

@[simp] theorem affineSLLinearHom_linear {d : ℕ} (A : SpecialLinearGroup (Fin d) ℝ) :
    (affineSLLinearHom d A).linear = A := by rfl

@[simp] theorem affineSLLinearHom_trans {d : ℕ} (A : SpecialLinearGroup (Fin d) ℝ) :
    (affineSLLinearHom d A).trans = 0 := by rfl

/-- The linear embedding `affineSLLinearHom d : SL_d(ℝ) →* AffineSL d` is continuous. -/
theorem continuous_affineSLLinearHom (d : ℕ) : Continuous (affineSLLinearHom d) :=
  (affineSLHomeomorphProd d).isInducing.continuous_iff.mpr (continuous_id.prodMk continuous_const)

end AffineSLGroup

/-! ### 2. Block-Matrix Embedding into $\mathrm{GL}_{d+1}(\mathbb{R})$ and Lie Structure -/

section BlockEmbedding

/-- Block matrix $\begin{pmatrix} A & v \\ 0 & 1 \end{pmatrix} \in M_{d+1}(\mathbb{R})$. -/
def affineSLMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases (1 : ℝ) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (v i') (fun j' ↦ A i' j') j)
      i

@[simp] theorem affineSLMatrix_castSucc_castSucc {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) (i j : Fin d) :
    affineSLMatrix A v i.castSucc j.castSucc = A i j := by
  simp [affineSLMatrix]

@[simp] theorem affineSLMatrix_castSucc_last {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) (i : Fin d) :
    affineSLMatrix A v i.castSucc (Fin.last d) = v i := by
  simp [affineSLMatrix]

@[simp] theorem affineSLMatrix_last_castSucc {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) (j : Fin d) :
    affineSLMatrix A v (Fin.last d) j.castSucc = 0 := by
  simp [affineSLMatrix]

@[simp] theorem affineSLMatrix_last_last {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    affineSLMatrix A v (Fin.last d) (Fin.last d) = 1 := by
  simp [affineSLMatrix]

private lemma affineSLMatrix_one_zero (d : ℕ) :
    affineSLMatrix (1 : Matrix (Fin d) (Fin d) ℝ) 0 = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [Ne.symm (Fin.castSucc_ne_last j')]
  · simp [Fin.castSucc_ne_last]
  · simp [Matrix.one_apply]

private lemma affineSLMatrix_mul {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) (v w : Fin d → ℝ) :
    affineSLMatrix A v * affineSLMatrix B w = affineSLMatrix (A * B) (v + A.mulVec w) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [Matrix.mulVec, dotProduct, add_comm]
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [Matrix.mul_apply]

/-- Block-matrix embedding `AffineSL d →* GL (Fin (d + 1)) ℝ`. -/
def affineSLToGL (d : ℕ) : AffineSL d →* GL (Fin (d + 1)) ℝ where
  toFun g :=
    { val := affineSLMatrix (g.linear : Matrix (Fin d) (Fin d) ℝ) g.trans
      inv := affineSLMatrix ((g.linear⁻¹ : SpecialLinearGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ)
        (-((g.linear⁻¹ : SpecialLinearGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ).mulVec g.trans)
      val_inv := by
        rw [affineSLMatrix_mul, ← sl_coe_mul, mul_inv_cancel,
          sl_coe_one, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          ← sl_coe_mul, mul_inv_cancel, sl_coe_one,
          Matrix.one_mulVec, add_neg_cancel, affineSLMatrix_one_zero]
      inv_val := by
        rw [affineSLMatrix_mul, ← sl_coe_mul, inv_mul_cancel,
          sl_coe_one, neg_add_cancel, affineSLMatrix_one_zero] }
  map_one' := Units.ext (by
    change affineSLMatrix ((1 : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) 0 = 1
    rw [sl_coe_one]
    exact affineSLMatrix_one_zero d)
  map_mul' g h := Units.ext (by
    change affineSLMatrix ((g.linear * h.linear : SpecialLinearGroup (Fin d) ℝ) :
          Matrix (Fin d) (Fin d) ℝ)
        (g.trans + (g.linear : Matrix (Fin d) (Fin d) ℝ).mulVec h.trans) =
      affineSLMatrix (g.linear : Matrix (Fin d) (Fin d) ℝ) g.trans *
        affineSLMatrix (h.linear : Matrix (Fin d) (Fin d) ℝ) h.trans
    rw [affineSLMatrix_mul, sl_coe_mul])

/-- The closed affine special linear subgroup $\mathrm{ASL}_d(\mathbb{R}) \le
\mathrm{GL}_{d+1}(\mathbb{R})$. -/
def affineSLSubgroup (d : ℕ) : Subgroup (GL (Fin (d + 1)) ℝ) :=
  (affineSLToGL d).range

private lemma mem_affineSLSubgroup_iff {d : ℕ} {u : GL (Fin (d + 1)) ℝ} :
    u ∈ affineSLSubgroup d ↔
      (∀ j : Fin d, u.1 (Fin.last d) j.castSucc = 0) ∧
      u.1 (Fin.last d) (Fin.last d) = 1 ∧
      (Matrix.of fun i j : Fin d ↦ u.1 i.castSucc j.castSucc).det = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun j ↦ by simp [affineSLToGL], by simp [affineSLToGL], ?_⟩
    have hmat : (Matrix.of fun i j : Fin d ↦
        (affineSLToGL d g).1 i.castSucc j.castSucc) =
        (g.linear : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; simp [affineSLToGL]
    rw [hmat]
    exact g.linear.2
  · rintro ⟨hbot, hlast, hdet⟩
    refine ⟨⟨⟨Matrix.of fun i j : Fin d ↦ u.1 i.castSucc j.castSucc, hdet⟩,
      fun i ↦ u.1 i.castSucc (Fin.last d)⟩, Units.ext ?_⟩
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [affineSLToGL, hlast]
    · simp [affineSLToGL, hbot]
    · simp [affineSLToGL]
    · simp [affineSLToGL]

private lemma continuous_entry_linftyOp {m n : Type*} [Fintype m] [Fintype n]
    (i : m) (j : n) :
    @Continuous (Matrix m n ℝ) ℝ (Matrix.linftyOpTopologicalSpace m n ℝ) _
      (fun A ↦ A i j) := by
  rw [Matrix.linftyOpTopologicalSpace_eq m n ℝ]
  exact Continuous.matrix_elem continuous_id i j

private lemma continuous_to_linftyOp {X m n : Type*} [TopologicalSpace X]
    [Fintype m] [Fintype n] {f : X → Matrix m n ℝ}
    (hf : ∀ i j, Continuous fun x ↦ f x i j) :
    @Continuous X (Matrix m n ℝ) _ (Matrix.linftyOpTopologicalSpace m n ℝ) f := by
  rw [Matrix.linftyOpTopologicalSpace_eq m n ℝ]
  exact continuous_matrix hf

private lemma continuous_det_of_entries {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f : X → Matrix (Fin d) (Fin d) ℝ} (hf : ∀ i j, Continuous fun x ↦ f x i j) :
    Continuous (fun x ↦ (f x).det) :=
  (continuous_matrix hf).matrix_det

private lemma continuous_sl_of_entries {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f : X → SpecialLinearGroup (Fin d) ℝ}
    (hf : ∀ i j, Continuous fun x ↦ (f x : Matrix (Fin d) (Fin d) ℝ) i j) :
    Continuous f :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.mpr
    (continuous_matrix hf)

private lemma continuous_affineSL_lin_entry {d : ℕ} (i j : Fin d) :
    Continuous (fun g : AffineSL d ↦ (g.linear : Matrix (Fin d) (Fin d) ℝ) i j) :=
  Continuous.matrix_elem
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.comp
      (continuous_fst.comp (affineSLHomeomorphProd d).continuous)) i j

section EmbeddedLie

open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace ContMDiffMul.boundarylessManifold
  LieGroup.minSmoothness_of_isRCLikeNormedField

/-- `affineSLSubgroup d` is closed in `GL (Fin (d + 1)) ℝ`. -/
theorem isClosed_affineSLSubgroup (d : ℕ) :
    IsClosed (affineSLSubgroup d : Set (GL (Fin (d + 1)) ℝ)) := by
  have hent : ∀ i j : Fin (d + 1),
      Continuous (fun u : GL (Fin (d + 1)) ℝ ↦
        (u : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i j) := fun i j ↦
    (continuous_entry_linftyOp i j).comp Units.continuous_val
  have hset : (affineSLSubgroup d : Set (GL (Fin (d + 1)) ℝ)) =
      (⋂ j : Fin d, {u | u.1 (Fin.last d) j.castSucc = 0}) ∩
      {u | u.1 (Fin.last d) (Fin.last d) = 1} ∩
      {u | (Matrix.of fun i j : Fin d ↦ u.1 i.castSucc j.castSucc).det = 1} := by
    ext u
    simp only [SetLike.mem_coe, mem_affineSLSubgroup_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, and_assoc]
  rw [hset]
  refine ((isClosed_iInter fun j ↦ isClosed_eq (hent _ _) continuous_const).inter
    (isClosed_eq (hent _ _) continuous_const)).inter ?_
  exact isClosed_eq
    (continuous_det_of_entries fun i j : Fin d ↦ hent i.castSucc j.castSucc) continuous_const

/-- Model vector space of `AffineSL d`, given by the embedded Lie subalgebra of
`affineSLSubgroup d` inside `M_{d+1}(ℝ)`. -/
noncomputable abbrev affineSLLieModel (d : ℕ) :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) (affineSLSubgroup d)).toSubmodule

/-- Embedded Lie subgroup data for `affineSLSubgroup d` inside `GL (Fin (d + 1)) ℝ`. -/
noncomputable def affineSLEmbeddedData (d : ℕ) : TauCeti.Lie.EmbeddedLieSubgroupData
    𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (affineSLSubgroup d) (affineSLLieModel d) :=
  TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed
    (I := 𝓘(ℝ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) (isClosed_affineSLSubgroup d)

/-- Canonical homeomorphism `AffineSL d ≃ₜ affineSLSubgroup d`. -/
noncomputable def affineSLToSubgroupHomeomorph (d : ℕ) :
    AffineSL d ≃ₜ affineSLSubgroup d where
  toFun g := ⟨affineSLToGL d g, ⟨g, rfl⟩⟩
  invFun u :=
    ⟨⟨Matrix.of fun i j : Fin d ↦ u.1.1 i.castSucc j.castSucc,
        (mem_affineSLSubgroup_iff.mp u.2).2.2⟩,
      fun i ↦ u.1.1 i.castSucc (Fin.last d)⟩
  left_inv g := by
    refine AffineSL.ext (Subtype.ext (Matrix.ext fun i j ↦ ?_)) (funext fun i ↦ ?_)
    · simp [affineSLToGL]
    · simp [affineSLToGL]
  right_inv u := by
    refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
    obtain ⟨hbot, hlast, _⟩ := mem_affineSLSubgroup_iff.mp u.2
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [affineSLToGL, hlast]
    · simp [affineSLToGL, hbot]
    · simp [affineSLToGL]
    · simp [affineSLToGL]
  continuous_toFun := by
    have hmat : Continuous (fun g : AffineSL d ↦
        affineSLMatrix (g.linear : Matrix (Fin d) (Fin d) ℝ) g.trans) := by
      refine continuous_to_linftyOp fun i j ↦ ?_
      have htr : Continuous (fun g : AffineSL d ↦ g.trans) :=
        continuous_snd.comp (affineSLHomeomorphProd d).continuous
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa using (continuous_const : Continuous fun _ : AffineSL d ↦ (1 : ℝ))
      · simpa using (continuous_const : Continuous fun _ : AffineSL d ↦ (0 : ℝ))
      · simp only [affineSLMatrix_castSucc_last]
        exact (continuous_apply i').comp htr
      · simp only [affineSLMatrix_castSucc_castSucc]
        exact continuous_affineSL_lin_entry i' j'
    have hinv_mat : Continuous (fun g : AffineSL d ↦
        affineSLMatrix ((g.linear⁻¹ : SpecialLinearGroup (Fin d) ℝ) :
            Matrix (Fin d) (Fin d) ℝ)
          (-((g.linear⁻¹ : SpecialLinearGroup (Fin d) ℝ) :
            Matrix (Fin d) (Fin d) ℝ).mulVec g.trans)) :=
      hmat.comp continuous_inv
    have hgl : Continuous (affineSLToGL d) :=
      Units.continuous_iff.mpr ⟨hmat, hinv_mat⟩
    exact hgl.subtype_mk _
  continuous_invFun := by
    have hent : ∀ i j : Fin (d + 1),
        Continuous (fun u : affineSLSubgroup d ↦
          (u.1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) i j) := fun i j ↦
      (continuous_entry_linftyOp i j).comp (Units.continuous_val.comp continuous_subtype_val)
    have hlin : Continuous (fun u : affineSLSubgroup d ↦
        (⟨Matrix.of fun i j : Fin d ↦ u.1.1 i.castSucc j.castSucc,
          (mem_affineSLSubgroup_iff.mp u.2).2.2⟩ : SpecialLinearGroup (Fin d) ℝ)) :=
      continuous_sl_of_entries fun i j : Fin d ↦ hent i.castSucc j.castSucc
    have htr : Continuous (fun u : affineSLSubgroup d ↦
        fun i : Fin d ↦ u.1.1 i.castSucc (Fin.last d)) :=
      continuous_pi fun i ↦ hent i.castSucc (Fin.last d)
    exact (affineSLHomeomorphProd d).isInducing.continuous_iff.mpr (hlin.prodMk htr)

/-- Embedded charts on `affineSLSubgroup d` inherited from `GL (Fin (d + 1)) ℝ`. -/
noncomputable instance instChartedSpaceAffineSLSubgroup (d : ℕ) :
    ChartedSpace (affineSLLieModel d) (affineSLSubgroup d) :=
  (affineSLEmbeddedData d).chartedSpace

/-- Embedded $C^\infty$ real Lie group structure on `affineSLSubgroup d`. -/
noncomputable instance instLieGroupAffineSLSubgroup (d : ℕ) :
    LieGroup 𝓘(ℝ, affineSLLieModel d) ∞ (affineSLSubgroup d) :=
  (affineSLEmbeddedData d).lieGroup

/-- Canonical smooth manifold charts on `AffineSL d` pulled back from `affineSLSubgroup d`. -/
noncomputable instance instChartedSpaceAffineSL (d : ℕ) :
    ChartedSpace (affineSLLieModel d) (AffineSL d) :=
  (affineSLToSubgroupHomeomorph d).isLocalHomeomorph.chartedSpaceComap

/-- Canonical $C^\infty$ real Lie group structure on `AffineSL d`. -/
noncomputable instance instLieGroupAffineSL (d : ℕ) :
    LieGroup 𝓘(ℝ, affineSLLieModel d) ∞ (AffineSL d) :=
  (affineSLToSubgroupHomeomorph d).isLocalHomeomorph.lieGroup_chartedSpaceComap
    fun g h ↦ Subtype.ext (map_mul (affineSLToGL d) g h)

end EmbeddedLie

end BlockEmbedding

/-! ### 3. Integral Lattice $\mathrm{ASL}_d(\mathbb{Z})$ and Finite-Covolume Haar Measure -/

section AffineSLLattice

/-- The integral affine subgroup $\mathrm{ASL}_d(\mathbb{Z}) =
\mathrm{SL}_d(\mathbb{Z}) \ltimes \mathbb{Z}^d \le \mathrm{ASL}_d(\mathbb{R})$. -/
def affineSLIntSubgroup (d : ℕ) : Subgroup (AffineSL d) where
  carrier := {g : AffineSL d |
    g.linear ∈ Dynamics.specialLinearIntSubgroup d ∧ ∀ i : Fin d, ∃ m : ℤ, g.trans i = m}
  one_mem' := ⟨(Dynamics.specialLinearIntSubgroup d).one_mem, fun _ ↦ ⟨0, by simp⟩⟩
  mul_mem' {g h} hg hh := by
    refine ⟨(Dynamics.specialLinearIntSubgroup d).mul_mem hg.1 hh.1, fun i ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := (Dynamics.mem_specialLinearIntSubgroup_iff g.linear).mp hg.1
    choose mg hmg using hg.2
    choose mh hmh using hh.2
    refine ⟨mg i + ∑ j : Fin d, γ.1 i j * mh j, ?_⟩
    simp only [affineSL_mul_trans, Pi.add_apply, Matrix.mulVec, dotProduct, hmg, hmh]
    rw [← hγ]
    push_cast
    rfl
  inv_mem' {g} hg := by
    refine ⟨(Dynamics.specialLinearIntSubgroup d).inv_mem hg.1, fun i ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := (Dynamics.mem_specialLinearIntSubgroup_iff g.linear⁻¹).mp
      ((Dynamics.specialLinearIntSubgroup d).inv_mem hg.1)
    choose mg hmg using hg.2
    refine ⟨-(∑ j : Fin d, γ.1 i j * mg j), ?_⟩
    simp only [affineSL_inv_trans, Pi.neg_apply, Matrix.mulVec, dotProduct, hmg]
    rw [← hγ]
    push_cast
    rfl

theorem mem_affineSLIntSubgroup_iff {d : ℕ} {g : AffineSL d} :
    g ∈ affineSLIntSubgroup d ↔
      g.linear ∈ Dynamics.specialLinearIntSubgroup d ∧
        ∀ i : Fin d, ∃ m : ℤ, g.trans i = m :=
  Iff.rfl

private lemma discreteTopology_affineSLIntSubgroup (d : ℕ) :
    DiscreteTopology (affineSLIntSubgroup d) := by
  have _ : DiscreteTopology (Dynamics.specialLinearIntSubgroup d) :=
    Dynamics.discreteTopology_specialLinearIntSubgroup d
  have hopen1 : IsOpen ({(1 : Dynamics.specialLinearIntSubgroup d)} :
      Set (Dynamics.specialLinearIntSubgroup d)) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen1
  obtain ⟨U₁, hU₁_open, hU₁_eq⟩ := hopen1
  let U₂ : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  have hU₂_open : IsOpen U₂ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  let V : Set (AffineSL d) := (affineSLHomeomorphProd d) ⁻¹' (U₁ ×ˢ U₂)
  have hV_open : IsOpen V :=
    (hU₁_open.prod hU₂_open).preimage (affineSLHomeomorphProd d).continuous
  have hsingle : (Subtype.val : affineSLIntSubgroup d → AffineSL d) ⁻¹' V = {1} := by
    ext ⟨g, hg⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, V,
      affineSLHomeomorphProd_apply, Set.mem_prod, U₂, Set.mem_univ_pi, Set.mem_Ioo]
    constructor
    · rintro ⟨hg₁, hg₂⟩
      have hlin1 : g.linear = 1 := by
        have hmem : (⟨g.linear, hg.1⟩ : Dynamics.specialLinearIntSubgroup d) ∈
            Subtype.val ⁻¹' U₁ := hg₁
        rw [hU₁_eq] at hmem; exact congrArg Subtype.val hmem
      have htr0 : g.trans = 0 := by
        ext i; obtain ⟨m, hm⟩ := hg.2 i; have hlt := hg₂ i; rw [hm] at hlt
        have hm0 : m = 0 := by
          have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
          have h2 : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
          omega
        rw [hm, hm0, Int.cast_zero, Pi.zero_apply]
      exact AffineSL.ext hlin1 htr0
    · rintro rfl
      refine ⟨?_, fun _ ↦ by simp; norm_num⟩
      have h1 : (1 : Dynamics.specialLinearIntSubgroup d) ∈ Subtype.val ⁻¹' U₁ := by
        rw [hU₁_eq]; rfl
      exact h1
  exact discreteTopology_of_isOpen_singleton_one
    (hsingle ▸ hV_open.preimage continuous_subtype_val)

private lemma countable_affineSLIntSubgroup (d : ℕ) : Countable (affineSLIntSubgroup d) := by
  let f : affineSLIntSubgroup d → SpecialLinearGroup (Fin d) ℤ × (Fin d → ℤ) := fun g ↦
    ((Dynamics.mem_specialLinearIntSubgroup_iff g.1.linear).mp
        (mem_affineSLIntSubgroup_iff.mp g.2).1 |>.choose,
      fun i ↦ ((mem_affineSLIntSubgroup_iff.mp g.2).2 i).choose)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 : (f a).1 = (f b).1 := congrArg Prod.fst hab
    have h2 : (f a).2 = (f b).2 := congrArg Prod.snd hab
    refine Subtype.ext (AffineSL.ext ?_ ?_)
    · have ha := (Dynamics.mem_specialLinearIntSubgroup_iff a.1.linear).mp
        (mem_affineSLIntSubgroup_iff.mp a.2).1 |>.choose_spec
      have hb := (Dynamics.mem_specialLinearIntSubgroup_iff b.1.linear).mp
        (mem_affineSLIntSubgroup_iff.mp b.2).1 |>.choose_spec
      rw [← ha, ← hb]
      exact congrArg (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) h1
    · ext i
      have ha := ((mem_affineSLIntSubgroup_iff.mp a.2).2 i).choose_spec
      have hb := ((mem_affineSLIntSubgroup_iff.mp b.2).2 i).choose_spec
      have hi : ((mem_affineSLIntSubgroup_iff.mp a.2).2 i).choose =
          ((mem_affineSLIntSubgroup_iff.mp b.2).2 i).choose := congrFun h2 i
      rw [ha, hb, hi]
  exact hf_inj.countable

private lemma volume_preimage_affine_sl {d : ℕ} (A : SpecialLinearGroup (Fin d) ℝ)
    (v : Fin d → ℝ) (s : Set (Fin d → ℝ)) :
    (volume : Measure (Fin d → ℝ))
        ((fun w ↦ v + (A : Matrix (Fin d) (Fin d) ℝ).mulVec w) ⁻¹' s) =
      (volume : Measure (Fin d → ℝ)) s := by
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    Matrix.toLin' (A : Matrix (Fin d) (Fin d) ℝ)
  have hdet : LinearMap.det f = 1 := by rw [LinearMap.det_toLin']; exact A.2
  have hpre : (fun w ↦ v + (A : Matrix (Fin d) (Fin d) ℝ).mulVec w) ⁻¹' s =
      f ⁻¹' ((v + ·) ⁻¹' s) := by ext w; rfl
  rw [hpre, Measure.addHaar_preimage_linearMap volume (by rw [hdet]; exact one_ne_zero),
    hdet, inv_one, abs_one, ENNReal.ofReal_one, one_mul, measure_preimage_add]

/-- **Finite-covolume lattice structure of $\mathrm{ASL}_d(\mathbb{Z})$**: for every $d \ge 1$,
`AffineSL d` admits a regular left Haar measure `μASL` for which `affineSLIntSubgroup d` is a
finite-covolume measure lattice. -/
theorem exists_haar_isMeasureLattice_affineSLIntSubgroup {d : ℕ} (hd : 1 ≤ d) :
    ∃ (μASL : Measure (AffineSL d)),
      μASL.IsHaarMeasure ∧ μASL.Regular ∧ (affineSLIntSubgroup d).IsMeasureLattice μASL := by
  obtain ⟨μSL, hSL_haar, hSL_reg, hSL_lat⟩ :=
    Dynamics.borelHarishChandra_specialLinearIntLattice hd
  let _ : MeasurableSpace (SpecialLinearGroup (Fin d) ℝ) :=
    Dynamics.instMeasurableSpaceSpecialLinearGroup d
  have _ : BorelSpace (SpecialLinearGroup (Fin d) ℝ) :=
    Dynamics.instBorelSpaceSpecialLinearGroup d
  have _ : Countable (Dynamics.specialLinearIntSubgroup d) := hSL_lat.countable
  let e := affineSLHomeomorphProd d
  let μP : Measure (SpecialLinearGroup (Fin d) ℝ × (Fin d → ℝ)) :=
    μSL.prod (volume : Measure (Fin d → ℝ))
  let μASL : Measure (AffineSL d) := Measure.map e.symm μP
  have he_meas : MeasurableEmbedding e.symm := e.symm.measurableEmbedding
  have hμASL_apply : ∀ {s : Set (AffineSL d)}, MeasurableSet s →
      μASL s = μP (e.symm ⁻¹' s) :=
    fun hs ↦ Measure.map_apply e.symm.continuous.measurable hs
  have hμP_left : ∀ (A : SpecialLinearGroup (Fin d) ℝ) (v : Fin d → ℝ)
      {S : Set (SpecialLinearGroup (Fin d) ℝ × (Fin d → ℝ))}, MeasurableSet S →
      μP ((fun p : SpecialLinearGroup (Fin d) ℝ × (Fin d → ℝ) ↦
          (A * p.1, v + (A : Matrix (Fin d) (Fin d) ℝ).mulVec p.2)) ⁻¹' S) = μP S := by
    intro A v S hS
    have hcont : Continuous (fun p : SpecialLinearGroup (Fin d) ℝ × (Fin d → ℝ) ↦
        (A * p.1, v + (A : Matrix (Fin d) (Fin d) ℝ).mulVec p.2)) := by
      refine (continuous_const.mul continuous_fst).prodMk (continuous_const.add ?_)
      refine continuous_pi fun i ↦ ?_
      change Continuous (fun p : SpecialLinearGroup (Fin d) ℝ × (Fin d → ℝ) ↦
        ∑ j : Fin d, (A : Matrix (Fin d) (Fin d) ℝ) i j * p.2 j)
      have hvj : ∀ j : Fin d,
          Continuous (fun p : SpecialLinearGroup (Fin d) ℝ × (Fin d → ℝ) ↦ p.2 j) :=
        fun j ↦ (continuous_apply j).comp continuous_snd
      fun_prop
    rw [Measure.prod_apply (hS.preimage hcont.measurable), Measure.prod_apply hS]
    have hinner : ∀ B : SpecialLinearGroup (Fin d) ℝ,
        (volume : Measure (Fin d → ℝ))
            (Prod.mk B ⁻¹' ((fun p : SpecialLinearGroup (Fin d) ℝ × (Fin d → ℝ) ↦
              (A * p.1, v + (A : Matrix (Fin d) (Fin d) ℝ).mulVec p.2)) ⁻¹' S)) =
          (volume : Measure (Fin d → ℝ)) (Prod.mk (A * B) ⁻¹' S) := fun B ↦
      volume_preimage_affine_sl A v (Prod.mk (A * B) ⁻¹' S)
    simp_rw [hinner]
    exact lintegral_mul_left_eq_self
      (fun B ↦ (volume : Measure (Fin d → ℝ)) (Prod.mk B ⁻¹' S)) A
  have hμASL_inv : μASL.IsMulLeftInvariant := ⟨fun g ↦ by
    refine Measure.ext fun s hs ↦ ?_
    have hmul_cont : Continuous (fun x : AffineSL d ↦ g * x) := continuous_const.mul continuous_id
    rw [Measure.map_apply hmul_cont.measurable hs,
      hμASL_apply (hs.preimage hmul_cont.measurable), hμASL_apply hs]
    have hpre : e.symm ⁻¹' ((g * ·) ⁻¹' s) =
        (fun p : SpecialLinearGroup (Fin d) ℝ × (Fin d → ℝ) ↦
          (g.linear * p.1, g.trans + (g.linear : Matrix (Fin d) (Fin d) ℝ).mulVec p.2)) ⁻¹'
            (e.symm ⁻¹' s) := by
      ext ⟨B, w⟩; simp only [Set.mem_preimage, e, affineSLHomeomorphProd_symm_apply]; rfl
    rw [hpre]; exact hμP_left g.linear g.trans (hs.preimage e.symm.continuous.measurable)⟩
  have hμASL_comp : IsFiniteMeasureOnCompacts μASL := ⟨fun K hK ↦ by
    rw [Measure.map_apply_of_aemeasurable e.symm.continuous.measurable.aemeasurable
      hK.measurableSet]
    exact (e.symm.isCompact_preimage.mpr hK).measure_lt_top⟩
  have hμASL_open : μASL.IsOpenPosMeasure := ⟨fun U hU hne ↦ by
    rw [hμASL_apply hU.measurableSet]; obtain ⟨x, hx⟩ := hne
    exact (hU.preimage e.symm.continuous).measure_ne_zero μP
      ⟨e x, by simpa [Set.mem_preimage] using hx⟩⟩
  have hμASL_haar : μASL.IsHaarMeasure := ⟨⟩
  have hμASL_reg : μASL.Regular := inferInstance
  have hdisc : DiscreteTopology (affineSLIntSubgroup d) := discreteTopology_affineSLIntSubgroup d
  have hcount : Countable (affineSLIntSubgroup d) := countable_affineSLIntSubgroup d
  obtain ⟨FSL, hFSL⟩ := hSL_lat.hasFundamentalDomain
  let S_SL : Set (SpecialLinearGroup (Fin d) ℝ) := toMeasurable μSL FSL
  have hS_SL_meas : MeasurableSet S_SL := measurableSet_toMeasurable μSL FSL
  have hS_SL_ne : μSL S_SL ≠ ⊤ := by
    rw [measure_toMeasurable, ← hFSL.covolume_eq_volume μSL]; exact hSL_lat.covolume_ne_top
  let I : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1
  have hI_meas : MeasurableSet I := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hI_vol : (volume : Measure (Fin d → ℝ)) I = 1 := by
    rw [volume_pi_pi]; simp [Real.volume_Ico]
  let S : Set (AffineSL d) := e.symm '' (S_SL ×ˢ I)
  have hS_meas : MeasurableSet S := he_meas.measurableSet_image.mpr (hS_SL_meas.prod hI_meas)
  have hS_ne : μASL S ≠ ⊤ := by
    rw [hμASL_apply hS_meas, Set.preimage_image_eq _ e.symm.injective,
      Measure.prod_prod, hI_vol, mul_one]
    exact hS_SL_ne
  have hcov_meas :
      MeasurableSet {x : AffineSL d | ∃ γ : affineSLIntSubgroup d, γ • x ∈ S} := by
    have hunion : {x : AffineSL d | ∃ γ : affineSLIntSubgroup d, γ • x ∈ S} =
        ⋃ γ : affineSLIntSubgroup d, (fun x ↦ (γ : AffineSL d) * x) ⁻¹' S := by
      ext x; simp [Subgroup.smul_def]
    rw [hunion]
    exact MeasurableSet.iUnion fun γ ↦
      hS_meas.preimage (continuous_const.mul continuous_id).measurable
  have hcov : ∀ᵐ x ∂μASL, ∃ γ : affineSLIntSubgroup d, γ • x ∈ S := by
    rw [ae_map_iff e.symm.continuous.measurable.aemeasurable hcov_meas]
    have hSL_cov :
        ∀ᵐ B ∂μSL, ∃ γ : Dynamics.specialLinearIntSubgroup d, γ • B ∈ FSL :=
      hFSL.ae_covers
    have hprod_cov : ∀ᵐ p : SpecialLinearGroup (Fin d) ℝ × (Fin d → ℝ) ∂μP,
        ∃ γ : Dynamics.specialLinearIntSubgroup d, γ • p.1 ∈ FSL :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hSL_cov
    filter_upwards [hprod_cov] with ⟨B, w⟩ ⟨⟨γ, hγ⟩, hγB⟩
    let m : Fin d → ℤ := fun i ↦ -⌊((γ : Matrix (Fin d) (Fin d) ℝ).mulVec w) i⌋
    let γAff : affineSLIntSubgroup d :=
      ⟨⟨γ, fun i ↦ (m i : ℝ)⟩, hγ, fun i ↦ ⟨m i, rfl⟩⟩
    refine ⟨γAff, ⟨(γ * B,
      fun i ↦ (m i : ℝ) + ((γ : Matrix (Fin d) (Fin d) ℝ).mulVec w) i),
      ⟨subset_toMeasurable μSL FSL hγB, ?_⟩, rfl⟩⟩
    intro i _; simp only [Set.mem_Ico, m, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (((γ : Matrix (Fin d) (Fin d) ℝ).mulVec w) i)],
      by linarith [Int.lt_floor_add_one (((γ : Matrix (Fin d) (Fin d) ℝ).mulVec w) i)]⟩
  have hfree :
      (TauCeti.freeLocus (affineSLIntSubgroup d) (AffineSL d) : Set (AffineSL d))ᶜ = ∅ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not,
      SetLike.mem_coe, TauCeti.mem_freeLocus, Subgroup.eq_bot_iff_forall]
    intro γ hγ; exact Subtype.ext (mul_eq_right.mp (MulAction.mem_stabilizer_iff.mp hγ))
  obtain ⟨F, hF_meas, hF_disj, hF⟩ :=
    μASL.exists_isFundamentalDomain_of_properlyDiscontinuousSMul (G := affineSLIntSubgroup d)
      (by rw [hfree, measure_empty])
  have hfd : HasFundamentalDomain (affineSLIntSubgroup d) (AffineSL d) μASL := ⟨F, hF⟩
  have hsmul_inv : SMulInvariantMeasure (affineSLIntSubgroup d) (AffineSL d) μASL :=
    ⟨fun γ _ _ ↦ measure_preimage_mul μASL (γ : AffineSL d) _⟩
  have hcov_pos : 0 < covolume (affineSLIntSubgroup d) (AffineSL d) μASL :=
    MeasureTheory.covolume_pos (G := affineSLIntSubgroup d) (α := AffineSL d) (μ := μASL)
      (NeZero.ne μASL)
  have hF_le : μASL F ≤ μASL S := by
    have hF_ae_sub :
        F ≤ᵐ[μASL] ⋃ γ : affineSLIntSubgroup d, F ∩ (γ : AffineSL d)⁻¹ • S := by
      filter_upwards [hcov] with x ⟨γ, hγx⟩ hx
      exact Set.mem_iUnion.mpr ⟨γ, hx, (γ : AffineSL d) * x, hγx, by simp⟩
    have hsmul_inter : ∀ γ : affineSLIntSubgroup d,
        (γ : AffineSL d) • (F ∩ (γ : AffineSL d)⁻¹ • S) = (γ • F) ∩ S := by
      intro γ; ext y; simp only [Set.mem_smul_set, Set.mem_inter_iff, Subgroup.smul_def]
      constructor
      · rintro ⟨x, ⟨hxF, ⟨s, hsS, hxs⟩⟩, rfl⟩
        refine ⟨⟨x, hxF, rfl⟩, ?_⟩
        rw [← hxs, smul_eq_mul, smul_eq_mul, mul_inv_cancel_left]; exact hsS
      · rintro ⟨⟨x, hxF, rfl⟩, hγxS⟩
        exact ⟨x, ⟨hxF, ⟨(γ : AffineSL d) * x, hγxS, by simp⟩⟩, rfl⟩
    have hdisj_inter : Pairwise fun γ₁ γ₂ : affineSLIntSubgroup d ↦
        Disjoint ((γ₁ • F) ∩ S) ((γ₂ • F) ∩ S) :=
      fun γ₁ γ₂ hne ↦ (hF_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas_inter :
        ∀ γ : affineSLIntSubgroup d, MeasurableSet ((γ • F) ∩ S) := fun γ ↦
      (hF_meas.const_smul γ).inter hS_meas
    calc μASL F
        ≤ μASL (⋃ γ : affineSLIntSubgroup d, F ∩ (γ : AffineSL d)⁻¹ • S) :=
          measure_mono_ae hF_ae_sub
      _ ≤ ∑' γ : affineSLIntSubgroup d, μASL (F ∩ (γ : AffineSL d)⁻¹ • S) :=
          measure_iUnion_le _
      _ = ∑' γ : affineSLIntSubgroup d, μASL ((γ • F) ∩ S) :=
          tsum_congr fun γ ↦ by rw [← hsmul_inter γ, measure_smul]
      _ = μASL (⋃ γ : affineSLIntSubgroup d, (γ • F) ∩ S) :=
          (measure_iUnion hdisj_inter hmeas_inter).symm
      _ ≤ μASL S := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
  have hcov_ne_top : covolume (affineSLIntSubgroup d) (AffineSL d) μASL ≠ ⊤ := by
    rw [hF.covolume_eq_volume μASL]
    exact ne_top_of_le_ne_top hS_ne hF_le
  refine ⟨μASL, hμASL_haar, hμASL_reg, ?_⟩
  exact (Subgroup.isMeasureLattice_iff (affineSLIntSubgroup d) μASL).mpr
    ⟨hdisc, hcount, hfd, hcov_pos.ne', hcov_ne_top⟩

/-- `affineSLIntSubgroup d` is a closed subgroup of `AffineSL d`. -/
instance instIsClosedAffineSLIntSubgroup (d : ℕ) :
    IsClosed (affineSLIntSubgroup d : Set (AffineSL d)) := by
  have _ : DiscreteTopology (affineSLIntSubgroup d) := discreteTopology_affineSLIntSubgroup d
  exact Subgroup.isClosed_of_discreteTopology

/-- The homogeneous quotient `AffineSL d ⧸ affineSLIntSubgroup d` is Hausdorff. -/
instance instT2SpaceAffineSLQuotient (d : ℕ) :
    T2Space (AffineSL d ⧸ affineSLIntSubgroup d) :=
  QuotientGroup.instT2Space

/-- The homogeneous quotient `AffineSL d ⧸ affineSLIntSubgroup d` is second-countable. -/
instance instSecondCountableAffineSLQuotient (d : ℕ) :
    SecondCountableTopology (AffineSL d ⧸ affineSLIntSubgroup d) :=
  (IsOpenQuotientMap.of_isOpenMap_isQuotientMap QuotientGroup.isOpenMap_coe
    (QuotientGroup.isQuotientMap_mk _)).secondCountableTopology

/-- Canonical Borel measurable space on `AffineSL d ⧸ affineSLIntSubgroup d`. -/
instance instMeasurableSpaceAffineSLQuotient (d : ℕ) :
    MeasurableSpace (AffineSL d ⧸ affineSLIntSubgroup d) :=
  borel (AffineSL d ⧸ affineSLIntSubgroup d)

instance instBorelSpaceAffineSLQuotient (d : ℕ) :
    BorelSpace (AffineSL d ⧸ affineSLIntSubgroup d) := ⟨rfl⟩

end AffineSLLattice

/-! ### 4. Closed $\mathrm{SL}_d(\mathbb{Z})$-Equivariant Torus Fiber Embedding -/

section TorusFiber

private lemma addCircle_coe_eq_coe_iff_int {a b : ℝ} :
    (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) ↔ ∃ m : ℤ, b - a = m := by
  rw [QuotientAddGroup.eq]
  simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one, neg_add_eq_sub]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩

/-- Closed $\mathrm{SL}_d(\mathbb{Z})$-equivariant embedding of the torus
$\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$ onto the identity fiber inside
$\mathrm{ASL}_d(\mathbb{R})/\mathrm{ASL}_d(\mathbb{Z})$, sending $[v] \mapsto (1, v)
\mathrm{ASL}_d(\mathbb{Z})$. -/
noncomputable def torusToAffineSLQuotient (d : ℕ) :
    (Fin d → AddCircle (1 : ℝ)) → AffineSL d ⧸ affineSLIntSubgroup d :=
  fun x ↦ QuotientGroup.mk ⟨1, fun i ↦ Quotient.out (x i)⟩

/-- Evaluation of `torusToAffineSLQuotient` on a coordinatewise lift `v : Fin d → ℝ`. -/
@[simp] theorem torusToAffineSLQuotient_coe (d : ℕ) (v : Fin d → ℝ) :
    torusToAffineSLQuotient d (fun i ↦ (v i : AddCircle (1 : ℝ))) =
      (QuotientGroup.mk ⟨1, v⟩ : AffineSL d ⧸ affineSLIntSubgroup d) := by
  unfold torusToAffineSLQuotient
  rw [QuotientGroup.eq, mem_affineSLIntSubgroup_iff]
  refine ⟨by simp, fun i ↦ ?_⟩
  have hq : ((Quotient.out (v i : AddCircle (1 : ℝ)) : ℝ) : AddCircle (1 : ℝ)) =
      (v i : AddCircle (1 : ℝ)) := Quotient.out_eq (v i : AddCircle (1 : ℝ))
  obtain ⟨m, hm⟩ := addCircle_coe_eq_coe_iff_int.mp hq
  refine ⟨m, ?_⟩
  simp only [affineSL_mul_trans, affineSL_inv_linear, affineSL_inv_trans, inv_one,
    sl_coe_one, Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply]
  linarith

/-- The torus fiber map `torusToAffineSLQuotient d` is continuous. -/
theorem continuous_torusToAffineSLQuotient (d : ℕ) :
    Continuous (torusToAffineSLQuotient d) := by
  let π : (Fin d → ℝ) → (Fin d → AddCircle (1 : ℝ)) :=
    Pi.map fun _ : Fin d ↦ (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))
  have hπ_cont : Continuous π :=
    continuous_pi fun i ↦ (QuotientAddGroup.continuous_mk).comp (continuous_apply i)
  have hπ_surj : Function.Surjective π := fun x ↦
    ⟨fun i ↦ Quotient.out (x i), funext fun i ↦ Quotient.out_eq (x i)⟩
  have hπ_open : IsOpenMap π :=
    IsOpenMap.piMap (fun _ ↦ QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ ↦ QuotientAddGroup.mk_surjective)
  have hπ_quot : IsQuotientMap π := hπ_open.isQuotientMap hπ_cont hπ_surj
  rw [hπ_quot.continuous_iff]
  have hcomp : torusToAffineSLQuotient d ∘ π = fun v : Fin d → ℝ ↦
      (QuotientGroup.mk ⟨1, v⟩ : AffineSL d ⧸ affineSLIntSubgroup d) :=
    funext fun v ↦ torusToAffineSLQuotient_coe d v
  rw [hcomp]
  have hmk : Continuous (fun v : Fin d → ℝ ↦ (⟨1, v⟩ : AffineSL d)) :=
    (affineSLHomeomorphProd d).isInducing.continuous_iff.mpr (continuous_const.prodMk continuous_id)
  exact QuotientGroup.continuous_mk.comp hmk

/-- The torus fiber map `torusToAffineSLQuotient d` is injective. -/
theorem injective_torusToAffineSLQuotient (d : ℕ) :
    Function.Injective (torusToAffineSLQuotient d) := by
  intro x y hxy
  let vx : Fin d → ℝ := fun i ↦ Quotient.out (x i)
  let vy : Fin d → ℝ := fun i ↦ Quotient.out (y i)
  have hx : x = fun i ↦ (vx i : AddCircle (1 : ℝ)) := funext fun i ↦ (Quotient.out_eq _).symm
  have hy : y = fun i ↦ (vy i : AddCircle (1 : ℝ)) := funext fun i ↦ (Quotient.out_eq _).symm
  rw [hx, hy, torusToAffineSLQuotient_coe, torusToAffineSLQuotient_coe, QuotientGroup.eq,
    mem_affineSLIntSubgroup_iff] at hxy
  rw [hx, hy]; ext i
  obtain ⟨m, hm⟩ := hxy.2 i
  refine addCircle_coe_eq_coe_iff_int.mpr ⟨m, ?_⟩
  simp only [affineSL_mul_trans, affineSL_inv_linear, affineSL_inv_trans, inv_one,
    sl_coe_one, Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply] at hm
  linarith

/-- The torus fiber embedding `torusToAffineSLQuotient d` is a closed topological embedding. -/
theorem isClosedEmbedding_torusToAffineSLQuotient (d : ℕ) :
    IsClosedEmbedding (torusToAffineSLQuotient d) :=
  (continuous_torusToAffineSLQuotient d).isClosedEmbedding (injective_torusToAffineSLQuotient d)

/-- $\mathrm{SL}_d(\mathbb{Z})$-equivariance of `torusToAffineSLQuotient d`. -/
theorem torusToAffineSLQuotient_smul (d : ℕ) (γ : SpecialLinearGroup (Fin d) ℤ)
    (x : Fin d → AddCircle (1 : ℝ)) :
    torusToAffineSLQuotient d (γ • x) =
      (affineSLLinearHom d (slzToSLR d γ)) • torusToAffineSLQuotient d x := by
  let v : Fin d → ℝ := fun i ↦ Quotient.out (x i)
  have hx : x = fun i ↦ (v i : AddCircle (1 : ℝ)) := funext fun i ↦ (Quotient.out_eq _).symm
  have hact : γ • x = fun i ↦
      (((slzToSLR d γ : Matrix (Fin d) (Fin d) ℝ).mulVec v i : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hx]; ext i
    rw [slnTorus_smul_apply]
    simp only [Matrix.mulVec, dotProduct, slzToSLR_apply]
    rw [QuotientAddGroup.mk_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  rw [hact, torusToAffineSLQuotient_coe, hx, torusToAffineSLQuotient_coe]
  change (QuotientGroup.mk ⟨1, (slzToSLR d γ : Matrix (Fin d) (Fin d) ℝ).mulVec v⟩ :
      AffineSL d ⧸ affineSLIntSubgroup d) =
    QuotientGroup.mk (affineSLLinearHom d (slzToSLR d γ) * ⟨1, v⟩)
  rw [QuotientGroup.eq, mem_affineSLIntSubgroup_iff]
  refine ⟨?_, fun i ↦ ⟨0, ?_⟩⟩
  · simp only [affineSL_mul_linear, affineSL_inv_linear, affineSLLinearHom_linear,
      inv_one, one_mul, mul_one]
    exact (Dynamics.mem_specialLinearIntSubgroup_iff _).mpr
      ⟨γ, Subtype.ext (Matrix.ext fun i j ↦ by simp [slzToSLR_apply])⟩
  · simp only [affineSL_mul_trans, affineSL_inv_linear, affineSL_inv_trans,
      affineSLLinearHom_linear, affineSLLinearHom_trans, inv_one, sl_coe_one,
      Matrix.one_mulVec, zero_add, Pi.add_apply, Pi.neg_apply, neg_add_cancel, Int.cast_zero]

/-- Translation equivariance of `torusToAffineSLQuotient d` under the unipotent translation subgroup
`{(1, w) | w ∈ ℝ^d} ≤ AffineSL d`. -/
theorem torusToAffineSLQuotient_trans_smul (d : ℕ) (w : Fin d → ℝ)
    (x : Fin d → AddCircle (1 : ℝ)) :
    torusToAffineSLQuotient d (x + fun i ↦ (w i : AddCircle (1 : ℝ))) =
      (⟨1, w⟩ : AffineSL d) • torusToAffineSLQuotient d x := by
  let v : Fin d → ℝ := fun i ↦ Quotient.out (x i)
  have hx : x = fun i ↦ (v i : AddCircle (1 : ℝ)) := funext fun i ↦ (Quotient.out_eq _).symm
  have hadd : x + (fun i ↦ (w i : AddCircle (1 : ℝ))) =
      fun i ↦ (((w + v) i : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hx]; ext i; simp [Pi.add_apply, add_comm, QuotientAddGroup.mk_add]
  rw [hadd, torusToAffineSLQuotient_coe, hx, torusToAffineSLQuotient_coe]
  change (QuotientGroup.mk ⟨1, w + v⟩ : AffineSL d ⧸ affineSLIntSubgroup d) =
    QuotientGroup.mk (⟨1, w⟩ * ⟨1, v⟩)
  congr 1; refine AffineSL.ext (by simp) ?_
  simp only [affineSL_mul_trans, sl_coe_one, Matrix.one_mulVec]

/-- Characterization of the image of `torusToAffineSLQuotient d` in
`AffineSL d ⧸ affineSLIntSubgroup d`: a coset `g · ASL_d(ℤ)` lies in the torus fiber iff its
linear part lies in `SL_d(ℤ)`. -/
theorem mem_range_torusToAffineSLQuotient_iff {d : ℕ} {g : AffineSL d} :
    (QuotientGroup.mk g : AffineSL d ⧸ affineSLIntSubgroup d) ∈
        Set.range (torusToAffineSLQuotient d) ↔
      g.linear ∈ Dynamics.specialLinearIntSubgroup d := by
  constructor
  · rintro ⟨x, hx⟩
    let v : Fin d → ℝ := fun i ↦ Quotient.out (x i)
    have hxv : x = fun i ↦ (v i : AddCircle (1 : ℝ)) :=
      funext fun i ↦ (Quotient.out_eq _).symm
    rw [hxv, torusToAffineSLQuotient_coe, QuotientGroup.eq, mem_affineSLIntSubgroup_iff] at hx
    simpa only [affineSL_mul_linear, affineSL_inv_linear, inv_one, one_mul] using hx.1
  · intro hlin
    refine ⟨fun i ↦ (g.trans i : AddCircle (1 : ℝ)), ?_⟩
    rw [torusToAffineSLQuotient_coe, QuotientGroup.eq, mem_affineSLIntSubgroup_iff]
    refine ⟨by simpa only [affineSL_mul_linear, affineSL_inv_linear, inv_one, one_mul] using hlin,
      fun i ↦ ⟨0, ?_⟩⟩
    simp only [affineSL_mul_trans, affineSL_inv_linear, affineSL_inv_trans, inv_one,
      sl_coe_one, Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply, neg_add_cancel, Int.cast_zero]

end TorusFiber

/-! ### 5. Closed Additive Subgroup Dichotomy and Finite-Orbit Rational-Torsion Descent -/

section ZariskiDescent

private lemma exists_sl_mulVec_single_zero {d : ℕ} (hd : 2 ≤ d)
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    ∃ g : SpecialLinearGroup (Fin d) ℝ,
      (g : Matrix (Fin d) (Fin d) ℝ).mulVec v = Pi.single ⟨0, by omega⟩ 1 := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by
    have := congrArg Fin.val h; simp [i0, i1] at this
  have hstep1 : ∃ g₁ : SpecialLinearGroup (Fin d) ℝ,
      ((g₁ : Matrix (Fin d) (Fin d) ℝ).mulVec v) i0 ≠ 0 := by
    by_cases hv0 : v i0 ≠ 0
    · exact ⟨1, by simpa [sl_coe_one] using hv0⟩
    · push Not at hv0
      obtain ⟨k, hvk⟩ : ∃ k : Fin d, v k ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      have h0k : i0 ≠ k := fun h ↦ hvk (h ▸ hv0)
      let t : TransvectionStruct (Fin d) ℝ := ⟨i0, k, h0k, 1⟩
      refine ⟨t.toSpecialLinearGroup, ?_⟩
      have hmul : ((t.toSpecialLinearGroup : Matrix (Fin d) (Fin d) ℝ).mulVec v) i0 =
          v i0 + v k := by
        change (Matrix.transvection i0 k (1 : ℝ)).mulVec v i0 = v i0 + v k
        simp only [Matrix.transvection, Matrix.mulVec, dotProduct, Matrix.add_apply,
          Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single i0]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hmul, hv0, zero_add]; exact hvk
  obtain ⟨g₁, hu0⟩ := hstep1
  let u : Fin d → ℝ := (g₁ : Matrix (Fin d) (Fin d) ℝ).mulVec v
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦
    if j = i0 then u i
    else if i = j then (if j = i1 then (u i0)⁻¹ else 1)
    else 0
  have hA_low : A.IsLowerTriangular := by
    intro i j hij
    have hilt : i < j := hij
    have hj0 : j ≠ i0 := fun hj ↦ Nat.not_lt_zero i.val (Fin.lt_def.mp (hj ▸ hilt))
    simp [A, hj0, ne_of_lt hilt]
  have hA_det : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular A hA_low]
    have hprod : ∏ i : Fin d, A i i = A i0 i0 * A i1 i1 := by
      rw [← Finset.prod_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d)))]
      · rw [Finset.prod_pair h01]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [A, hj.1, hj.2]
    rw [hprod]
    simp only [A, Matrix.of_apply, h01.symm, ↓reduceIte]
    exact mul_inv_cancel₀ hu0
  let gA : SpecialLinearGroup (Fin d) ℝ := ⟨A, hA_det⟩
  have hA_e0 : (gA : Matrix (Fin d) (Fin d) ℝ).mulVec (Pi.single i0 1) = u := by
    ext i
    simp only [gA, Matrix.mulVec, dotProduct, Matrix.of_apply, A]
    rw [Finset.sum_eq_single i0]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨gA⁻¹ * g₁, ?_⟩
  rw [sl_coe_mul, ← Matrix.mulVec_mulVec]
  change ((gA⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).mulVec u =
    Pi.single i0 1
  rw [← hA_e0, Matrix.mulVec_mulVec, ← sl_coe_mul, inv_mul_cancel,
    sl_coe_one, Matrix.one_mulVec]

private lemma exists_sl_mulVec_eq {d : ℕ} (hd : 2 ≤ d)
    {v w : Fin d → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : SpecialLinearGroup (Fin d) ℝ, (g : Matrix (Fin d) (Fin d) ℝ).mulVec v = w := by
  obtain ⟨gv, hgv⟩ := exists_sl_mulVec_single_zero hd hv
  obtain ⟨gw, hgw⟩ := exists_sl_mulVec_single_zero hd hw
  refine ⟨gw⁻¹ * gv, ?_⟩
  rw [sl_coe_mul, ← Matrix.mulVec_mulVec, hgv, ← hgw,
    Matrix.mulVec_mulVec, ← sl_coe_mul, inv_mul_cancel, sl_coe_one, Matrix.one_mulVec]

private lemma submodule_eq_bot_or_top_of_zariskiDense {d : ℕ} (hd : 2 ≤ d)
    {Γ : Subgroup (SpecialLinearGroup (Fin d) ℝ)} (hzar : IsZariskiDenseSL Γ)
    {V : Submodule ℝ (Fin d → ℝ)}
    (hV_inv : ∀ γ ∈ Γ, ∀ v ∈ V, (γ : Matrix (Fin d) (Fin d) ℝ).mulVec v ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  by_cases hbot : V = ⊥
  · exact Or.inl hbot
  · right
    by_contra htop
    obtain ⟨v₀, hv₀V, hv₀ne⟩ : ∃ v₀ ∈ V, v₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hbot (by
        ext v; simp only [Submodule.mem_bot ℝ]; exact ⟨hall v, fun hv ↦ hv ▸ V.zero_mem⟩)
    obtain ⟨w₀, hw₀V⟩ : ∃ w₀ : Fin d → ℝ, w₀ ∉ V := by
      by_contra hall; push Not at hall; exact htop (eq_top_iff.mpr fun v _ ↦ hall v)
    obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
    let proj : (Fin d → ℝ) →ₗ[ℝ] W := W.projectionOnto V hVW.symm
    have hproj_w₀ : (proj w₀ : Fin d → ℝ) ≠ 0 := by
      intro h0
      have hker : w₀ ∈ LinearMap.ker proj := Subtype.ext h0
      simp only [proj, Submodule.ker_projectionOnto] at hker
      exact hw₀V hker
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, (proj w₀ : Fin d → ℝ) i ≠ 0 := by
      by_contra hall; push Not at hall; exact hproj_w₀ (funext hall)
    let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i₀).comp (W.subtype.comp proj)
    have hφw₀ : φ w₀ ≠ 0 := hi₀
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ hφw₀ (h ▸ map_zero φ)
    have hφ_ker : ∀ v ∈ V, φ v = 0 := fun v hv ↦ by
      have hvker : v ∈ LinearMap.ker proj := by
        simp only [proj, Submodule.ker_projectionOnto]; exact hv
      simp [φ, LinearMap.mem_ker.mp hvker]
    let c : Fin d → ℝ := fun i ↦ φ (Pi.single i 1)
    have hφ_formula : ∀ u : Fin d → ℝ, φ u = ∑ i : Fin d, c i * u i := fun u ↦ by
      have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    let P : MvPolynomial (Fin d × Fin d) ℝ :=
      ∑ i : Fin d, ∑ j : Fin d, MvPolynomial.C (c i * v₀ j) * MvPolynomial.X (i, j)
    have hP_eval : ∀ g : SpecialLinearGroup (Fin d) ℝ,
        MvPolynomial.eval (fun p : Fin d × Fin d ↦ g.1 p.1 p.2) P =
          φ ((g : Matrix (Fin d) (Fin d) ℝ).mulVec v₀) := fun g ↦ by
      rw [hφ_formula]
      simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hP_zero_Γ : ∀ γ ∈ Γ,
        MvPolynomial.eval (fun p : Fin d × Fin d ↦ γ.1 p.1 p.2) P = 0 := fun γ hγ ↦ by
      rw [hP_eval]; exact hφ_ker _ (hV_inv γ hγ v₀ hv₀V)
    obtain ⟨g, hgv⟩ := exists_sl_mulVec_eq hd hv₀ne hw₀_ne
    have hg_zero := isZariskiDenseSL_iff.mp hzar P hP_zero_Γ g
    rw [hP_eval, hgv] at hg_zero
    exact hφw₀ hg_zero

/-- **Closed additive subgroup dichotomy**: for $d \ge 2$ and any Zariski-dense subgroup
$\Gamma \le \mathrm{SL}_d(\mathbb{R})$, every closed $\Gamma$-invariant additive subgroup
$W \le \mathbb{R}^d$ is either all of $\mathbb{R}^d$ or discrete. -/
theorem eq_top_or_discrete_of_closed_zariskiDense_invariant
    {d : ℕ} (hd : 2 ≤ d)
    {Γ : Subgroup (SpecialLinearGroup (Fin d) ℝ)} (hzar : IsZariskiDenseSL Γ)
    {W : AddSubgroup (Fin d → ℝ)} (hW_closed : IsClosed (W : Set (Fin d → ℝ)))
    (hW_inv : ∀ γ ∈ Γ, ∀ v ∈ W, (γ : Matrix (Fin d) (Fin d) ℝ).mulVec v ∈ W) :
    W = ⊤ ∨ DiscreteTopology W := by
  by_cases hdisc : DiscreteTopology W
  · exact Or.inr hdisc
  · left
    have hnot_iso : ∀ ε : ℝ, 0 < ε → ∃ w ∈ W, w ≠ 0 ∧ ‖w‖ < ε := by
      intro ε hε
      by_contra hall; push Not at hall
      have hsingle : (Subtype.val : W → (Fin d → ℝ)) ⁻¹' Metric.ball 0 ε = {0} := by
        ext ⟨w, hw⟩
        simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff,
          Subtype.ext_iff, ZeroMemClass.coe_zero]
        exact ⟨fun hlt ↦ by by_contra hne; linarith [hall w hw hne],
          fun h ↦ by simpa [h] using hε⟩
      exact hdisc (discreteTopology_of_isOpen_singleton_zero
        (hsingle ▸ Metric.isOpen_ball.preimage continuous_subtype_val))
    choose w hwW hwne hwnorm using
      fun n : ℕ ↦ hnot_iso _ (by positivity : (0 : ℝ) < 1 / (n + 1))
    let u : ℕ → (Fin d → ℝ) := fun n ↦ (‖w n‖)⁻¹ • w n
    have hu_sphere : ∀ n : ℕ, u n ∈ Metric.sphere (0 : Fin d → ℝ) 1 := fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr (hwne n)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hwne n))]
    obtain ⟨u₀, hu₀_sphere, φ, hφ_mono, hu_tendsto⟩ :=
      (isCompact_sphere (0 : Fin d → ℝ) 1).tendsto_subseq hu_sphere
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu₀_sphere
      exact zero_ne_one hu₀_sphere
    let V : Submodule ℝ (Fin d → ℝ) :=
      { carrier := {v : Fin d → ℝ | ∀ t : ℝ, t • v ∈ W}
        add_mem' := fun ha hb t ↦ by rw [smul_add]; exact W.add_mem (ha t) (hb t)
        zero_mem' := fun t ↦ by rw [smul_zero]; exact W.zero_mem
        smul_mem' := fun r _ ha t ↦ by rw [smul_smul]; exact ha (t * r) }
    have hV_inv : ∀ γ ∈ Γ, ∀ v ∈ V, (γ : Matrix (Fin d) (Fin d) ℝ).mulVec v ∈ V := by
      intro γ hγ v hv t
      rw [← Matrix.mulVec_smul]
      exact hW_inv γ hγ (t • v) (hv t)
    have hu₀_mem_V : u₀ ∈ V := by
      intro t
      let m : ℕ → ℤ := fun k ↦ ⌊t / ‖w (φ k)‖⌋
      have hseq_mem : ∀ k : ℕ, ((m k : ℝ) * ‖w (φ k)‖) • u (φ k) ∈ W := fun k ↦ by
        have hpos : ‖w (φ k)‖ ≠ 0 := norm_ne_zero_iff.mpr (hwne (φ k))
        have heq : ((m k : ℝ) * ‖w (φ k)‖) • u (φ k) = (m k) • w (φ k) := by
          simp only [u, smul_smul, mul_assoc, mul_inv_cancel₀ hpos, mul_one,
            Int.cast_smul_eq_zsmul ℝ]
        rw [heq]; exact W.zsmul_mem (hwW (φ k)) (m k)
      have hnorm_tendsto : Tendsto (fun k ↦ ‖w (φ k)‖) atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ le_of_lt (hwnorm (φ k)))
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      have hcoeff_tendsto : Tendsto (fun k ↦ (m k : ℝ) * ‖w (φ k)‖) atTop (𝓝 t) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa using tendsto_const_nhds.sub hnorm_tendsto) tendsto_const_nhds
          (fun k ↦ ?_) (fun k ↦ ?_)
        · have hpos : 0 < ‖w (φ k)‖ := norm_pos_iff.mpr (hwne (φ k))
          have hmul := mul_lt_mul_of_pos_right (Int.sub_one_lt_floor (t / ‖w (φ k)‖)) hpos
          rw [sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at hmul
          exact le_of_lt hmul
        · have hpos : 0 < ‖w (φ k)‖ := norm_pos_iff.mpr (hwne (φ k))
          have hmul := mul_le_mul_of_nonneg_right (Int.floor_le (t / ‖w (φ k)‖)) hpos.le
          rwa [div_mul_cancel₀ _ hpos.ne'] at hmul
      exact hW_closed.mem_of_tendsto (hcoeff_tendsto.smul hu_tendsto)
        (Eventually.of_forall hseq_mem)
    have hV_ne_bot : V ≠ ⊥ :=
      fun hbot ↦ hu₀_ne ((Submodule.mem_bot ℝ).mp (hbot ▸ hu₀_mem_V))
    have hV_top : V = ⊤ :=
      (submodule_eq_bot_or_top_of_zariskiDense hd hzar hV_inv).resolve_left hV_ne_bot
    ext v
    simp only [AddSubgroup.mem_top, iff_true]
    have hvV : v ∈ V := by rw [hV_top]; trivial
    simpa using hvV 1

private noncomputable def detMulSubOnePoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    MvPolynomial (Fin d × Fin d) ℝ :=
  Matrix.det (Matrix.of fun i j : Fin d ↦
    (∑ k : Fin d, MvPolynomial.C (A i k) * MvPolynomial.X (k, j)) -
      MvPolynomial.C ((1 : Matrix (Fin d) (Fin d) ℝ) i j))

private lemma eval_detMulSubOnePoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (g : SpecialLinearGroup (Fin d) ℝ) :
    MvPolynomial.eval (fun p : Fin d × Fin d ↦ g.1 p.1 p.2) (detMulSubOnePoly A) =
      (A * (g : Matrix (Fin d) (Fin d) ℝ) - 1).det := by
  unfold detMulSubOnePoly
  rw [RingHom.map_det]
  congr 1; ext i j
  simp [Matrix.mul_apply, map_sum, map_mul, map_sub]

private lemma dense_mvPolynomial_eval_ne_zero_sl {d : ℕ}
    (P : MvPolynomial (Fin d × Fin d) ℝ)
    (hne : ∃ g₀ : SpecialLinearGroup (Fin d) ℝ,
      MvPolynomial.eval (fun p : Fin d × Fin d ↦ g₀.1 p.1 p.2) P ≠ 0) :
    Dense {g : SpecialLinearGroup (Fin d) ℝ |
      MvPolynomial.eval (fun p : Fin d × Fin d ↦ g.1 p.1 p.2) P ≠ 0} := by
  let U : Set (SpecialLinearGroup (Fin d) ℝ) :=
    {g | MvPolynomial.eval (fun p : Fin d × Fin d ↦ g.1 p.1 p.2) P ≠ 0}
  let H : Subgroup (SpecialLinearGroup (Fin d) ℝ) :=
    { carrier := {h | ∀ g ∈ closure U, h * g ∈ closure U ∧ h⁻¹ * g ∈ closure U}
      one_mem' := fun g hg ↦ by simpa using hg
      mul_mem' := fun ha hb g hg ↦ ⟨by rw [mul_assoc]; exact (ha _ (hb g hg).1).1,
        by rw [_root_.mul_inv_rev, mul_assoc]; exact (hb _ (ha g hg).2).2⟩
      inv_mem' := fun ha g hg ↦ ⟨(ha g hg).2, by simpa using (ha g hg).1⟩ }
  have htrans_mem : ∀ (i j : Fin d) (hij : i ≠ j) (t₀ : ℝ)
      (g : SpecialLinearGroup (Fin d) ℝ), g ∈ closure U →
      (⟨i, j, hij, t₀⟩ : TransvectionStruct (Fin d) ℝ).toSpecialLinearGroup * g ∈
        closure U := by
    intro i j hij t₀ g hg
    let E : ℝ → SpecialLinearGroup (Fin d) ℝ :=
      fun t ↦ (⟨i, j, hij, t⟩ : TransvectionStruct (Fin d) ℝ).toSpecialLinearGroup
    have hE_cont : Continuous E := by
      refine continuous_sl_of_entries fun a b ↦ ?_
      change Continuous (fun t : ℝ ↦ (Matrix.transvection i j t) a b)
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      refine continuous_const.add ?_; split_ifs <;> fun_prop
    rw [mem_closure_iff]
    intro V hV_open hEgV
    have hpre_open : IsOpen ((E t₀ * ·) ⁻¹' V) :=
      hV_open.preimage (continuous_const.mul continuous_id)
    obtain ⟨x, hxV, hxU⟩ := mem_closure_iff.mp hg _ hpre_open hEgV
    let q : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C
      (fun p : Fin d × Fin d ↦
        if p.1 = i then Polynomial.C (x.1 i p.2) + Polynomial.C (x.1 j p.2) * Polynomial.X
        else Polynomial.C (x.1 p.1 p.2)) P
    have hq_eval : ∀ t : ℝ, Polynomial.eval t q =
        MvPolynomial.eval (fun p : Fin d × Fin d ↦ (E t * x).1 p.1 p.2) P := fun t ↦ by
      have hcomp : ∀ p : Fin d × Fin d,
          Polynomial.evalRingHom t
            (if p.1 = i then Polynomial.C (x.1 i p.2) + Polynomial.C (x.1 j p.2) * Polynomial.X
            else Polynomial.C (x.1 p.1 p.2)) = (E t * x).1 p.1 p.2 := by
        rintro ⟨a, b⟩
        have hmul : (E t * x).1 a b = x.1 a b + (if a = i then t * x.1 j b else 0) := by
          change (Matrix.transvection i j t * x.1) a b = _
          rw [Matrix.transvection, add_mul, Matrix.one_mul, Matrix.add_apply]
          congr 1
          rw [Matrix.mul_apply]
          by_cases ha : a = i
          · subst ha
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp only [ha, ↓reduceIte]
            exact Finset.sum_eq_zero fun k _ ↦ by
              have h0 : Matrix.single i j t a k = 0 := by simp [Ne.symm ha]
              rw [h0, zero_mul]
        rw [hmul, Polynomial.coe_evalRingHom]
        by_cases ha : a = i
        · subst ha
          simp only [↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, mul_comm]
        · simp only [ha, ↓reduceIte, Polynomial.eval_C, add_zero]
      rw [← Polynomial.coe_evalRingHom, show q = _ from rfl, MvPolynomial.hom_eval₂]
      have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext; simp
      rw [hC]
      change MvPolynomial.eval₂ (RingHom.id ℝ) _ P = MvPolynomial.eval₂ (RingHom.id ℝ) _ P
      congr 1; funext p; exact hcomp p
    have hq_ne : q ≠ 0 := fun hq0 ↦ by
      have h0 := hq_eval 0
      rw [hq0, Polynomial.eval_zero] at h0
      have hE0 : E 0 = 1 := Subtype.ext (by
        change Matrix.transvection i j (0 : ℝ) = 1; simp [Matrix.transvection])
      rw [hE0, one_mul] at h0
      exact hxU h0.symm
    have hV_t : IsOpen ((fun t ↦ E t * x) ⁻¹' V) :=
      hV_open.preimage (hE_cont.mul continuous_const)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_t t₀ hxV
    have hinf : (Metric.ball t₀ δ).Infinite :=
      (Set.Ioo_infinite (by linarith : t₀ < t₀ + δ)).mono fun t ht ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hfin_roots : {t : ℝ | Polynomial.eval t q = 0}.Finite :=
      q.roots.toFinset.finite_toSet.subset fun t ht ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
        exact ht
    obtain ⟨t, ht_ball, ht_not_root⟩ := (hinf.sdiff hfin_roots).nonempty
    refine ⟨E t * x, hball ht_ball, ?_⟩
    change MvPolynomial.eval (fun p : Fin d × Fin d ↦ (E t * x).1 p.1 p.2) P ≠ 0
    rw [← hq_eval t]; exact ht_not_root
  have hH_top : H = ⊤ := by
    rw [eq_top_iff,
      ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field,
      Subgroup.closure_le]
    rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
    intro g hg
    refine ⟨htrans_mem i j hij c g hg, ?_⟩
    have hinv : (⟨i, j, hij, c⟩ : TransvectionStruct (Fin d) ℝ).toSpecialLinearGroup⁻¹ =
        (⟨i, j, hij, -c⟩ : TransvectionStruct (Fin d) ℝ).toSpecialLinearGroup := by
      apply inv_eq_of_mul_eq_one_right
      refine Subtype.ext ?_
      change Matrix.transvection i j c * Matrix.transvection i j (-c) = 1
      rw [Matrix.transvection_mul_transvection_same i j hij c (-c), add_neg_cancel,
        Matrix.transvection_zero]
    rw [hinv]; exact htrans_mem i j hij (-c) g hg
  obtain ⟨g₀, hg₀⟩ := hne
  intro g
  have hmem : g * g₀⁻¹ ∈ H := by rw [hH_top]; trivial
  simpa [mul_assoc] using (hmem g₀ (subset_closure hg₀)).1

private lemma exists_sl_det_mul_sub_one_ne_zero {d : ℕ} (hd : 2 ≤ d)
    (A : SpecialLinearGroup (Fin d) ℝ) :
    ∃ g : SpecialLinearGroup (Fin d) ℝ,
      ((A : Matrix (Fin d) (Fin d) ℝ) * (g : Matrix (Fin d) (Fin d) ℝ) - 1).det ≠ 0 := by
  let lastIdx : Fin d := ⟨d - 1, by omega⟩
  let diagVec : Fin d → ℝ := fun i ↦ if i = lastIdx then (2 : ℝ)⁻¹ ^ (d - 1) else 2
  let Cmat : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal diagVec
  have hC_det : Cmat.det = 1 := by
    rw [Matrix.det_diagonal,
      ← Finset.mul_prod_erase Finset.univ diagVec (Finset.mem_univ lastIdx)]
    have hother : ∏ i ∈ Finset.univ.erase lastIdx, diagVec i = (2 : ℝ) ^ (d - 1) := by
      have hcongr : ∏ i ∈ Finset.univ.erase lastIdx, diagVec i =
          ∏ _i ∈ Finset.univ.erase lastIdx, (2 : ℝ) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [diagVec, (Finset.mem_erase.mp hi).1]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ lastIdx),
        Finset.card_fin]
    rw [hother]
    simp only [diagVec, ↓reduceIte, ← mul_pow,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_pow]
  let C : SpecialLinearGroup (Fin d) ℝ := ⟨Cmat, hC_det⟩
  refine ⟨A⁻¹ * C, ?_⟩
  rw [sl_coe_mul, ← Matrix.mul_assoc, ← sl_coe_mul, mul_inv_cancel,
    sl_coe_one, Matrix.one_mul]
  have hsub : (C : Matrix (Fin d) (Fin d) ℝ) - 1 = Matrix.diagonal (fun i ↦ diagVec i - 1) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [C, Cmat]
    · simp [C, Cmat, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [hsub, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  by_cases hi : i = lastIdx
  · simp only [diagVec, hi, ↓reduceIte, sub_ne_zero]
    exact ne_of_lt (pow_lt_one₀ (by positivity) (by norm_num) (by omega))
  · simp only [diagVec, hi, ↓reduceIte]; norm_num

/-- **Finite-orbit rational-torsion descent**: for $d \ge 2$ and any subgroup
$\Gamma \le \mathrm{SL}_d(\mathbb{Z})$ whose image in $\mathrm{SL}_d(\mathbb{R})$ is
Zariski-dense, every point $x \in \mathbb{T}^d$ with finite $\Gamma$-orbit is a rational torsion
point. -/
theorem isRationalTorusPoint_of_finite_orbit_zariskiDense
    {d : ℕ} (hd : 2 ≤ d)
    {Γ : Subgroup (SpecialLinearGroup (Fin d) ℤ)}
    (hzar : IsZariskiDenseSL (Γ.map (slzToSLR d)))
    {x : Fin d → AddCircle (1 : ℝ)}
    (hfin : (MulAction.orbit Γ x).Finite) :
    IsRationalTorusPoint x := by
  have hrep : ∀ y ∈ hfin.toFinset, ∃ γ : Γ, γ • x = y := fun y hy ↦
    MulAction.mem_orbit_iff.mp (hfin.mem_toFinset.mp hy)
  choose rep hrep_eq using hrep
  let s : Finset Γ := hfin.toFinset.attach.image (fun y ↦ rep y.1 y.2)
  have hs_cov : ∀ γ : Γ, ∃ r ∈ s, γ • x = r • x := fun γ ↦ by
    have hmem : γ • x ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨γ, rfl⟩
    exact ⟨rep (γ • x) hmem,
      Finset.mem_image.mpr ⟨⟨γ • x, hmem⟩, Finset.mem_attach _ _, rfl⟩,
      (hrep_eq (γ • x) hmem).symm⟩
  let U : Γ → Set (SpecialLinearGroup (Fin d) ℝ) := fun r ↦
    {g | ((((slzToSLR d r.1)⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *
      (g : Matrix (Fin d) (Fin d) ℝ) - 1).det ≠ 0}
  have hU_open : ∀ r : Γ, IsOpen (U r) := fun r ↦
    isOpen_ne.preimage (Continuous.matrix_det
      ((continuous_const.mul Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous).sub
        continuous_const))
  have hU_dense : ∀ r : Γ, Dense (U r) := fun r ↦ by
    have hEq : U r = {g : SpecialLinearGroup (Fin d) ℝ |
        MvPolynomial.eval (fun p : Fin d × Fin d ↦ g.1 p.1 p.2)
          (detMulSubOnePoly
            (((slzToSLR d r.1)⁻¹ : SpecialLinearGroup (Fin d) ℝ) :
              Matrix (Fin d) (Fin d) ℝ)) ≠ 0} := by
      ext g; simp only [U, Set.mem_ofPred_eq, eval_detMulSubOnePoly]
    rw [hEq]
    obtain ⟨g₀, hg₀⟩ := exists_sl_det_mul_sub_one_ne_zero hd (slzToSLR d r.1)⁻¹
    exact dense_mvPolynomial_eval_ne_zero_sl _ ⟨g₀, by rwa [eval_detMulSubOnePoly]⟩
  have hI_dense : Dense (⋂ r ∈ s, U r) := by
    have haux : ∀ t : Finset Γ, IsOpen (⋂ r ∈ t, U r) ∧ Dense (⋂ r ∈ t, U r) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
        exact ⟨isOpen_univ, dense_univ⟩
      | @insert a t _ ih =>
        have heq : (⋂ r ∈ insert a t, U r) = U a ∩ (⋂ r ∈ t, U r) := by ext g; simp
        rw [heq]
        exact ⟨(hU_open a).inter ih.1, (hU_dense a).inter_of_isOpen_left ih.2 (hU_open a)⟩
    exact (haux s).2
  obtain ⟨g₀, hg₀⟩ := hI_dense.nonempty
  let P : MvPolynomial (Fin d × Fin d) ℝ :=
    ∏ r ∈ s, detMulSubOnePoly
      (((slzToSLR d r.1)⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
  have hg₀_ne : MvPolynomial.eval (fun p : Fin d × Fin d ↦ g₀.1 p.1 p.2) P ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun r hr ↦ by
      rw [eval_detMulSubOnePoly]; exact Set.mem_iInter₂.mp hg₀ r hr
  have hnot_all_zero : ∃ γ ∈ Γ,
      MvPolynomial.eval (fun p : Fin d × Fin d ↦ (slzToSLR d γ).1 p.1 p.2) P ≠ 0 := by
    by_contra hall; push Not at hall
    exact hg₀_ne
      (isZariskiDenseSL_iff.mp hzar P (by rintro _ ⟨γ, hγ, rfl⟩; exact hall γ hγ) g₀)
  obtain ⟨γ, hγΓ, hγP⟩ := hnot_all_zero
  obtain ⟨r, hrs, hr_eq⟩ := hs_cov ⟨γ, hγΓ⟩
  let σ : SpecialLinearGroup (Fin d) ℤ := r.1⁻¹ * γ
  have hσ_fix : σ • x = x := by
    change (r.1⁻¹ * γ) • x = x
    rw [mul_smul, inv_smul_eq_iff]; exact hr_eq
  have hσ_det_ne : ((σ : Matrix (Fin d) (Fin d) ℤ) - 1).det ≠ 0 := by
    intro hdet0
    apply hγP
    rw [map_prod]
    refine Finset.prod_eq_zero hrs ?_
    rw [eval_detMulSubOnePoly]
    have hcast :
        (((slzToSLR d r.1)⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *
          (slzToSLR d γ : Matrix (Fin d) (Fin d) ℝ) - 1 =
        (Int.castRingHom ℝ).mapMatrix ((σ : Matrix (Fin d) (Fin d) ℤ) - 1) := by
      have hmul : (slzToSLR d σ : Matrix (Fin d) (Fin d) ℝ) =
          (((slzToSLR d r.1)⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) *
            (slzToSLR d γ : Matrix (Fin d) (Fin d) ℝ) := by
        simp [σ, map_mul, map_inv]
      rw [← hmul]; ext i j
      by_cases hij : i = j <;> simp [slzToSLR_apply, hij]
    rw [hcast, ← RingHom.map_det, hdet0, map_zero]
  let B : Matrix (Fin d) (Fin d) ℤ := (σ : Matrix (Fin d) (Fin d) ℤ) - 1
  have hBx : ∀ i : Fin d, ∑ j : Fin d, B i j • x j = 0 := fun i ↦ by
    have hfix_i : (σ • x) i = x i := congrFun hσ_fix i
    rw [slnTorus_smul_apply] at hfix_i
    have hsub : ∑ j : Fin d, B i j • x j =
        (∑ j : Fin d, (σ : Matrix (Fin d) (Fin d) ℤ) i j • x j) -
          ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℤ) i j • x j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((σ : Matrix (Fin d) (Fin d) ℤ) i j - (1 : Matrix (Fin d) (Fin d) ℤ) i j) • x j = _
      rw [sub_zsmul, sub_eq_add_neg]
    have hid : ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℤ) i j • x j = x i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsub, hfix_i, hid, sub_self]
  have hdet_smul : ∀ k : Fin d, B.det • x k = 0 := fun k ↦ by
    have hstep1 : ∑ i : Fin d, B.adjugate k i • (∑ j : Fin d, B i j • x j) = 0 := by
      simp [hBx]
    have hstep2 : ∑ i : Fin d, B.adjugate k i • (∑ j : Fin d, B i j • x j) =
        ∑ j : Fin d, (B.adjugate * B) k j • x j := by
      simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply, Finset.sum_smul]
    rw [hstep2, Matrix.adjugate_mul B] at hstep1
    have hstep3 : ∑ j : Fin d, (B.det • (1 : Matrix (Fin d) (Fin d) ℤ)) k j • x j =
        B.det • x k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Matrix.one_apply_ne (Ne.symm hjk)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rwa [hstep3] at hstep1
  refine IsRationalTorusPoint.of_nsmul_eq_zero (q := B.det.natAbs)
    (Int.natAbs_pos.mpr hσ_det_ne) ?_
  ext k
  simp only [Pi.smul_apply, Pi.zero_apply]
  rcases Int.natAbs_eq B.det with hpos | hneg
  · have h1 : (B.det.natAbs : ℤ) • x k = 0 := by rw [← hpos]; exact hdet_smul k
    simpa [natCast_zsmul] using h1
  · have h2 := hdet_smul k
    rw [hneg, neg_zsmul, neg_eq_zero] at h2
    simpa [natCast_zsmul] using h2

end ZariskiDescent

end PaperLib.Dynamics.BenoistQuint
