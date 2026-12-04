module

public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.BorelHarishChandra
import PaperLib.RepresentationTheory.BanachPropertyT.SLRealIntegrable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Affine Unimodular Lattices, Haar Probability Measure, Disintegration, and First Moment

Foundational infrastructure for the space $Y_d = \mathrm{ASL}(d, \mathbb{R}) / \mathrm{ASL}(d,
\mathbb{Z})$ of affine unimodular lattices in $\mathbb{R}^d$, its canonical $\mathrm{ASL}(d,
\mathbb{R})$-invariant Haar probability measure $\mu_d$, its disintegration over $X_d =
\mathrm{SL}(d, \mathbb{R}) / \mathrm{SL}(d, \mathbb{Z})$, and Siegel's affine first-moment
formula (including covolume-$\tau$ rescaling).

## Main declarations

- `PaperLib.Dynamics.AffineSL`, `PaperLib.Dynamics.toProdHomeomorph`,
  `PaperLib.Dynamics.instGroupAffineSL`,
  `PaperLib.Dynamics.instIsTopologicalGroupAffineSL`, `PaperLib.Dynamics.instBorelSpaceAffineSL`,
  `PaperLib.Dynamics.instMulActionAffineSLEuclideanSpace`,
  `PaperLib.Dynamics.affineLatticeOfElement`: the affine
  special linear group $\mathrm{ASL}(d, \mathbb{R}) = \mathrm{SL}(d, \mathbb{R}) \ltimes
  \mathbb{R}^d$ as a Polish locally compact topological Borel group acting on
  `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.Dynamics.affineSLHaar`, `PaperLib.Dynamics.instIsHaarMeasureAffineSLHaar`,
  `PaperLib.Dynamics.instIsMulRightInvariantAffineSLHaar`,
  `PaperLib.Dynamics.isMulRightInvariant_slHaar`:
  bi-invariant Haar measure on $\mathrm{ASL}(d, \mathbb{R})$ via unimodularity of
  $\mathrm{SL}(d, \mathbb{R})$.
- `PaperLib.Dynamics.affineSLIntSubgroup`, `PaperLib.Dynamics.discreteTopology_affineSLIntSubgroup`,
  `PaperLib.Dynamics.isClosed_affineSLIntSubgroup`,
  `PaperLib.Dynamics.countable_affineSLIntSubgroup`,
  `PaperLib.Dynamics.affineLatticeOfCoset`, `PaperLib.Dynamics.affineLatticeOfCoset_injective`,
  `PaperLib.Dynamics.range_affineLatticeOfCoset`: the discrete lattice subgroup
  $\mathrm{ASL}(d, \mathbb{Z})$ and the injective identification of
  $Y_d = \mathrm{ASL}(d, \mathbb{R}) / \mathrm{ASL}(d, \mathbb{Z})$ with translates of
  unimodular lattices.
- `PaperLib.Dynamics.AffineUnimodularSpace`, `PaperLib.Dynamics.slFundDomain`,
  `PaperLib.Dynamics.affineSLFundamentalDomain`,
  `PaperLib.Dynamics.isFundamentalDomain_affineSLFundamentalDomain`,
  `PaperLib.Dynamics.affineUnimodularMeasure`,
  `PaperLib.Dynamics.eq_affineUnimodularMeasure_of_smulInvariant`:
  fundamental domains and the unique invariant Borel probability measure $\mu_d$ on $Y_d$.
- `PaperLib.Dynamics.slQuotientProbMeasure`, `PaperLib.Dynamics.projLinearQuotient`,
  `PaperLib.Dynamics.affineFiberLIntegral`,
  `PaperLib.Dynamics.lintegral_affineUnimodularMeasure_disintegrate`,
  `PaperLib.Dynamics.lintegral_affineUnimodularMeasure_eq_lintegral_slQuotient`,
  `PaperLib.Dynamics.lintegral_encard_affineLattice_inter`,
  `PaperLib.Dynamics.affineUnimodularMeasure_not_disjoint_le`,
  `PaperLib.Dynamics.lintegral_encard_scale_affineLattice_inter`,
  `PaperLib.Dynamics.affineUnimodularMeasure_scale_not_disjoint_le`,
  `PaperLib.Dynamics.affineUnimodularMeasure_two_hit_unitBall_pos`:
  disintegration over $X_d$, affine first-moment identity for all $d \in \mathbb{N}$, Markov
  bounds with covolume-$\tau$ rescaling, and a concrete $d = 2$ hitting-probability witness.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise
open _root_.Dynamics

namespace PaperLib.Dynamics

/-! ### 1. Topological and Borel infrastructure for `SL(d, ℝ)` and `AffineSL d` -/

section SLInstances
/-- `SL(d, ℝ)` is locally compact as a closed subspace of real $d \times d$ matrices. -/
instance instLocallyCompactSpaceSpecialLinearGroup (d : ℕ) : LocallyCompactSpace SL(d, ℝ) :=
  have : LocallyCompactSpace (Matrix (Fin d) (Fin d) ℝ) := Pi.locallyCompactSpace_of_finite
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
/-- `SL(d, ℝ)` is a Polish space as a closed subspace of real $d \times d$ matrices. -/
instance instPolishSpaceSpecialLinearGroup (d : ℕ) : PolishSpace SL(d, ℝ) :=
  have : PolishSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (PolishSpace (Fin d → Fin d → ℝ))
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.polishSpace
end SLInstances

section AffineSLGroup
private lemma sl_mulVec_mulVec {d : ℕ} {R : Type*} [CommRing R] (a b : SL(d, R))
    (v : Fin d → R) : a.1.mulVec (b.1.mulVec v) = (a * b).1.mulVec v := by
  rw [Matrix.mulVec_mulVec]; rfl
private lemma sl_inv_mulVec_cancel {d : ℕ} {R : Type*} [CommRing R] (g : SL(d, R))
    (v : Fin d → R) : g⁻¹.1.mulVec (g.1.mulVec v) = v := by
  rw [sl_mulVec_mulVec, inv_mul_cancel]; exact Matrix.one_mulVec v
private lemma sl_mul_inv_mulVec_cancel {d : ℕ} {R : Type*} [CommRing R] (g : SL(d, R))
    (v : Fin d → R) : g.1.mulVec (g⁻¹.1.mulVec v) = v := by
  rw [sl_mulVec_mulVec, mul_inv_cancel]; exact Matrix.one_mulVec v
private lemma sl_coe_one (d : ℕ) : (1 : SL(d, ℝ)).1 = 1 :=
  (Matrix.SpecialLinearGroup.coe_one : ((1 : SL(d, ℝ)) : Matrix (Fin d) (Fin d) ℝ) = 1)

/-- The affine special linear group $\mathrm{ASL}(d, \mathbb{R}) = \mathrm{SL}(d, \mathbb{R})
\ltimes \mathbb{R}^d$, acting on $\mathbb{R}^d$ by $v \mapsto g v + x$. -/
@[ext]
structure AffineSL (d : ℕ) where
  /-- Linear part in $\mathrm{SL}(d, \mathbb{R})$. -/
  lin : SL(d, ℝ)
  /-- Translation vector in $\mathbb{R}^d$. -/
  trans : Fin d → ℝ

/-- Product topology on `AffineSL d` induced from `SL(d, ℝ) × (Fin d → ℝ)`. -/
instance instTopologicalSpaceAffineSL (d : ℕ) : TopologicalSpace (AffineSL d) :=
  TopologicalSpace.induced (fun p : AffineSL d ↦ (p.lin, p.trans)) inferInstance
/-- Product Borel measurable space on `AffineSL d` induced from `SL(d, ℝ) × (Fin d → ℝ)`. -/
instance instMeasurableSpaceAffineSL (d : ℕ) : MeasurableSpace (AffineSL d) :=
  MeasurableSpace.comap (fun p : AffineSL d ↦ (p.lin, p.trans)) inferInstance
/-- Canonical homeomorphism `AffineSL d ≃ₜ SL(d, ℝ) × (Fin d → ℝ)`. -/
@[expose] def toProdHomeomorph {d : ℕ} : AffineSL d ≃ₜ SL(d, ℝ) × (Fin d → ℝ) where
  toFun p := (p.lin, p.trans)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by fun_prop)
/-- Evaluation of `PaperLib.Dynamics.toProdHomeomorph`. -/
@[simp, grind =] theorem toProdHomeomorph_apply {d : ℕ} (p : AffineSL d) :
    toProdHomeomorph p = (p.lin, p.trans) := rfl
/-- Evaluation of `PaperLib.Dynamics.toProdHomeomorph.symm`. -/
@[simp, grind =] theorem toProdHomeomorph_symm_apply {d : ℕ} (q : SL(d, ℝ) × (Fin d → ℝ)) :
    (toProdHomeomorph (d := d)).symm q = ⟨q.1, q.2⟩ := rfl
/-- `AffineSL d` is Hausdorff (`T2Space`). -/
instance instT2SpaceAffineSL (d : ℕ) : T2Space (AffineSL d) :=
  (toProdHomeomorph (d := d)).isEmbedding.t2Space
/-- `AffineSL d` is locally compact. -/
instance instLocallyCompactSpaceAffineSL (d : ℕ) : LocallyCompactSpace (AffineSL d) :=
  (toProdHomeomorph (d := d)).isClosedEmbedding.locallyCompactSpace
/-- `AffineSL d` is second-countable. -/
instance instSecondCountableTopologyAffineSL (d : ℕ) : SecondCountableTopology (AffineSL d) :=
  (toProdHomeomorph (d := d)).isInducing.secondCountableTopology
/-- `AffineSL d` is a Polish space. -/
instance instPolishSpaceAffineSL (d : ℕ) : PolishSpace (AffineSL d) :=
  (toProdHomeomorph (d := d)).isClosedEmbedding.polishSpace
/-- The measurable space on `AffineSL d` is its Borel $\sigma$-algebra. -/
instance instBorelSpaceAffineSL (d : ℕ) : BorelSpace (AffineSL d) :=
  ⟨by
    change MeasurableSpace.comap (fun p : AffineSL d ↦ (p.lin, p.trans)) inferInstance =
      borel (AffineSL d)
    rw [BorelSpace.measurable_eq (α := SL(d, ℝ) × (Fin d → ℝ)), ← borel_comap]⟩
/-- Projection to the linear part `p.lin : SL(d, ℝ)` is continuous. -/
@[fun_prop] theorem continuous_lin (d : ℕ) : Continuous (AffineSL.lin : AffineSL d → SL(d, ℝ)) :=
  continuous_fst.comp (toProdHomeomorph (d := d)).continuous
/-- Projection to the translation part `p.trans : Fin d → ℝ` is continuous. -/
@[fun_prop] theorem continuous_trans (d : ℕ) :
    Continuous (AffineSL.trans : AffineSL d → Fin d → ℝ) :=
  continuous_snd.comp (toProdHomeomorph (d := d)).continuous
/-- Projection to the linear part `p.lin : SL(d, ℝ)` is measurable. -/
@[fun_prop] theorem measurable_lin (d : ℕ) : Measurable (AffineSL.lin : AffineSL d → SL(d, ℝ)) :=
  (continuous_lin d).measurable
/-- Projection to the translation part `p.trans : Fin d → ℝ` is measurable. -/
@[fun_prop] theorem measurable_trans (d : ℕ) :
    Measurable (AffineSL.trans : AffineSL d → Fin d → ℝ) := (continuous_trans d).measurable

/-- Semidirect-product group structure on `AffineSL d` with
`(g₁, x₁) * (g₂, x₂) = (g₁ * g₂, x₁ + g₁.1.mulVec x₂)` and `(g, x)⁻¹ = (g⁻¹, -g⁻¹.1.mulVec x)`. -/
instance instGroupAffineSL (d : ℕ) : Group (AffineSL d) where
  mul p₁ p₂ := ⟨p₁.lin * p₂.lin, p₁.trans + p₁.lin.1.mulVec p₂.trans⟩
  one := ⟨1, 0⟩
  inv p := ⟨p.lin⁻¹, -p.lin⁻¹.1.mulVec p.trans⟩
  mul_assoc a b c := by
    ext : 1; · exact mul_assoc a.lin b.lin c.lin
    · change a.trans + a.lin.1.mulVec b.trans + (a.lin * b.lin).1.mulVec c.trans =
        a.trans + a.lin.1.mulVec (b.trans + b.lin.1.mulVec c.trans)
      rw [← sl_mulVec_mulVec, Matrix.mulVec_add, add_assoc]
  one_mul a := by
    ext : 1; · exact one_mul a.lin
    · change (0 : Fin d → ℝ) + (1 : SL(d, ℝ)).1.mulVec a.trans = a.trans
      rw [zero_add, sl_coe_one, Matrix.one_mulVec]
  mul_one a := by
    ext : 1; · exact mul_one a.lin
    · change a.trans + a.lin.1.mulVec 0 = a.trans; rw [Matrix.mulVec_zero, add_zero]
  inv_mul_cancel a := by
    ext : 1; · exact inv_mul_cancel a.lin
    · change -a.lin⁻¹.1.mulVec a.trans + a.lin⁻¹.1.mulVec a.trans = 0; rw [neg_add_cancel]

/-- Linear part of `1 : AffineSL d`. -/
@[simp, grind =] theorem lin_one (d : ℕ) : ((1 : AffineSL d).lin) = 1 := rfl
/-- Translation part of `1 : AffineSL d`. -/
@[simp, grind =] theorem trans_one (d : ℕ) : ((1 : AffineSL d).trans) = 0 := rfl
/-- Linear part of a product `p₁ * p₂ : AffineSL d`. -/
@[simp, grind =] theorem lin_mul {d : ℕ} (p₁ p₂ : AffineSL d) :
    (p₁ * p₂).lin = p₁.lin * p₂.lin := rfl
/-- Translation part of a product `p₁ * p₂ : AffineSL d`. -/
@[simp, grind =] theorem trans_mul {d : ℕ} (p₁ p₂ : AffineSL d) :
    (p₁ * p₂).trans = p₁.trans + p₁.lin.1.mulVec p₂.trans := rfl
/-- Linear part of an inverse `p⁻¹ : AffineSL d`. -/
@[simp, grind =] theorem lin_inv {d : ℕ} (p : AffineSL d) : (p⁻¹).lin = p.lin⁻¹ := rfl
/-- Translation part of an inverse `p⁻¹ : AffineSL d`. -/
@[simp, grind =] theorem trans_inv {d : ℕ} (p : AffineSL d) :
    (p⁻¹).trans = -p.lin⁻¹.1.mulVec p.trans := rfl

private lemma continuous_sl_mulVec (d : ℕ) :
    Continuous (fun q : SL(d, ℝ) × (Fin d → ℝ) ↦ q.1.1.mulVec q.2) := by
  refine continuous_pi fun i ↦ ?_; simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have h1 : Continuous (fun q : SL(d, ℝ) × (Fin d → ℝ) ↦ q.1.1 i j) :=
    (continuous_apply_apply i j).comp
      ((continuous_subtype_val : Continuous fun g : SL(d, ℝ) ↦ g.1).comp continuous_fst)
  exact h1.mul ((continuous_apply j).comp continuous_snd)

/-- `AffineSL d` is a topological group. -/
instance instIsTopologicalGroupAffineSL (d : ℕ) : IsTopologicalGroup (AffineSL d) where
  continuous_mul := by
    rw [(toProdHomeomorph (d := d)).isInducing.continuous_iff]
    exact Continuous.prodMk
      (((continuous_lin d).comp continuous_fst).mul ((continuous_lin d).comp continuous_snd))
      (((continuous_trans d).comp continuous_fst).add ((continuous_sl_mulVec d).comp
        (((continuous_lin d).comp continuous_fst).prodMk
          ((continuous_trans d).comp continuous_snd))))
  continuous_inv := by
    rw [(toProdHomeomorph (d := d)).isInducing.continuous_iff]
    exact Continuous.prodMk (continuous_lin d).inv ((continuous_sl_mulVec d).comp
      ((continuous_lin d).inv.prodMk (continuous_trans d))).neg

/-- Multiplication on `AffineSL d × AffineSL d` is jointly measurable. -/
instance instMeasurableMul₂AffineSL (d : ℕ) : MeasurableMul₂ (AffineSL d) :=
  ⟨continuous_mul.measurable⟩
/-- Inversion on `AffineSL d` is measurable. -/
instance instMeasurableInvAffineSL (d : ℕ) : MeasurableInv (AffineSL d) :=
  ⟨continuous_inv.measurable⟩

/-- Left affine action of `AffineSL d` on `EuclideanSpace ℝ (Fin d)` via
`p • v = WithLp.toLp 2 (p.lin.1.mulVec v.ofLp + p.trans)`. -/
instance instMulActionAffineSLEuclideanSpace (d : ℕ) :
    MulAction (AffineSL d) (EuclideanSpace ℝ (Fin d)) where
  smul p v := WithLp.toLp 2 (p.lin.1.mulVec v.ofLp + p.trans)
  one_smul v := by
    change WithLp.toLp 2 ((1 : SL(d, ℝ)).1.mulVec v.ofLp + 0) = v; ext i; simp
  mul_smul p₁ p₂ v := by
    change WithLp.toLp 2 ((p₁ * p₂).lin.1.mulVec v.ofLp + (p₁ * p₂).trans) =
      WithLp.toLp 2 (p₁.lin.1.mulVec (p₂.lin.1.mulVec v.ofLp + p₂.trans) + p₁.trans)
    ext i; simp only [lin_mul, trans_mul, ← sl_mulVec_mulVec, Matrix.mulVec_add, Pi.add_apply]; abel

/-- Definitional unfolding of the affine action `(p • v)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem affineSL_smul_def {d : ℕ} (p : AffineSL d) (v : EuclideanSpace ℝ (Fin d)) :
    p • v = WithLp.toLp 2 (p.lin.1.mulVec v.ofLp + p.trans) := rfl
/-- Coordinatewise evaluation of `(p • v).ofLp i`. -/
@[simp, grind =] theorem affineSL_smul_apply {d : ℕ} (p : AffineSL d)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (p • v).ofLp i = p.lin.1.mulVec v.ofLp i + p.trans i := rfl

/-- The affine action of `AffineSL d` on `EuclideanSpace ℝ (Fin d)` is jointly continuous. -/
instance instContinuousSMulAffineSLEuclideanSpace (d : ℕ) :
    ContinuousSMul (AffineSL d) (EuclideanSpace ℝ (Fin d)) where
  continuous_smul := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp <|
    ((continuous_sl_mulVec d).comp (((continuous_lin d).comp continuous_fst).prodMk
      ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp continuous_snd))).add
      ((continuous_trans d).comp continuous_fst)

/-- The affine unimodular lattice $p \cdot \mathbb{Z}^d = g \mathbb{Z}^d + x \subseteq
\mathbb{R}^d$ attached to $p = (g, x) \in \mathrm{ASL}(d, \mathbb{R})$. -/
@[expose] noncomputable def affineLatticeOfElement {d : ℕ} (p : AffineSL d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (fun z : Fin d → ℤ ↦ p • WithLp.toLp 2 (fun i ↦ (z i : ℝ)))
/-- Definitional unfolding of `PaperLib.Dynamics.affineLatticeOfElement`. -/
theorem affineLatticeOfElement_def {d : ℕ} (p : AffineSL d) :
    affineLatticeOfElement p =
      Set.range (fun z : Fin d → ℤ ↦ p • WithLp.toLp 2 (fun i ↦ (z i : ℝ))) := rfl
/-- Membership characterization for `PaperLib.Dynamics.affineLatticeOfElement`. -/
@[grind =] theorem mem_affineLatticeOfElement_iff {d : ℕ} {p : AffineSL d}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ affineLatticeOfElement p ↔
      ∃ z : Fin d → ℤ, p • WithLp.toLp 2 (fun i ↦ (z i : ℝ)) = v := Iff.rfl

/-- `affineLatticeOfElement p` equals the translate of `unimodularLatticeOfMatrix p.lin` by
`WithLp.toLp 2 p.trans`. -/
theorem affineLatticeOfElement_eq_translate {d : ℕ} (p : AffineSL d) :
    affineLatticeOfElement p =
      (fun v : EuclideanSpace ℝ (Fin d) ↦ v + WithLp.toLp 2 p.trans) ''
        (unimodularLatticeOfMatrix p.lin : Set (EuclideanSpace ℝ (Fin d))) := by
  ext v; simp only [mem_affineLatticeOfElement_iff, mem_image, SetLike.mem_coe,
    mem_unimodularLatticeOfMatrix_iff]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨WithLp.toLp 2 (p.lin.1.mulVec (fun i ↦ (z i : ℝ))), ⟨z, rfl⟩,
    by subst hz; ext i; simp [affineSL_smul_def]⟩,
    fun ⟨w, ⟨z, hz⟩, hw⟩ ↦ ⟨z, by subst hz hw; ext i; simp [affineSL_smul_def]⟩⟩
end AffineSLGroup

/-! ### 2. Bi-invariant Haar measure on `SL(d, ℝ)` and `AffineSL d` -/

section AffineSLHaar
private lemma measurePreserving_mulVec_volume_pi {d : ℕ} (g : SL(d, ℝ)) :
    MeasurePreserving (fun x : Fin d → ℝ ↦ g.1.mulVec x) volume volume := by
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' g.1
  have hdet : LinearMap.det L = 1 := by rw [LinearMap.det_toLin', g.2]
  refine ⟨(LinearMap.continuous_of_finiteDimensional L).measurable, ?_⟩
  exact (Measure.map_linearMap_addHaar_pi_eq_smul_addHaar (f := L) (by simp [hdet]) volume).trans
    (by simp [hdet])

private lemma measurePreserving_affine_volume_pi {d : ℕ} (g : SL(d, ℝ)) (x₀ : Fin d → ℝ) :
    MeasurePreserving (fun x : Fin d → ℝ ↦ x₀ + g.1.mulVec x) volume volume :=
  (measurePreserving_add_left volume x₀).comp (measurePreserving_mulVec_volume_pi g)

/-- Right-invariance of `Measure.haar` on `SL(d, ℝ)` for every dimension `d : ℕ`. -/
theorem isMulRightInvariant_slHaar (d : ℕ) :
    (Measure.haar : Measure SL(d, ℝ)).IsMulRightInvariant := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨fun g ↦ by simp [Subsingleton.elim g 1]⟩
  · obtain ⟨-, ⟨μ₀, hHaar₀, -, hLat₀⟩⟩ := borelHarishChandra_pglIntLattice_proof hd
    have _ := hHaar₀
    have _ : μ₀.IsMulRightInvariant := isMulRightInvariant_of_isMeasureLattice hLat₀
    have hμ : (Measure.haar : Measure SL(d, ℝ)) =
        Measure.haarScalarFactor (Measure.haar : Measure SL(d, ℝ)) μ₀ • μ₀ :=
      Measure.isMulLeftInvariant_eq_smul (Measure.haar : Measure SL(d, ℝ)) μ₀
    rw [hμ]
    exact ⟨fun g ↦ by rw [Measure.map_smul _ (by fun_prop), map_mul_right_eq_self μ₀ g]⟩

/-- Inversion-invariance of `Measure.haar` on `SL(d, ℝ)` for every dimension `d : ℕ`. -/
theorem isInvInvariant_slHaar (d : ℕ) :
    (Measure.haar : Measure SL(d, ℝ)).IsInvInvariant := by
  have _ := isMulRightInvariant_slHaar d; refine ⟨?_⟩
  let μ : Measure SL(d, ℝ) := Measure.haar
  let c : ℝ≥0∞ := Measure.haarScalarFactor μ.inv μ
  have hc : μ.inv = c • μ := Measure.isMulLeftInvariant_eq_smul μ.inv μ
  have μeq : μ = c ^ 2 • μ := by
    have hmap2 : Measure.map Inv.inv (Measure.map Inv.inv μ) = c ^ 2 • μ := by
      rw [← Measure.inv_def μ, hc, Measure.map_smul _ (by fun_prop), ← Measure.inv_def μ, hc,
        smul_smul, pow_two]
    rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable] at hmap2
    simpa only [inv_involutive, Involutive.comp_self, Measure.map_id] using hmap2
  have K : TopologicalSpace.PositiveCompacts SL(d, ℝ) := Classical.arbitrary _
  have hc2 : c ^ 2 = 1 ^ 2 :=
    (ENNReal.mul_left_inj ((isOpen_interior.measure_pos μ K.interior_nonempty).trans_le
      (measure_mono interior_subset)).ne' K.isCompact.measure_lt_top.ne).mp
      (by conv_rhs => rw [μeq]; simp)
  rw [hc, (ENNReal.pow_right_strictMono two_ne_zero).injective hc2, one_smul]

/-- Canonical Haar measure on `AffineSL d`, pushed forward from `Measure.haar.prod volume`
on `SL(d, ℝ) × (Fin d → ℝ)`. -/
@[expose] noncomputable def affineSLHaar (d : ℕ) : Measure (AffineSL d) :=
  Measure.map toProdHomeomorph.symm ((Measure.haar : Measure SL(d, ℝ)).prod volume)
/-- Definitional unfolding of `PaperLib.Dynamics.affineSLHaar`. -/
theorem affineSLHaar_def (d : ℕ) :
    affineSLHaar d =
      Measure.map toProdHomeomorph.symm ((Measure.haar : Measure SL(d, ℝ)).prod volume) := rfl

/-- `affineSLHaar d` is left-invariant on `AffineSL d`. -/
instance instIsMulLeftInvariantAffineSLHaar (d : ℕ) :
    (affineSLHaar d).IsMulLeftInvariant where
  map_mul_left_eq_self p₀ := by
    let μSL : Measure SL(d, ℝ) := Measure.haar
    have hprod : MeasurePreserving
        (fun q : SL(d, ℝ) × (Fin d → ℝ) ↦ (p₀.lin * q.1, p₀.trans + p₀.lin.1.mulVec q.2))
        (μSL.prod volume) (μSL.prod volume) :=
      (measurePreserving_mul_left μSL p₀.lin).prod
        (measurePreserving_affine_volume_pi p₀.lin p₀.trans)
    have hcomp : ((p₀ * ·) ∘ (toProdHomeomorph (d := d)).symm) = (toProdHomeomorph (d := d)).symm ∘
        (fun q : SL(d, ℝ) × (Fin d → ℝ) ↦ (p₀.lin * q.1, p₀.trans + p₀.lin.1.mulVec q.2)) := by
      funext q; apply AffineSL.ext <;> simp
    rw [affineSLHaar_def, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
      ← Measure.map_map (by fun_prop) (by fun_prop), hprod.map_eq]

/-- `affineSLHaar d` is right-invariant on `AffineSL d`. -/
instance instIsMulRightInvariantAffineSLHaar (d : ℕ) :
    (affineSLHaar d).IsMulRightInvariant where
  map_mul_right_eq_self p₀ := by
    let μSL : Measure SL(d, ℝ) := Measure.haar
    have _ := isMulRightInvariant_slHaar d
    have hskew : MeasurePreserving
        (fun q : SL(d, ℝ) × (Fin d → ℝ) ↦ (q.1 * p₀.lin, q.2 + q.1.1.mulVec p₀.trans))
        (μSL.prod volume) (μSL.prod volume) :=
      (measurePreserving_mul_right μSL p₀.lin).skew_product (continuous_snd.add
        (continuous_sl_mulVec d |>.comp (continuous_fst.prodMk continuous_const))).measurable
        (Eventually.of_forall fun g ↦
          (measurePreserving_add_right volume (g.1.mulVec p₀.trans)).map_eq)
    have hcomp : ((· * p₀) ∘ (toProdHomeomorph (d := d)).symm) = (toProdHomeomorph (d := d)).symm ∘
        (fun q : SL(d, ℝ) × (Fin d → ℝ) ↦ (q.1 * p₀.lin, q.2 + q.1.1.mulVec p₀.trans)) := by
      funext q; apply AffineSL.ext <;> simp
    rw [affineSLHaar_def, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
      ← Measure.map_map (by fun_prop) (by fun_prop), hskew.map_eq]

private instance instIsFiniteMeasureOnCompactsProdSLVec (d : ℕ) :
    IsFiniteMeasureOnCompacts
      ((Measure.haar : Measure SL(d, ℝ)).prod (volume : Measure (Fin d → ℝ))) := ⟨fun K hK ↦ by
  have hsub : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) := fun q hq ↦ ⟨⟨q, hq, rfl⟩, ⟨q, hq, rfl⟩⟩
  refine (measure_mono hsub).trans_lt ?_; rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (hK.image continuous_fst).measure_lt_top
    (hK.image continuous_snd).measure_lt_top⟩

private instance instIsOpenPosMeasureProdSLVec (d : ℕ) :
    ((Measure.haar : Measure SL(d, ℝ)).prod (volume : Measure (Fin d → ℝ))).IsOpenPosMeasure :=
  ⟨fun _ hU ⟨⟨g, x⟩, hgx⟩ h0 ↦ by
    obtain ⟨V₁, V₂, hV₁, hV₂, hg, hx, hsub⟩ := isOpen_prod_iff.mp hU g x hgx
    have hle : (Measure.haar : Measure SL(d, ℝ)) V₁ * (volume : Measure (Fin d → ℝ)) V₂ ≤ 0 := by
      rw [← Measure.prod_prod]; exact (measure_mono hsub).trans h0.le
    rcases mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle) with h1 | h2
    · exact (hV₁.measure_pos Measure.haar ⟨g, hg⟩).ne' h1
    · exact (hV₂.measure_pos volume ⟨x, hx⟩).ne' h2⟩

/-- `affineSLHaar d` is a Haar measure on `AffineSL d`. -/
instance instIsHaarMeasureAffineSLHaar (d : ℕ) : (affineSLHaar d).IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    rw [affineSLHaar_def,
      Measure.map_apply toProdHomeomorph.symm.continuous.measurable hK.measurableSet]
    exact (toProdHomeomorph.symm.isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  open_pos :=
    (toProdHomeomorph.symm.2.isOpenPosMeasure_map toProdHomeomorph.symm.surjective).open_pos

/-- `affineSLHaar d` is a regular Borel measure on `AffineSL d`. -/
instance instRegularAffineSLHaar (d : ℕ) : (affineSLHaar d).Regular :=
  Measure.Regular.map toProdHomeomorph.symm
end AffineSLHaar

/-! ### 3. Arithmetic subgroup `affineSLIntSubgroup` and injectivity of `affineLatticeOfCoset` -/

section AffineSLInt
private lemma slInt_map_coe {d : ℕ} (γ : SL(d, ℤ)) :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).1 =
      (Int.castRingHom ℝ).mapMatrix γ.1 :=
  (Matrix.SpecialLinearGroup.map_apply_coe (Int.castRingHom ℝ) γ :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SL(d, ℝ)) :
      Matrix (Fin d) (Fin d) ℝ) = (Int.castRingHom ℝ).mapMatrix γ.1)

/-- The integer affine special linear subgroup $\mathrm{ASL}(d, \mathbb{Z}) = \mathrm{SL}(d,
\mathbb{Z}) \ltimes \mathbb{Z}^d \le \mathrm{ASL}(d, \mathbb{R})$. -/
@[expose] def affineSLIntSubgroup (d : ℕ) : Subgroup (AffineSL d) where
  carrier := {p | p.lin ∈ specialLinearIntSubgroup d ∧ ∀ i : Fin d, ∃ z : ℤ, (z : ℝ) = p.trans i}
  one_mem' := ⟨Subgroup.one_mem _, fun _ ↦ ⟨0, by simp⟩⟩
  mul_mem' {a b} ha hb := by
    refine ⟨Subgroup.mul_mem _ ha.1 hb.1, fun i ↦ ?_⟩
    obtain ⟨γa, hγa⟩ := (mem_specialLinearIntSubgroup_iff _).mp ha.1
    choose za hza using ha.2; choose zb hzb using hb.2
    refine ⟨za i + (γa.1.mulVec zb) i, ?_⟩
    have hmul : (a.lin.1.mulVec b.trans) i = ((γa.1.mulVec zb i : ℤ) : ℝ) := by
      rw [← hγa, slInt_map_coe]
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
        Int.coe_castRingHom, ← hzb, Int.cast_sum, Int.cast_mul]
    rw [trans_mul, Pi.add_apply, hmul, ← hza i, Int.cast_add]
  inv_mem' {a} ha := by
    refine ⟨Subgroup.inv_mem _ ha.1, fun i ↦ ?_⟩
    obtain ⟨γa, hγa⟩ := (mem_specialLinearIntSubgroup_iff _).mp ha.1
    choose za hza using ha.2; refine ⟨-(γa⁻¹.1.mulVec za) i, ?_⟩
    have hinv : a.lin⁻¹ = Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γa⁻¹ := by
      rw [← hγa, map_inv]
    rw [trans_inv, Pi.neg_apply, hinv, slInt_map_coe]
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      Int.coe_castRingHom, ← hza, Int.cast_neg, Int.cast_sum, Int.cast_mul]

/-- Definitional unfolding of `PaperLib.Dynamics.affineSLIntSubgroup`. -/
theorem affineSLIntSubgroup_def (d : ℕ) :
    (affineSLIntSubgroup d : Set (AffineSL d)) =
      {p | p.lin ∈ specialLinearIntSubgroup d ∧ ∀ i : Fin d, ∃ z : ℤ, (z : ℝ) = p.trans i} := rfl
/-- Membership characterization for `PaperLib.Dynamics.affineSLIntSubgroup`. -/
@[grind =] theorem mem_affineSLIntSubgroup_iff {d : ℕ} (p : AffineSL d) :
    p ∈ affineSLIntSubgroup d ↔
      p.lin ∈ specialLinearIntSubgroup d ∧ ∀ i : Fin d, ∃ z : ℤ, (z : ℝ) = p.trans i := Iff.rfl

/-- `affineSLIntSubgroup d` carries the discrete subspace topology inside `AffineSL d`. -/
instance discreteTopology_affineSLIntSubgroup (d : ℕ) :
    DiscreteTopology (affineSLIntSubgroup d) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun γ₀ ↦ ?_
  let U : Set (AffineSL d) :=
    (⋂ i : Fin d, ⋂ j : Fin d,
      (fun p : AffineSL d ↦ |p.lin.1 i j - γ₀.1.lin.1 i j|) ⁻¹' Iio (1 : ℝ)) ∩
    (⋂ i : Fin d, (fun p : AffineSL d ↦ |p.trans i - γ₀.1.trans i|) ⁻¹' Iio (1 : ℝ))
  have hU_open : IsOpen U := (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_Iio.preimage (((continuous_apply_apply i j).comp
      ((continuous_subtype_val : Continuous fun g : SL(d, ℝ) ↦ g.1).comp
        (continuous_lin d))).sub continuous_const).abs).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage
      (((continuous_apply i).comp (continuous_trans d)).sub continuous_const).abs)
  rw [show ({γ₀} : Set (affineSLIntSubgroup d)) = Subtype.val ⁻¹' U by
    ext γ; simp only [U, mem_preimage, mem_inter_iff, mem_iInter, mem_Iio, mem_singleton_iff]
    refine ⟨fun h ↦ by subst h; simp, fun ⟨hlin, htr⟩ ↦ Subtype.ext (AffineSL.ext ?_ ?_)⟩
    · apply Subtype.ext; ext i j
      obtain ⟨m, hm⟩ :=
        (mem_specialLinearIntSubgroup_iff _).mp ((mem_affineSLIntSubgroup_iff _).mp γ.2).1
      obtain ⟨m₀, hm₀⟩ :=
        (mem_specialLinearIntSubgroup_iff _).mp ((mem_affineSLIntSubgroup_iff _).mp γ₀.2).1
      have hij := hlin i j; rw [← hm, ← hm₀, slInt_map_coe, slInt_map_coe] at hij ⊢
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] at hij ⊢
      have hint : |m.1 i j - m₀.1 i j| < 1 := Int.cast_lt.mp (by
        simpa [Int.cast_abs, Int.cast_sub] using hij :
          ((|m.1 i j - m₀.1 i j| : ℤ) : ℝ) < ((1 : ℤ) : ℝ))
      rw [abs_lt] at hint; exact congrArg (Int.cast : ℤ → ℝ) (by omega)
    · ext i
      obtain ⟨z, hz⟩ := ((mem_affineSLIntSubgroup_iff _).mp γ.2).2 i
      obtain ⟨z₀, hz₀⟩ := ((mem_affineSLIntSubgroup_iff _).mp γ₀.2).2 i
      have hi := htr i; rw [← hz, ← hz₀] at hi ⊢
      have hint : |z - z₀| < 1 := Int.cast_lt.mp (by
        simpa [Int.cast_abs, Int.cast_sub] using hi : ((|z - z₀| : ℤ) : ℝ) < ((1 : ℤ) : ℝ))
      rw [abs_lt] at hint; exact congrArg (Int.cast : ℤ → ℝ) (by omega)]
  exact hU_open.preimage continuous_subtype_val

/-- `affineSLIntSubgroup d` is closed in `AffineSL d`. -/
instance isClosed_affineSLIntSubgroup (d : ℕ) :
    IsClosed (affineSLIntSubgroup d : Set (AffineSL d)) := Subgroup.isClosed_of_discreteTopology
/-- `affineSLIntSubgroup d` is countable. -/
instance countable_affineSLIntSubgroup (d : ℕ) : Countable (affineSLIntSubgroup d) :=
  (affineSLIntSubgroup d).countable_of_discreteTopology

/-- Right multiplication by any element of `affineSLIntSubgroup d` preserves
`affineLatticeOfElement p`. -/
theorem affineLatticeOfElement_mul_int {d : ℕ} (p : AffineSL d) {γ : AffineSL d}
    (hγ : γ ∈ affineSLIntSubgroup d) :
    affineLatticeOfElement (p * γ) = affineLatticeOfElement p := by
  have hγ' := (mem_affineSLIntSubgroup_iff γ).mp hγ
  obtain ⟨γZ, hγZ⟩ := (mem_specialLinearIntSubgroup_iff _).mp hγ'.1
  choose z₀ hz₀ using hγ'.2
  have hact : ∀ (M : SL(d, ℤ)) (z w : Fin d → ℤ),
      (⟨Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M, fun i ↦ (w i : ℝ)⟩ : AffineSL d) •
        WithLp.toLp 2 (fun i ↦ (z i : ℝ)) =
        WithLp.toLp 2 (fun i ↦ ((M.1.mulVec z + w) i : ℝ)) := fun M z w ↦ by
    ext i; simp only [affineSL_smul_apply, slInt_map_coe, Matrix.mulVec, dotProduct,
      RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, Pi.add_apply,
      Int.cast_add, Int.cast_sum, Int.cast_mul]
  have hγ_eq : γ = ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γZ,
      fun i ↦ (z₀ i : ℝ)⟩ := AffineSL.ext hγZ.symm (funext fun i ↦ (hz₀ i).symm)
  ext v; simp only [mem_affineLatticeOfElement_iff]
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨γZ.1.mulVec z + z₀, by rw [mul_smul, hγ_eq, hact]⟩
  · rintro ⟨z, rfl⟩; refine ⟨γZ⁻¹.1.mulVec (z - z₀), ?_⟩
    rw [mul_smul, hγ_eq, hact]; congr 2; ext i
    rw [Pi.add_apply, sl_mul_inv_mulVec_cancel γZ (z - z₀), Pi.sub_apply, sub_add_cancel]

/-- The affine unimodular lattice $g \mathbb{Z}^d + x \subseteq \mathbb{R}^d$ attached to a
coset $\Lambda \in \mathrm{ASL}(d, \mathbb{R}) / \mathrm{ASL}(d, \mathbb{Z})$. -/
@[expose] noncomputable def affineLatticeOfCoset {d : ℕ}
    (Λ : AffineSL d ⧸ affineSLIntSubgroup d) : Set (EuclideanSpace ℝ (Fin d)) :=
  Quotient.liftOn' Λ affineLatticeOfElement fun a b hab ↦ by
    have hmem : a⁻¹ * b ∈ affineSLIntSubgroup d := QuotientGroup.leftRel_apply.mp hab
    rw [show b = a * (a⁻¹ * b) by rw [mul_inv_cancel_left], affineLatticeOfElement_mul_int a hmem]
/-- Definitional unfolding of `PaperLib.Dynamics.affineLatticeOfCoset`. -/
theorem affineLatticeOfCoset_def {d : ℕ} (Λ : AffineSL d ⧸ affineSLIntSubgroup d) :
    affineLatticeOfCoset Λ = Quotient.liftOn' Λ affineLatticeOfElement (fun a b hab ↦ by
      have hmem : a⁻¹ * b ∈ affineSLIntSubgroup d := QuotientGroup.leftRel_apply.mp hab
      rw [show b = a * (a⁻¹ * b) by rw [mul_inv_cancel_left],
        affineLatticeOfElement_mul_int a hmem]) := rfl
/-- Evaluation of `PaperLib.Dynamics.affineLatticeOfCoset` on `QuotientGroup.mk p`. -/
@[simp, grind =] theorem affineLatticeOfCoset_mk {d : ℕ} (p : AffineSL d) :
    affineLatticeOfCoset (QuotientGroup.mk p) = affineLatticeOfElement p := rfl
/-- Equivariance of `PaperLib.Dynamics.affineLatticeOfCoset` under `AffineSL d`. -/
@[simp] theorem affineLatticeOfCoset_smul {d : ℕ} (p : AffineSL d)
    (Λ : AffineSL d ⧸ affineSLIntSubgroup d) :
    affineLatticeOfCoset (p • Λ) = (p • ·) '' affineLatticeOfCoset Λ := by
  induction Λ using QuotientGroup.induction_on with | H q =>
  change affineLatticeOfCoset (QuotientGroup.mk (p * q)) = (p • ·) '' affineLatticeOfElement q
  rw [affineLatticeOfCoset_mk]; ext v; simp only [mem_affineLatticeOfElement_iff, mem_image]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨q • WithLp.toLp 2 (fun i ↦ (z i : ℝ)), ⟨z, rfl⟩,
      by rw [← mul_smul, hz]⟩, fun ⟨w, ⟨z, hz⟩, hpw⟩ ↦ ⟨z, by rw [mul_smul, hz, hpw]⟩⟩

/-- Two cosets in $\mathrm{ASL}(d, \mathbb{R}) / \mathrm{ASL}(d, \mathbb{Z})$ generating the
same affine lattice in $\mathbb{R}^d$ coincide. -/
theorem affineLatticeOfCoset_injective {d : ℕ} :
    Function.Injective (affineLatticeOfCoset (d := d)) := fun Λ₁ Λ₂ ↦
  Quotient.inductionOn₂' Λ₁ Λ₂ fun p₁ p₂ hlat ↦ by
    rw [QuotientGroup.eq]
    have hlat1 : affineLatticeOfElement (p₁⁻¹ * p₂) = affineLatticeOfElement (1 : AffineSL d) := by
      calc affineLatticeOfElement (p₁⁻¹ * p₂)
          = (p₁⁻¹ • ·) '' affineLatticeOfElement p₂ := by
              rw [← affineLatticeOfCoset_mk, ← affineLatticeOfCoset_mk, ← affineLatticeOfCoset_smul]
              rfl
        _ = (p₁⁻¹ • ·) '' affineLatticeOfElement p₁ := by
              rw [← affineLatticeOfCoset_mk p₁, ← affineLatticeOfCoset_mk p₂, hlat]
        _ = affineLatticeOfElement 1 := by
              rw [← affineLatticeOfCoset_mk p₁, ← affineLatticeOfCoset_smul]
              change affineLatticeOfCoset (QuotientGroup.mk (p₁⁻¹ * p₁)) = affineLatticeOfElement 1
              rw [inv_mul_cancel, affineLatticeOfCoset_mk]
    let q : AffineSL d := p₁⁻¹ * p₂
    have h0_mem : q • (0 : EuclideanSpace ℝ (Fin d)) ∈ affineLatticeOfElement (1 : AffineSL d) :=
      hlat1 ▸ ⟨0, congrArg (q • ·) (by ext i; simp)⟩
    obtain ⟨z₀, hz₀⟩ := mem_affineLatticeOfElement_iff.mp h0_mem
    have hq_trans : ∀ i : Fin d, (z₀ i : ℝ) = q.trans i := fun i ↦ by
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hz₀
      simp only [affineSL_smul_apply, lin_one, trans_one, sl_coe_one, Matrix.one_mulVec,
        Pi.zero_apply, add_zero, WithLp.ofLp_zero, Matrix.mulVec_zero, zero_add] at hi; exact hi
    have hcol : ∀ j : Fin d, ∃ w : Fin d → ℤ, ∀ i : Fin d, (w i : ℝ) = q.lin.1 i j := fun j ↦ by
      let ej : Fin d → ℤ := Pi.single j 1
      obtain ⟨wj, hwj⟩ := mem_affineLatticeOfElement_iff.mp
        (show q • WithLp.toLp 2 (fun k ↦ (ej k : ℝ)) ∈ affineLatticeOfElement (1 : AffineSL d) from
          hlat1 ▸ ⟨ej, rfl⟩)
      refine ⟨fun i ↦ wj i - z₀ i, fun i ↦ ?_⟩
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hwj
      simp only [affineSL_smul_apply, lin_one, trans_one, sl_coe_one, Matrix.one_mulVec,
        Pi.zero_apply, add_zero] at hi
      have hmul : q.lin.1.mulVec (fun k ↦ (ej k : ℝ)) i = q.lin.1 i j := by
        simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hmul, ← hq_trans i] at hi; push_cast; linarith
    classical
    let A : Matrix (Fin d) (Fin d) ℤ := fun i j ↦ Classical.choose (hcol j) i
    have hA_cast : (Int.castRingHom ℝ).mapMatrix A = q.lin.1 :=
      Matrix.ext fun i j ↦ Classical.choose_spec (hcol j) i
    have hAdet : A.det = 1 := Int.cast_injective (α := ℝ) <| by
      change (Int.castRingHom ℝ) A.det = (Int.castRingHom ℝ) (1 : ℤ)
      rw [RingHom.map_det, hA_cast, map_one]; exact q.lin.2
    exact (mem_affineSLIntSubgroup_iff q).mpr
      ⟨(mem_specialLinearIntSubgroup_iff _).mpr ⟨⟨A, hAdet⟩, Subtype.ext hA_cast⟩,
        fun i ↦ ⟨z₀ i, hq_trans i⟩⟩

/-- The image of `affineLatticeOfCoset` consists precisely of all translates of unimodular
lattices $g \mathbb{Z}^d + x$ ($g \in \mathrm{SL}(d, \mathbb{R})$, $x \in \mathbb{R}^d$). -/
theorem range_affineLatticeOfCoset (d : ℕ) :
    Set.range (affineLatticeOfCoset (d := d)) =
      {Λ | ∃ (g : SL(d, ℝ)) (x : EuclideanSpace ℝ (Fin d)),
        Λ = (fun v ↦ v + x) '' (unimodularLatticeOfMatrix g : Set (EuclideanSpace ℝ (Fin d)))} := by
  ext Λ; constructor
  · rintro ⟨q, rfl⟩; induction q using QuotientGroup.induction_on with | H p =>
    exact ⟨p.lin, WithLp.toLp 2 p.trans, by rw [affineLatticeOfCoset_mk,
      affineLatticeOfElement_eq_translate]⟩
  · rintro ⟨g, x, rfl⟩
    exact ⟨QuotientGroup.mk ⟨g, x.ofLp⟩, by
      rw [affineLatticeOfCoset_mk, affineLatticeOfElement_eq_translate]⟩
end AffineSLInt

/-- The space $Y_d = \mathrm{ASL}(d, \mathbb{R}) / \mathrm{ASL}(d, \mathbb{Z})$ of affine
unimodular lattices in $\mathbb{R}^d$. -/
abbrev AffineUnimodularSpace (d : ℕ) : Type := AffineSL d ⧸ affineSLIntSubgroup d

end PaperLib.Dynamics

end -- end `public section`

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise
open _root_.Dynamics

namespace PaperLib.Dynamics

private instance instIsClosedSpecialLinearIntSubgroup (d : ℕ) :
    IsClosed (specialLinearIntSubgroup d : Set SL(d, ℝ)) := isClosed_specialLinearIntSubgroup d
private instance instDiscreteTopologySpecialLinearIntSubgroup (d : ℕ) :
    DiscreteTopology (specialLinearIntSubgroup d) := discreteTopology_specialLinearIntSubgroup d
private instance instCountableSpecialLinearIntSubgroup (d : ℕ) :
    Countable (specialLinearIntSubgroup d) :=
  (specialLinearIntSubgroup d).countable_of_discreteTopology
private instance instCountableOpSpecialLinearInt (d : ℕ) :
    Countable (specialLinearIntSubgroup d).op :=
  (Subgroup.equivOp (specialLinearIntSubgroup d)).symm.injective.countable
private instance instCountableOpAffineSLInt (d : ℕ) : Countable (affineSLIntSubgroup d).op :=
  (Subgroup.equivOp (affineSLIntSubgroup d)).symm.injective.countable
private instance instSMulInvariantMeasureOpSL (d : ℕ) :
    SMulInvariantMeasure (specialLinearIntSubgroup d).op SL(d, ℝ) Measure.haar :=
  have _ := isMulRightInvariant_slHaar d
  ⟨fun γ s _ ↦ by
    change (Measure.haar : Measure SL(d, ℝ)) ((· * MulOpposite.unop γ.1) ⁻¹' s) = _
    exact measure_preimage_mul_right Measure.haar (MulOpposite.unop γ.1) s⟩
private instance instSMulInvariantMeasureOpAffineSL (d : ℕ) :
    SMulInvariantMeasure (affineSLIntSubgroup d).op (AffineSL d) (affineSLHaar d) :=
  ⟨fun γ s _ ↦ by
    change (affineSLHaar d) ((· * MulOpposite.unop γ.1) ⁻¹' s) = _
    exact measure_preimage_mul_right (affineSLHaar d) (MulOpposite.unop γ.1) s⟩

/-- The quotient measurable space on `SL(d, ℝ) ⧸ specialLinearIntSubgroup d` coincides with its
Borel $\sigma$-algebra. -/
instance instBorelSpaceQuotientSpecialLinearInt (d : ℕ) :
    BorelSpace (SL(d, ℝ) ⧸ specialLinearIntSubgroup d) :=
  ⟨QuotientGroup.continuous_mk.map_eq_borel QuotientGroup.mk_surjective⟩
/-- `AffineUnimodularSpace d` is Hausdorff (`T2Space`). -/
instance instT2SpaceAffineUnimodularSpace (d : ℕ) : T2Space (AffineUnimodularSpace d) :=
  QuotientGroup.instT2Space
/-- `AffineUnimodularSpace d` is second-countable. -/
instance instSecondCountableTopologyAffineUnimodularSpace (d : ℕ) :
    SecondCountableTopology (AffineUnimodularSpace d) := QuotientGroup.instSecondCountableTopology _
/-- `AffineUnimodularSpace d` is locally compact. -/
instance instLocallyCompactSpaceAffineUnimodularSpace (d : ℕ) :
    LocallyCompactSpace (AffineUnimodularSpace d) := QuotientGroup.instLocallyCompactSpace _
/-- The quotient measurable space on `AffineUnimodularSpace d` coincides with its Borel
$\sigma$-algebra. -/
instance instBorelSpaceAffineUnimodularSpace (d : ℕ) : BorelSpace (AffineUnimodularSpace d) :=
  ⟨QuotientGroup.continuous_mk.map_eq_borel QuotientGroup.mk_surjective⟩

/-! ### 4. Fundamental domains and canonical probability measures on `Y_d` and `X_d` -/

section FundamentalDomainsAndMeasures
private theorem exists_slFundDomain_aux {d : ℕ} (hd : 1 ≤ d) :
    ∃ F : Set SL(d, ℝ), MeasurableSet F ∧
      (∀ g : SL(d, ℝ), ∃! γ : specialLinearIntSubgroup d, g * (γ : SL(d, ℝ)) ∈ F) ∧
      0 < (Measure.haar : Measure SL(d, ℝ)) F ∧ (Measure.haar : Measure SL(d, ℝ)) F < ⊤ := by
  obtain ⟨Ω, -, hΩ_meas, hΩ_uniq⟩ :=
    BanachPropertyT.exists_borel_fundamentalDomain_subset_siegelLeftSet (n := d) hd
  let F : Set SL(d, ℝ) := Inv.inv '' Ω
  have hF_eq : F = Inv.inv ⁻¹' Ω := by
    ext g; exact ⟨fun ⟨x, hx, hxg⟩ ↦ by simpa [← hxg] using hx,
      fun hg ↦ ⟨g⁻¹, hg, inv_inv g⟩⟩
  have hF_meas : MeasurableSet F := hF_eq ▸ continuous_inv.measurable hΩ_meas
  have hF_uniq : ∀ g : SL(d, ℝ), ∃! γ : specialLinearIntSubgroup d, g * (γ : SL(d, ℝ)) ∈ F := by
    intro g; obtain ⟨γ, hγ, huniq⟩ := hΩ_uniq g⁻¹
    refine ⟨γ⁻¹, ?_, fun γ' hγ' ↦ ?_⟩
    · change g * (γ : SL(d, ℝ))⁻¹ ∈ F
      rw [hF_eq, mem_preimage, mul_inv_rev, inv_inv]; exact hγ
    · change g * (γ' : SL(d, ℝ)) ∈ F at hγ'
      rw [hF_eq, mem_preimage, mul_inv_rev] at hγ'
      rw [← inv_inv γ', huniq γ'⁻¹ hγ']
  have hF_lt_top : (Measure.haar : Measure SL(d, ℝ)) F < ⊤ := by
    obtain ⟨-, ⟨μ₀, hHaar₀, -, hLat₀⟩⟩ := borelHarishChandra_pglIntLattice_proof hd
    have _ := hHaar₀
    have _ : MeasurableConstSMul (specialLinearIntSubgroup d) SL(d, ℝ) :=
      ⟨fun γ ↦ (continuous_const_mul (γ : SL(d, ℝ))).measurable⟩
    have _ : SMulInvariantMeasure (specialLinearIntSubgroup d) SL(d, ℝ) μ₀ :=
      ⟨fun γ _ _ ↦ measure_preimage_mul μ₀ (γ : SL(d, ℝ)) _⟩
    have hfd₀ : IsFundamentalDomain (specialLinearIntSubgroup d) Ω μ₀ :=
      IsFundamentalDomain.mk' hΩ_meas.nullMeasurableSet hΩ_uniq
    have hμ₀_lt : μ₀ Ω < ⊤ := (hfd₀.covolume_eq_volume μ₀).symm ▸ hLat₀.covolume_lt_top
    have hμ : (Measure.haar : Measure SL(d, ℝ)) =
        Measure.haarScalarFactor (Measure.haar : Measure SL(d, ℝ)) μ₀ • μ₀ :=
      Measure.isMulLeftInvariant_eq_smul (Measure.haar : Measure SL(d, ℝ)) μ₀
    have hΩ_lt : (Measure.haar : Measure SL(d, ℝ)) Ω < ⊤ := by
      rw [hμ, smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hμ₀_lt
    have _ := isInvInvariant_slHaar d; rwa [hF_eq, Measure.measure_preimage_inv]
  have hF_pos : 0 < (Measure.haar : Measure SL(d, ℝ)) F := by
    have _ : SMulInvariantMeasure (specialLinearIntSubgroup d).op SL(d, ℝ) Measure.haar :=
      instSMulInvariantMeasureOpSL d
    have hfd_F : IsFundamentalDomain (specialLinearIntSubgroup d).op F Measure.haar := by
      refine IsFundamentalDomain.mk' hF_meas.nullMeasurableSet fun g ↦ ?_
      obtain ⟨γ, hγ, huniq⟩ := hF_uniq g
      refine ⟨(specialLinearIntSubgroup d).equivOp γ, hγ, fun δ hδ ↦ ?_⟩
      exact (specialLinearIntSubgroup d).equivOp.symm.injective
        ((Equiv.symm_apply_apply _ _).trans
          (huniq ((specialLinearIntSubgroup d).equivOp.symm δ) hδ).symm).symm
    exact pos_iff_ne_zero.mpr (hfd_F.measure_ne_zero (NeZero.ne Measure.haar))
  exact ⟨F, hF_meas, hF_uniq, hF_pos, hF_lt_top⟩

/-- Borel right-action fundamental domain `slFundDomain d ⊆ SL(d, ℝ)` for
`specialLinearIntSubgroup d` with finite positive Haar measure (`Set.univ` when `d = 0`). -/
noncomputable def slFundDomain (d : ℕ) : Set SL(d, ℝ) :=
  if hd : 1 ≤ d then (exists_slFundDomain_aux hd).choose else Set.univ
/-- In dimension $d = 0$, `slFundDomain 0` is `Set.univ`. -/
@[simp] theorem slFundDomain_zero : slFundDomain 0 = Set.univ := by simp [slFundDomain]
/-- `slFundDomain d` is Borel measurable in `SL(d, ℝ)`. -/
theorem measurableSet_slFundDomain (d : ℕ) : MeasurableSet (slFundDomain d) := by
  dsimp only [slFundDomain]; split_ifs with hd
  exacts [(exists_slFundDomain_aux hd).choose_spec.1, MeasurableSet.univ]
/-- Every element `g : SL(d, ℝ)` has a unique right translate `g * γ ∈ slFundDomain d`. -/
theorem existsUnique_slFundDomain (d : ℕ) (g : SL(d, ℝ)) :
    ∃! γ : specialLinearIntSubgroup d, g * (γ : SL(d, ℝ)) ∈ slFundDomain d := by
  dsimp only [slFundDomain]; split_ifs with hd
  · exact (exists_slFundDomain_aux hd).choose_spec.2.1 g
  · have hd0 : d = 0 := by omega
    subst hd0; exact ⟨1, trivial, fun γ _ ↦ Subsingleton.elim γ 1⟩
/-- `slFundDomain d` is a measurable right-action fundamental domain for
`(specialLinearIntSubgroup d).op` with respect to `Measure.haar`. -/
theorem isFundamentalDomain_slFundDomain (d : ℕ) :
    IsFundamentalDomain (specialLinearIntSubgroup d).op (slFundDomain d) Measure.haar := by
  refine IsFundamentalDomain.mk' (measurableSet_slFundDomain d).nullMeasurableSet fun g ↦ ?_
  obtain ⟨γ, hγ, huniq⟩ := existsUnique_slFundDomain d g
  refine ⟨(specialLinearIntSubgroup d).equivOp γ, hγ, fun δ hδ ↦ ?_⟩
  exact (specialLinearIntSubgroup d).equivOp.symm.injective
    ((Equiv.symm_apply_apply _ _).trans
      (huniq ((specialLinearIntSubgroup d).equivOp.symm δ) hδ).symm).symm
/-- `slFundDomain d` has strictly positive Haar measure in `SL(d, ℝ)`. -/
theorem slFundDomain_measure_pos (d : ℕ) :
    0 < (Measure.haar : Measure SL(d, ℝ)) (slFundDomain d) := by
  dsimp only [slFundDomain]; split_ifs with hd
  exacts [(exists_slFundDomain_aux hd).choose_spec.2.2.1,
    Measure.measure_univ_pos.mpr (NeZero.ne Measure.haar)]
/-- `slFundDomain d` has finite Haar measure in `SL(d, ℝ)`. -/
theorem slFundDomain_measure_lt_top (d : ℕ) :
    (Measure.haar : Measure SL(d, ℝ)) (slFundDomain d) < ⊤ := by
  dsimp only [slFundDomain]; split_ifs with hd
  · exact (exists_slFundDomain_aux hd).choose_spec.2.2.2
  · have hd0 : d = 0 := by omega
    subst hd0; rw [show (Set.univ : Set SL(0, ℝ)) = {1} from
      Set.eq_singleton_iff_unique_mem.mpr ⟨trivial, fun x _ ↦ Subsingleton.elim x 1⟩]
    exact isCompact_singleton.measure_lt_top
private lemma slFundDomain_measure_ne_zero (d : ℕ) :
    (Measure.haar : Measure SL(d, ℝ)) (slFundDomain d) ≠ 0 := (slFundDomain_measure_pos d).ne'
private lemma slFundDomain_measure_ne_top (d : ℕ) :
    (Measure.haar : Measure SL(d, ℝ)) (slFundDomain d) ≠ ⊤ := (slFundDomain_measure_lt_top d).ne

/-- Right-action fundamental domain `affineSLFundamentalDomain d ⊆ AffineSL d` for
`affineSLIntSubgroup d`, consisting of `(g, g *ᵥ y)` with `g ∈ slFundDomain d`, `y ∈ [0, 1)^d`. -/
def affineSLFundamentalDomain (d : ℕ) : Set (AffineSL d) :=
  {p | p.lin ∈ slFundDomain d ∧
    ∃ y ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1), p.trans = p.lin.1.mulVec y}
/-- Definitional unfolding of `PaperLib.Dynamics.affineSLFundamentalDomain`. -/
theorem affineSLFundamentalDomain_def (d : ℕ) :
    affineSLFundamentalDomain d = {p | p.lin ∈ slFundDomain d ∧
      ∃ y ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1), p.trans = p.lin.1.mulVec y} := by
  rw [affineSLFundamentalDomain]
/-- Membership characterization for `PaperLib.Dynamics.affineSLFundamentalDomain`. -/
@[simp, grind =] theorem mem_affineSLFundamentalDomain_iff {d : ℕ} {p : AffineSL d} :
    p ∈ affineSLFundamentalDomain d ↔
      p.lin ∈ slFundDomain d ∧
        p.lin⁻¹.1.mulVec p.trans ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := by
  rw [affineSLFundamentalDomain_def]
  refine ⟨fun ⟨hlin, y, hy, htr⟩ ↦ ⟨hlin, ?_⟩, fun ⟨hlin, hy⟩ ↦ ⟨hlin, _, hy, ?_⟩⟩
  · rwa [htr, sl_inv_mulVec_cancel]
  · rw [sl_mul_inv_mulVec_cancel]

/-- `affineSLFundamentalDomain d` is Borel measurable in `AffineSL d`. -/
theorem measurableSet_affineSLFundamentalDomain (d : ℕ) :
    MeasurableSet (affineSLFundamentalDomain d) := by
  rw [show affineSLFundamentalDomain d = (AffineSL.lin ⁻¹' slFundDomain d) ∩
      ((fun p : AffineSL d ↦ p.lin⁻¹.1.mulVec p.trans) ⁻¹'
        Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)) by
    ext p; simp [mem_affineSLFundamentalDomain_iff]]
  refine ((measurable_lin d) (measurableSet_slFundDomain d)).inter ?_
  exact ((continuous_sl_mulVec d).comp
    ((continuous_lin d).inv.prodMk (continuous_trans d))).measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)

private lemma add_int_mem_Ico_iff (r : ℝ) (k : ℤ) :
    r + (k : ℝ) ∈ Set.Ico (0 : ℝ) 1 ↔ k = -⌊r⌋ := by
  simp only [Set.mem_Ico]
  constructor
  · rintro ⟨h0, h1⟩
    have hf : ⌊r⌋ = -k := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega
  · rintro rfl; push_cast
    exact ⟨by linarith [Int.floor_le r], by linarith [Int.lt_floor_add_one r]⟩

/-- `affineSLFundamentalDomain d` is a measurable right-action fundamental domain for
`(affineSLIntSubgroup d).op` with respect to `affineSLHaar d`. -/
theorem isFundamentalDomain_affineSLFundamentalDomain (d : ℕ) :
    IsFundamentalDomain (affineSLIntSubgroup d).op (affineSLFundamentalDomain d)
      (affineSLHaar d) := by
  refine IsFundamentalDomain.mk' (measurableSet_affineSLFundamentalDomain d).nullMeasurableSet
    fun p ↦ ?_
  obtain ⟨γSL, hγSL, hγSL_uniq⟩ := existsUnique_slFundDomain d p.lin
  obtain ⟨γZ, hγZ⟩ := (mem_specialLinearIntSubgroup_iff _).mp γSL.2
  let w : Fin d → ℝ := (p.lin * (γSL : SL(d, ℝ)))⁻¹.1.mulVec p.trans
  let k : Fin d → ℤ := fun i ↦ -⌊w i⌋
  let z : Fin d → ℤ := γZ.1.mulVec k
  let γ : affineSLIntSubgroup d :=
    ⟨⟨(γSL : SL(d, ℝ)), fun i ↦ (z i : ℝ)⟩,
      (mem_affineSLIntSubgroup_iff _).mpr ⟨γSL.2, fun i ↦ ⟨z i, rfl⟩⟩⟩
  have hmul_eq : ∀ (n : Fin d → ℤ),
      (p.lin * (γSL : SL(d, ℝ)))⁻¹.1.mulVec (p.trans + p.lin.1.mulVec (fun i ↦ (n i : ℝ))) =
        w + fun i ↦ ((γZ⁻¹.1.mulVec n i : ℤ) : ℝ) := fun n ↦ by
    have hinv : (γSL : SL(d, ℝ))⁻¹ = Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γZ⁻¹ := by
      rw [← hγZ, map_inv]
    rw [Matrix.mulVec_add]; congr 1
    rw [mul_inv_rev, ← sl_mulVec_mulVec, sl_inv_mulVec_cancel, hinv, slInt_map_coe]
    ext i; simp [Matrix.mulVec, dotProduct]
  refine ⟨(affineSLIntSubgroup d).equivOp γ, ?_, fun δ hδ ↦ ?_⟩
  · change p * (γ : AffineSL d) ∈ affineSLFundamentalDomain d
    rw [mem_affineSLFundamentalDomain_iff]; refine ⟨hγSL, ?_⟩
    change (p.lin * (γSL : SL(d, ℝ)))⁻¹.1.mulVec
      (p.trans + p.lin.1.mulVec (fun i ↦ (z i : ℝ))) ∈ _
    rw [hmul_eq z, show γZ⁻¹.1.mulVec z = k from sl_inv_mulVec_cancel γZ k]
    exact fun i _ ↦ (add_int_mem_Ico_iff (w i) (k i)).mpr rfl
  · have hδ' : p * ((affineSLIntSubgroup d).equivOp.symm δ : AffineSL d) ∈
        affineSLFundamentalDomain d := hδ
    rw [mem_affineSLFundamentalDomain_iff] at hδ'
    let γ' : affineSLIntSubgroup d := (affineSLIntSubgroup d).equivOp.symm δ
    have hlin' : (⟨γ'.1.lin, ((mem_affineSLIntSubgroup_iff _).mp γ'.2).1⟩ :
        specialLinearIntSubgroup d) = γSL := hγSL_uniq _ hδ'.1
    have hlin_coe : γ'.1.lin = (γSL : SL(d, ℝ)) := congrArg Subtype.val hlin'
    choose z' hz' using ((mem_affineSLIntSubgroup_iff _).mp γ'.2).2
    have htrans_coe : γ'.1.trans = fun i ↦ (z' i : ℝ) := funext fun i ↦ (hz' i).symm
    have hcube := hδ'.2
    change (p.lin * γ'.1.lin)⁻¹.1.mulVec (p.trans + p.lin.1.mulVec γ'.1.trans) ∈ _ at hcube
    rw [hlin_coe, htrans_coe, hmul_eq z'] at hcube
    have hk' : γZ⁻¹.1.mulVec z' = k := funext fun i ↦
      (add_int_mem_Ico_iff (w i) (γZ⁻¹.1.mulVec z' i)).mp (hcube i trivial)
    have hz'_eq : z' = z := by
      calc z' = γZ.1.mulVec (γZ⁻¹.1.mulVec z') := (sl_mul_inv_mulVec_cancel γZ z').symm
        _ = γZ.1.mulVec k := by rw [hk']
    have hγ'_eq : γ' = γ :=
      Subtype.ext (AffineSL.ext hlin_coe (htrans_coe.trans (congrArg (fun n i ↦ (n i : ℝ)) hz'_eq)))
    exact (affineSLIntSubgroup d).equivOp.symm.injective (by simpa [γ'] using hγ'_eq)

private def shearProdHomeomorph (d : ℕ) : SL(d, ℝ) × (Fin d → ℝ) ≃ₜ AffineSL d where
  toFun q := ⟨q.1, q.1.1.mulVec q.2⟩
  invFun p := (p.lin, p.lin⁻¹.1.mulVec p.trans)
  left_inv q := Prod.ext rfl (sl_inv_mulVec_cancel q.1 q.2)
  right_inv p := AffineSL.ext rfl (sl_mul_inv_mulVec_cancel p.lin p.trans)
  continuous_toFun :=
    toProdHomeomorph.symm.continuous.comp (continuous_fst.prodMk (continuous_sl_mulVec d))
  continuous_invFun := (continuous_lin d).prodMk
    ((continuous_sl_mulVec d).comp ((continuous_lin d).inv.prodMk (continuous_trans d)))

private lemma measurePreserving_shearProdHomeomorph (d : ℕ) :
    MeasurePreserving (shearProdHomeomorph d)
      ((Measure.haar : Measure SL(d, ℝ)).prod volume) (affineSLHaar d) := by
  have hskew : MeasurePreserving
      (fun q : SL(d, ℝ) × (Fin d → ℝ) ↦ (q.1, q.1.1.mulVec q.2))
      ((Measure.haar : Measure SL(d, ℝ)).prod volume)
      ((Measure.haar : Measure SL(d, ℝ)).prod volume) :=
    (MeasurePreserving.id (Measure.haar : Measure SL(d, ℝ))).skew_product
      (continuous_sl_mulVec d).measurable
      (Eventually.of_forall fun g ↦ (measurePreserving_mulVec_volume_pi g).map_eq)
  have hcomp : (shearProdHomeomorph d : SL(d, ℝ) × (Fin d → ℝ) → AffineSL d) =
      toProdHomeomorph.symm ∘ (fun q : SL(d, ℝ) × (Fin d → ℝ) ↦ (q.1, q.1.1.mulVec q.2)) := rfl
  rw [hcomp]
  exact MeasurePreserving.comp
    ⟨toProdHomeomorph.symm.continuous.measurable, by rw [affineSLHaar_def]⟩ hskew

private lemma preimage_shearProd_affineSLFundamentalDomain (d : ℕ) :
    (shearProdHomeomorph d) ⁻¹' affineSLFundamentalDomain d =
      slFundDomain d ×ˢ Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := by
  ext ⟨g, y⟩
  change (⟨g, g.1.mulVec y⟩ : AffineSL d) ∈ affineSLFundamentalDomain d ↔ _
  rw [mem_affineSLFundamentalDomain_iff]; dsimp only; rw [sl_inv_mulVec_cancel]; rfl

private lemma volume_unitCube_eq_one (d : ℕ) :
    (volume : Measure (Fin d → ℝ)) (Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)) = 1 := by
  rw [Real.volume_pi_Ico]; simp

/-- The Haar measure of `affineSLFundamentalDomain d` equals `Measure.haar (slFundDomain d)`. -/
theorem affineSLHaar_affineSLFundamentalDomain (d : ℕ) :
    affineSLHaar d (affineSLFundamentalDomain d) =
      (Measure.haar : Measure SL(d, ℝ)) (slFundDomain d) := by
  rw [← (measurePreserving_shearProdHomeomorph d).measure_preimage
      (measurableSet_affineSLFundamentalDomain d).nullMeasurableSet,
    preimage_shearProd_affineSLFundamentalDomain, Measure.prod_prod,
    volume_unitCube_eq_one, mul_one]

/-- `affineSLFundamentalDomain d` has strictly positive `affineSLHaar d` measure. -/
theorem affineSLHaar_affineSLFundamentalDomain_pos (d : ℕ) :
    0 < affineSLHaar d (affineSLFundamentalDomain d) := by
  rw [affineSLHaar_affineSLFundamentalDomain]; exact slFundDomain_measure_pos d
/-- `affineSLFundamentalDomain d` has finite `affineSLHaar d` measure. -/
theorem affineSLHaar_affineSLFundamentalDomain_lt_top (d : ℕ) :
    affineSLHaar d (affineSLFundamentalDomain d) < ⊤ := by
  rw [affineSLHaar_affineSLFundamentalDomain]; exact slFundDomain_measure_lt_top d
private lemma affineSLHaar_affineSLFundamentalDomain_ne_zero (d : ℕ) :
    affineSLHaar d (affineSLFundamentalDomain d) ≠ 0 :=
  (affineSLHaar_affineSLFundamentalDomain_pos d).ne'
private lemma affineSLHaar_affineSLFundamentalDomain_ne_top (d : ℕ) :
    affineSLHaar d (affineSLFundamentalDomain d) ≠ ⊤ :=
  (affineSLHaar_affineSLFundamentalDomain_lt_top d).ne

/-- Canonical normalized $\mathrm{ASL}(d, \mathbb{R})$-invariant Haar probability measure $\mu_d$
on $Y_d = \mathrm{ASL}(d, \mathbb{R}) / \mathrm{ASL}(d, \mathbb{Z})$. -/
noncomputable def affineUnimodularMeasure (d : ℕ) : Measure (AffineUnimodularSpace d) :=
  QuotientGroup.quotientProbMeasure (affineSLIntSubgroup d) (affineSLHaar d)
    (affineSLFundamentalDomain d)
/-- Definitional unfolding of `PaperLib.Dynamics.affineUnimodularMeasure`. -/
theorem affineUnimodularMeasure_def (d : ℕ) :
    affineUnimodularMeasure d = QuotientGroup.quotientProbMeasure (affineSLIntSubgroup d)
      (affineSLHaar d) (affineSLFundamentalDomain d) := by rw [affineUnimodularMeasure]
/-- `affineUnimodularMeasure d` is a probability measure on `AffineUnimodularSpace d`. -/
instance instIsProbabilityMeasureAffineUnimodularMeasure (d : ℕ) :
    IsProbabilityMeasure (affineUnimodularMeasure d) :=
  QuotientGroup.isProbabilityMeasure_quotientProbMeasure
    (affineSLHaar_affineSLFundamentalDomain_ne_zero d)
    (affineSLHaar_affineSLFundamentalDomain_ne_top d)
/-- `affineUnimodularMeasure d` is left `AffineSL d`-invariant. -/
instance instSMulInvariantMeasureAffineUnimodularMeasure (d : ℕ) :
    SMulInvariantMeasure (AffineSL d) (AffineUnimodularSpace d) (affineUnimodularMeasure d) :=
  QuotientGroup.smulInvariantMeasure_quotientProbMeasure
    (isFundamentalDomain_affineSLFundamentalDomain d)
/-- `affineUnimodularMeasure d` is positive on nonempty open subsets. -/
instance instIsOpenPosMeasureAffineUnimodularMeasure (d : ℕ) :
    (affineUnimodularMeasure d).IsOpenPosMeasure :=
  QuotientGroup.isOpenPosMeasure_quotientProbMeasure
    (isFundamentalDomain_affineSLFundamentalDomain d)
    (affineSLHaar_affineSLFundamentalDomain_ne_zero d)
    (affineSLHaar_affineSLFundamentalDomain_ne_top d)

/-- **Uniqueness of $\mu_d$:** every left $\mathrm{ASL}(d, \mathbb{R})$-invariant Borel
probability measure on $Y_d$ equals `affineUnimodularMeasure d`. -/
theorem eq_affineUnimodularMeasure_of_smulInvariant (d : ℕ)
    {m : Measure (AffineUnimodularSpace d)} [IsProbabilityMeasure m]
    [SMulInvariantMeasure (AffineSL d) (AffineUnimodularSpace d) m] :
    m = affineUnimodularMeasure d := eq_of_smulInvariant_probabilityMeasure_quotient

/-- Canonical normalized $\mathrm{SL}(d, \mathbb{R})$-invariant Haar probability measure on
$X_d = \mathrm{SL}(d, \mathbb{R}) / \mathrm{SL}(d, \mathbb{Z})$. -/
noncomputable def slQuotientProbMeasure (d : ℕ) :
    Measure (SL(d, ℝ) ⧸ specialLinearIntSubgroup d) :=
  QuotientGroup.quotientProbMeasure (specialLinearIntSubgroup d) Measure.haar (slFundDomain d)
/-- Definitional unfolding of `PaperLib.Dynamics.slQuotientProbMeasure`. -/
theorem slQuotientProbMeasure_def (d : ℕ) :
    slQuotientProbMeasure d = QuotientGroup.quotientProbMeasure
      (specialLinearIntSubgroup d) Measure.haar (slFundDomain d) := by rw [slQuotientProbMeasure]
/-- `slQuotientProbMeasure d` is a probability measure on $X_d$. -/
instance instIsProbabilityMeasureSLQuotientProbMeasure (d : ℕ) :
    IsProbabilityMeasure (slQuotientProbMeasure d) :=
  QuotientGroup.isProbabilityMeasure_quotientProbMeasure
    (slFundDomain_measure_ne_zero d) (slFundDomain_measure_ne_top d)
/-- `slQuotientProbMeasure d` is left `SL(d, ℝ)`-invariant. -/
instance instSMulInvariantMeasureSLQuotientProbMeasure (d : ℕ) :
    SMulInvariantMeasure SL(d, ℝ) (SL(d, ℝ) ⧸ specialLinearIntSubgroup d)
      (slQuotientProbMeasure d) :=
  have _ := isMulRightInvariant_slHaar d
  QuotientGroup.smulInvariantMeasure_quotientProbMeasure (isFundamentalDomain_slFundDomain d)
/-- `slQuotientProbMeasure d` is positive on nonempty open subsets. -/
instance instIsOpenPosMeasureSLQuotientProbMeasure (d : ℕ) :
    (slQuotientProbMeasure d).IsOpenPosMeasure :=
  have _ := isMulRightInvariant_slHaar d
  QuotientGroup.isOpenPosMeasure_quotientProbMeasure (isFundamentalDomain_slFundDomain d)
    (slFundDomain_measure_ne_zero d) (slFundDomain_measure_ne_top d)

/-- **Uniqueness on $X_d$:** every left $\mathrm{SL}(d, \mathbb{R})$-invariant Borel probability
measure on `SL(d, ℝ) ⧸ specialLinearIntSubgroup d` equals `slQuotientProbMeasure d`. -/
theorem eq_slQuotientProbMeasure_of_smulInvariant (d : ℕ)
    {m : Measure (SL(d, ℝ) ⧸ specialLinearIntSubgroup d)} [IsProbabilityMeasure m]
    [SMulInvariantMeasure SL(d, ℝ) (SL(d, ℝ) ⧸ specialLinearIntSubgroup d) m] :
    m = slQuotientProbMeasure d := eq_of_smulInvariant_probabilityMeasure_quotient
end FundamentalDomainsAndMeasures

/-! ### 5. Disintegration over `X_d`, affine first moment, rescaling, and `d = 2` witness -/

section DisintegrationAndFirstMoment
/-- Natural bundle projection $Y_d \to X_d$ sending $(g, x)\,\mathrm{ASL}(d, \mathbb{Z})$ to
$g\,\mathrm{SL}(d, \mathbb{Z})$. -/
def projLinearQuotient {d : ℕ} :
    AffineUnimodularSpace d → SL(d, ℝ) ⧸ specialLinearIntSubgroup d :=
  Quotient.lift (fun p : AffineSL d ↦ QuotientGroup.mk p.lin) fun a b hab ↦ by
    rw [QuotientGroup.eq]
    exact ((mem_affineSLIntSubgroup_iff _).mp (QuotientGroup.leftRel_apply.mp hab)).1
/-- Definitional unfolding of `PaperLib.Dynamics.projLinearQuotient`. -/
theorem projLinearQuotient_def {d : ℕ} (Λ : AffineUnimodularSpace d) :
    projLinearQuotient Λ =
      Quotient.lift (fun p : AffineSL d ↦ QuotientGroup.mk p.lin) (fun a b hab ↦ by
        rw [QuotientGroup.eq]
        exact ((mem_affineSLIntSubgroup_iff _).mp (QuotientGroup.leftRel_apply.mp hab)).1) Λ := by
  rw [projLinearQuotient]
/-- Evaluation of `PaperLib.Dynamics.projLinearQuotient` on `QuotientGroup.mk p`. -/
@[simp, grind =] theorem projLinearQuotient_mk {d : ℕ} (p : AffineSL d) :
    projLinearQuotient (QuotientGroup.mk p) = QuotientGroup.mk p.lin := by
  rw [projLinearQuotient_def]; rfl
/-- `projLinearQuotient` is continuous. -/
@[fun_prop] theorem continuous_projLinearQuotient (d : ℕ) :
    Continuous (projLinearQuotient (d := d)) :=
  (QuotientGroup.isQuotientMap_mk (affineSLIntSubgroup d)).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp (continuous_lin d))
/-- `projLinearQuotient` is measurable. -/
@[fun_prop] theorem measurable_projLinearQuotient (d : ℕ) :
    Measurable (projLinearQuotient (d := d)) := (continuous_projLinearQuotient d).measurable

/-- `projLinearQuotient` pushes `affineUnimodularMeasure d` forward to `slQuotientProbMeasure d`. -/
theorem measurePreserving_projLinearQuotient (d : ℕ) :
    MeasurePreserving (projLinearQuotient (d := d))
      (affineUnimodularMeasure d) (slQuotientProbMeasure d) := by
  refine ⟨measurable_projLinearQuotient d, ?_⟩; ext A hA
  rw [Measure.map_apply (measurable_projLinearQuotient d) hA, affineUnimodularMeasure_def,
    QuotientGroup.quotientProbMeasure_apply_of_ne_zero_ne_top
      (affineSLHaar_affineSLFundamentalDomain_ne_zero d)
      (affineSLHaar_affineSLFundamentalDomain_ne_top d)
      (hA.preimage (measurable_projLinearQuotient d)),
    affineSLHaar_affineSLFundamentalDomain, slQuotientProbMeasure_def,
    QuotientGroup.quotientProbMeasure_apply_of_ne_zero_ne_top
      (slFundDomain_measure_ne_zero d) (slFundDomain_measure_ne_top d) hA]
  have hpre : (shearProdHomeomorph d) ⁻¹'
      ((QuotientGroup.mk ⁻¹' (projLinearQuotient ⁻¹' A)) ∩ affineSLFundamentalDomain d) =
      ((QuotientGroup.mk ⁻¹' A) ∩ slFundDomain d) ×ˢ
        Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1) := by
    ext ⟨g, y⟩
    change (projLinearQuotient (QuotientGroup.mk ⟨g, g.1.mulVec y⟩) ∈ A ∧
      (⟨g, g.1.mulVec y⟩ : AffineSL d) ∈ affineSLFundamentalDomain d) ↔ _
    rw [projLinearQuotient_mk, mem_affineSLFundamentalDomain_iff]
    dsimp only; rw [sl_inv_mulVec_cancel]
    simp only [Set.mem_prod, Set.mem_inter_iff, Set.mem_preimage]
    exact and_assoc.symm
  have hm : MeasurableSet
      ((QuotientGroup.mk ⁻¹' (projLinearQuotient ⁻¹' A)) ∩ affineSLFundamentalDomain d) :=
    ((hA.preimage (measurable_projLinearQuotient d)).preimage QuotientGroup.measurable_coe).inter
      (measurableSet_affineSLFundamentalDomain d)
  rw [← (measurePreserving_shearProdHomeomorph d).measure_preimage hm.nullMeasurableSet, hpre,
    Measure.prod_prod, volume_unitCube_eq_one, mul_one]

/-- **Pullback formula for `SL(d, ℤ)`-invariant functions on `X_d`.** -/
theorem lintegral_affineUnimodularMeasure_comp_projLinearQuotient (d : ℕ)
    {f : SL(d, ℝ) ⧸ specialLinearIntSubgroup d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Λ, f (projLinearQuotient Λ) ∂(affineUnimodularMeasure d) =
      ∫⁻ x, f x ∂(slQuotientProbMeasure d) :=
  (measurePreserving_projLinearQuotient d).lintegral_comp hf

/-- **Disintegration of `μ_d` over `slFundDomain d × [0, 1)^d`.** -/
theorem lintegral_affineUnimodularMeasure_disintegrate (d : ℕ)
    {F : AffineUnimodularSpace d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ Λ, F Λ ∂(affineUnimodularMeasure d) =
      ((Measure.haar : Measure SL(d, ℝ)) (slFundDomain d))⁻¹ *
        ∫⁻ g in slFundDomain d,
          ∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
            F (QuotientGroup.mk ⟨g, g.1.mulVec y⟩) ∂volume ∂Measure.haar := by
  have hcomp : Measurable fun q : SL(d, ℝ) × (Fin d → ℝ) ↦
      F (QuotientGroup.mk (shearProdHomeomorph d q)) :=
    hF.comp (QuotientGroup.measurable_coe.comp (shearProdHomeomorph d).continuous.measurable)
  rw [affineUnimodularMeasure_def, QuotientGroup.quotientProbMeasure_of_ne_zero_ne_top
      (affineSLHaar_affineSLFundamentalDomain_ne_zero d)
      (affineSLHaar_affineSLFundamentalDomain_ne_top d),
    lintegral_smul_measure, QuotientGroup.quotientMeasure_def,
    lintegral_map hF QuotientGroup.measurable_coe, affineSLHaar_affineSLFundamentalDomain,
    smul_eq_mul]
  congr 1
  have hmp : MeasurePreserving (shearProdHomeomorph d)
      (((Measure.haar : Measure SL(d, ℝ)).prod volume).restrict
        (slFundDomain d ×ˢ Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)))
      ((affineSLHaar d).restrict (affineSLFundamentalDomain d)) := by
    rw [← preimage_shearProd_affineSLFundamentalDomain d]
    exact (measurePreserving_shearProdHomeomorph d).restrict_preimage
      (measurableSet_affineSLFundamentalDomain d)
  change ∫⁻ a in affineSLFundamentalDomain d, (F ∘ QuotientGroup.mk) a ∂affineSLHaar d = _
  rw [← hmp.lintegral_comp (hF.comp QuotientGroup.measurable_coe)]
  exact setLIntegral_prod (fun q ↦ F (QuotientGroup.mk (shearProdHomeomorph d q)))
    hcomp.aemeasurable

/-- Real-normalized scaling form of `lintegral_affineUnimodularMeasure_disintegrate`. -/
theorem lintegral_affineUnimodularMeasure_disintegrate_real (d : ℕ)
    {F : AffineUnimodularSpace d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ Λ, F Λ ∂(affineUnimodularMeasure d) =
      ENNReal.ofReal ((Measure.haar : Measure SL(d, ℝ)).real (slFundDomain d))⁻¹ •
        ∫⁻ g in slFundDomain d,
          ∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
            F (QuotientGroup.mk ⟨g, g.1.mulVec y⟩) ∂volume ∂Measure.haar := by
  rw [lintegral_affineUnimodularMeasure_disintegrate d hF, smul_eq_mul, Measure.real,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos (slFundDomain_measure_ne_zero d)
      (slFundDomain_measure_ne_top d)), ENNReal.ofReal_toReal (slFundDomain_measure_ne_top d)]

private def intPiAddSubgroup (d : ℕ) : AddSubgroup (Fin d → ℝ) :=
  AddSubgroup.pi Set.univ fun _ ↦ AddSubgroup.zmultiples (1 : ℝ)

private lemma mem_intPiAddSubgroup_iff {d : ℕ} (v : Fin d → ℝ) :
    v ∈ intPiAddSubgroup d ↔ ∀ i : Fin d, ∃ z : ℤ, (z : ℝ) = v i := by
  simp only [intPiAddSubgroup, AddSubgroup.mem_pi, Set.mem_univ, forall_true_left,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]

private noncomputable def intPiEquiv (d : ℕ) : (Fin d → ℤ) ≃ intPiAddSubgroup d where
  toFun z := ⟨fun i ↦ (z i : ℝ), (mem_intPiAddSubgroup_iff _).mpr fun i ↦ ⟨z i, rfl⟩⟩
  invFun v i := Classical.choose ((mem_intPiAddSubgroup_iff v.1).mp v.2 i)
  left_inv z := funext fun i ↦ Int.cast_injective (α := ℝ)
    (Classical.choose_spec ((mem_intPiAddSubgroup_iff _).mp
      ((mem_intPiAddSubgroup_iff _).mpr fun i ↦ ⟨z i, rfl⟩) i))
  right_inv v := Subtype.ext (funext fun i ↦
    Classical.choose_spec ((mem_intPiAddSubgroup_iff v.1).mp v.2 i))

private instance instCountableIntPiAddSubgroup (d : ℕ) : Countable (intPiAddSubgroup d) :=
  (intPiEquiv d).symm.injective.countable

private lemma isAddFundamentalDomain_unitCube (d : ℕ) :
    IsAddFundamentalDomain (intPiAddSubgroup d)
      (Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)) volume := by
  refine IsAddFundamentalDomain.mk'
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet fun y ↦ ?_
  let v₀ : intPiAddSubgroup d :=
    ⟨fun i ↦ ((-⌊y i⌋ : ℤ) : ℝ), (mem_intPiAddSubgroup_iff _).mpr fun i ↦ ⟨-⌊y i⌋, rfl⟩⟩
  refine ⟨v₀, fun i _ ↦ ?_, fun v hv ↦ ?_⟩
  · change (-⌊y i⌋ : ℤ) + y i ∈ Set.Ico (0 : ℝ) 1
    rw [add_comm]; exact (add_int_mem_Ico_iff (y i) (-⌊y i⌋)).mpr rfl
  · apply Subtype.ext; ext i
    obtain ⟨z, hz⟩ := (mem_intPiAddSubgroup_iff v.1).mp v.2 i
    have hv' : v.1 i + y i ∈ Set.Ico (0 : ℝ) 1 := hv i trivial
    have hi : y i + (z : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by rw [add_comm, hz]; exact hv'
    rw [← hz, (add_int_mem_Ico_iff (y i) z).mp hi]

private lemma affineFiberLIntegral_wd {d : ℕ} (F : AffineUnimodularSpace d → ℝ≥0∞)
    (g₁ g₂ : SL(d, ℝ)) (h : QuotientGroup.leftRel (specialLinearIntSubgroup d) g₁ g₂) :
    ∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
        F (QuotientGroup.mk ⟨g₁, g₁.1.mulVec y⟩) ∂volume =
      ∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
        F (QuotientGroup.mk ⟨g₂, g₂.1.mulVec y⟩) ∂volume := by
  have hmem : g₁⁻¹ * g₂ ∈ specialLinearIntSubgroup d := QuotientGroup.leftRel_apply.mp h
  let γ : SL(d, ℝ) := g₁⁻¹ * g₂
  have hg₂ : g₂ = g₁ * γ := by simp [γ]
  obtain ⟨γZ, hγZ⟩ := (mem_specialLinearIntSubgroup_iff γ).mp hmem
  let H : (Fin d → ℝ) → ℝ≥0∞ := fun u ↦ F (QuotientGroup.mk ⟨g₁, g₁.1.mulVec u⟩)
  have hH_per : ∀ (v : intPiAddSubgroup d) (u : Fin d → ℝ), H (v +ᵥ u) = H u := fun v u ↦ by
    have hv : (⟨1, v.1⟩ : AffineSL d) ∈ affineSLIntSubgroup d :=
      (mem_affineSLIntSubgroup_iff _).mpr
        ⟨Subgroup.one_mem _, (mem_intPiAddSubgroup_iff v.1).mp v.2⟩
    have hmul : (⟨g₁, g₁.1.mulVec (v.1 + u)⟩ : AffineSL d) = ⟨g₁, g₁.1.mulVec u⟩ * ⟨1, v.1⟩ := by
      apply AffineSL.ext <;> simp [Matrix.mulVec_add, add_comm]
    change F (QuotientGroup.mk ⟨g₁, g₁.1.mulVec (v.1 + u)⟩) =
      F (QuotientGroup.mk ⟨g₁, g₁.1.mulVec u⟩)
    rw [hmul, QuotientGroup.mk_mul_of_mem _ hv]
  have hH_mul : ∀ y : Fin d → ℝ,
      F (QuotientGroup.mk ⟨g₂, g₂.1.mulVec y⟩) = H (γ.1.mulVec y) := fun y ↦ by
    have hγ_aff : (⟨γ, 0⟩ : AffineSL d) ∈ affineSLIntSubgroup d :=
      (mem_affineSLIntSubgroup_iff _).mpr ⟨hmem, fun _ ↦ ⟨0, by simp⟩⟩
    have hmul : (⟨g₂, g₂.1.mulVec y⟩ : AffineSL d) =
        ⟨g₁, g₁.1.mulVec (γ.1.mulVec y)⟩ * ⟨γ, 0⟩ := by
      apply AffineSL.ext
      · exact hg₂
      · change g₂.1.mulVec y = g₁.1.mulVec (γ.1.mulVec y) + g₁.1.mulVec 0
        rw [Matrix.mulVec_zero, add_zero, sl_mulVec_mulVec, ← hg₂]
    rw [hmul, QuotientGroup.mk_mul_of_mem _ hγ_aff]
  let Lγ : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    { toFun := fun u ↦ γ.1.mulVec u, invFun := fun u ↦ γ⁻¹.1.mulVec u
      left_inv := sl_inv_mulVec_cancel γ, right_inv := sl_mul_inv_mulVec_cancel γ
      measurable_toFun := (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' γ.1)).measurable
      measurable_invFun :=
        (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' γ⁻¹.1)).measurable }
  let he : intPiAddSubgroup d ≃ intPiAddSubgroup d :=
    { toFun := fun v ↦ ⟨γ.1.mulVec v.1, (mem_intPiAddSubgroup_iff _).mpr fun i ↦ by
        choose zv hzv using (mem_intPiAddSubgroup_iff v.1).mp v.2
        refine ⟨γZ.1.mulVec zv i, ?_⟩
        rw [← hγZ, slInt_map_coe]; simp [Matrix.mulVec, dotProduct, ← hzv]⟩
      invFun := fun v ↦ ⟨γ⁻¹.1.mulVec v.1, (mem_intPiAddSubgroup_iff _).mpr fun i ↦ by
        choose zv hzv using (mem_intPiAddSubgroup_iff v.1).mp v.2
        refine ⟨γZ⁻¹.1.mulVec zv i, ?_⟩
        rw [show γ⁻¹ = Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γZ⁻¹ by
          rw [← hγZ, map_inv], slInt_map_coe]
        simp [Matrix.mulVec, dotProduct, ← hzv]⟩
      left_inv := fun v ↦ Subtype.ext (sl_inv_mulVec_cancel γ v.1)
      right_inv := fun v ↦ Subtype.ext (sl_mul_inv_mulVec_cancel γ v.1) }
  have hfd_img : IsAddFundamentalDomain (intPiAddSubgroup d)
      (Lγ '' Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1)) volume := by
    refine (isAddFundamentalDomain_unitCube d).image_of_equiv Lγ.toEquiv
      ((measurePreserving_mulVec_volume_pi γ⁻¹).quasiMeasurePreserving) he.symm fun v u ↦ ?_
    change γ.1.mulVec (γ⁻¹.1.mulVec v.1 + u) = v.1 + γ.1.mulVec u
    rw [Matrix.mulVec_add, sl_mul_inv_mulVec_cancel]
  calc ∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
          F (QuotientGroup.mk ⟨g₁, g₁.1.mulVec y⟩) ∂volume
      = ∫⁻ u in Lγ '' Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1), H u ∂volume :=
        ((isAddFundamentalDomain_unitCube d).setLIntegral_eq hfd_img H hH_per)
    _ = ∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1), H (γ.1.mulVec y) ∂volume :=
        ((measurePreserving_mulVec_volume_pi γ).setLIntegral_comp_emb
          Lγ.measurableEmbedding H _).symm
    _ = ∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
          F (QuotientGroup.mk ⟨g₂, g₂.1.mulVec y⟩) ∂volume :=
        setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
          fun y _ ↦ (hH_mul y).symm

/-- Fiberwise torus integral over `[0, 1)^d` for a function `F : AffineUnimodularSpace d → ℝ≥0∞`,
well-defined on `X_d = SL(d, ℝ) ⧸ specialLinearIntSubgroup d`. -/
noncomputable def affineFiberLIntegral {d : ℕ} (F : AffineUnimodularSpace d → ℝ≥0∞)
    (x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d) : ℝ≥0∞ :=
  Quotient.liftOn' x (fun g : SL(d, ℝ) ↦ ∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
    F (QuotientGroup.mk ⟨g, g.1.mulVec y⟩) ∂volume) (affineFiberLIntegral_wd F)
/-- Evaluation of `PaperLib.Dynamics.affineFiberLIntegral F` on `QuotientGroup.mk g`. -/
@[simp, grind =] theorem affineFiberLIntegral_mk {d : ℕ}
    (F : AffineUnimodularSpace d → ℝ≥0∞) (g : SL(d, ℝ)) :
    affineFiberLIntegral F (QuotientGroup.mk g) =
      ∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
        F (QuotientGroup.mk ⟨g, g.1.mulVec y⟩) ∂volume := by
  rw [affineFiberLIntegral]; rfl

/-- `affineFiberLIntegral F` is measurable on `X_d` whenever `F` is measurable on `Y_d`. -/
theorem measurable_affineFiberLIntegral {d : ℕ} {F : AffineUnimodularSpace d → ℝ≥0∞}
    (hF : Measurable F) : Measurable (affineFiberLIntegral F) := by
  refine QuotientGroup.measurable_from_quotient.mpr ?_
  exact (hF.comp (QuotientGroup.measurable_coe.comp
    (shearProdHomeomorph d).continuous.measurable)).lintegral_prod_right'

/-- **Quotient disintegration over $X_d$:** integrating `F` against `affineUnimodularMeasure d`
equals integrating its torus fiber average `affineFiberLIntegral F` over
`slQuotientProbMeasure d`. -/
theorem lintegral_affineUnimodularMeasure_eq_lintegral_slQuotient (d : ℕ)
    {F : AffineUnimodularSpace d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ Λ, F Λ ∂(affineUnimodularMeasure d) =
      ∫⁻ x : SL(d, ℝ) ⧸ specialLinearIntSubgroup d,
        affineFiberLIntegral F x ∂(slQuotientProbMeasure d) := by
  rw [lintegral_affineUnimodularMeasure_disintegrate d hF, slQuotientProbMeasure_def,
    QuotientGroup.quotientProbMeasure_of_ne_zero_ne_top
      (slFundDomain_measure_ne_zero d) (slFundDomain_measure_ne_top d),
    lintegral_smul_measure, QuotientGroup.quotientMeasure_def,
    lintegral_map (measurable_affineFiberLIntegral hF) QuotientGroup.measurable_coe, smul_eq_mul]
  rfl

private lemma encard_affineLatticeOfElement_inter {d : ℕ} (p : AffineSL d)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    ((affineLatticeOfElement p ∩ A).encard : ℝ≥0∞) =
      ∑' z : Fin d → ℤ, A.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (p • WithLp.toLp 2 (fun i ↦ (z i : ℝ))) := by
  let φ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ p • WithLp.toLp 2 (fun i ↦ (z i : ℝ))
  have hφ_inj : Function.Injective φ := fun z₁ z₂ hz ↦ by
    have hinj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ p⁻¹ • v) hz
    simp only [φ, ← mul_smul, inv_mul_cancel, one_smul] at hinj
    ext i
    exact Int.cast_injective (α := ℝ)
      (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hinj)
  have hset : affineLatticeOfElement p ∩ A = φ '' (φ ⁻¹' A) := by
    rw [Set.image_preimage_eq_inter_range, Set.inter_comm]; rfl
  rw [hset, hφ_inj.encard_image, ← ENNReal.tsum_set_one (φ ⁻¹' A),
    tsum_subtype (φ ⁻¹' A) (fun _ ↦ (1 : ℝ≥0∞))]
  exact tsum_congr fun z ↦ rfl

/-- The lattice-point count `Λ ↦ (affineLatticeOfCoset Λ ∩ A).encard` is measurable on `Y_d`
for every measurable set `A ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_encard_affineLattice_inter {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    Measurable fun Λ : AffineUnimodularSpace d ↦
      ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞) := by
  refine QuotientGroup.measurable_from_quotient.mpr ?_
  have heq : (fun p : AffineSL d ↦ ((affineLatticeOfElement p ∩ A).encard : ℝ≥0∞)) =
      fun p : AffineSL d ↦ ∑' z : Fin d → ℤ, A.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (p • WithLp.toLp 2 (fun i ↦ (z i : ℝ))) :=
    funext fun p ↦ encard_affineLatticeOfElement_inter p A
  change Measurable fun p : AffineSL d ↦ ((affineLatticeOfElement p ∩ A).encard : ℝ≥0∞)
  rw [heq]
  exact Measurable.tsum fun z ↦ measurable_const.indicator
    (hA.preimage (continuous_id.smul continuous_const).measurable)

/-- **Affine First-Moment Formula (Siegel's Mean Value Theorem on $Y_d$):** for every dimension
$d \in \mathbb{N}$ and every measurable set $A \subseteq \mathbb{R}^d$,
$$\int_{Y_d} | \Lambda \cap A | \, d\mu_d(\Lambda) = \mathrm{vol}(A).$$ -/
theorem lintegral_encard_affineLattice_inter {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    ∫⁻ Λ : AffineUnimodularSpace d, (affineLatticeOfCoset Λ ∩ A).encard
        ∂(affineUnimodularMeasure d) = volume A := by
  rw [lintegral_affineUnimodularMeasure_disintegrate d (measurable_encard_affineLattice_inter hA)]
  have hfiber : ∀ g : SL(d, ℝ),
      ∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
        ((affineLatticeOfCoset (QuotientGroup.mk ⟨g, g.1.mulVec y⟩) ∩ A).encard : ℝ≥0∞)
          ∂volume = volume A := fun g ↦ by
    let ψ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun u ↦ WithLp.toLp 2 (g.1.mulVec u)
    have hψ_mp : MeasurePreserving ψ volume volume :=
      (PiLp.volume_preserving_toLp (Fin d)).comp (measurePreserving_mulVec_volume_pi g)
    let B : Set (Fin d → ℝ) := ψ ⁻¹' A
    have hB : MeasurableSet B := hA.preimage hψ_mp.measurable
    have hint_eq : ∀ y : Fin d → ℝ,
        ((affineLatticeOfCoset (QuotientGroup.mk ⟨g, g.1.mulVec y⟩) ∩ A).encard : ℝ≥0∞) =
          ∑' z : Fin d → ℤ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((fun i ↦ (z i : ℝ)) + y) := by
      intro y; rw [affineLatticeOfCoset_mk, encard_affineLatticeOfElement_inter]
      refine tsum_congr fun z ↦ ?_
      have hact : (⟨g, g.1.mulVec y⟩ : AffineSL d) • WithLp.toLp 2 (fun i ↦ (z i : ℝ)) =
          ψ ((fun i ↦ (z i : ℝ)) + y) := by
        ext i; simp [ψ, affineSL_smul_apply, Matrix.mulVec_add]
      rw [hact]; rfl
    simp_rw [hint_eq]
    rw [lintegral_tsum (f := fun (z : Fin d → ℤ) (y : Fin d → ℝ) ↦
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((fun i ↦ (z i : ℝ)) + y))
      fun z ↦ (measurable_const.indicator (hB.preimage (measurable_const_add _))).aemeasurable]
    change (∑' z : Fin d → ℤ, ∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (intPiEquiv d z +ᵥ y) ∂volume) = volume A
    rw [(intPiEquiv d).tsum_eq (fun v : intPiAddSubgroup d ↦
        ∫⁻ y in Set.univ.pi (fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1),
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v +ᵥ y) ∂volume),
      ← (isAddFundamentalDomain_unitCube d).lintegral_eq_tsum''
        (B.indicator (fun _ ↦ (1 : ℝ≥0∞))),
      lintegral_indicator hB, setLIntegral_one, hψ_mp.measure_preimage hA.nullMeasurableSet]
  rw [setLIntegral_congr_fun (measurableSet_slFundDomain d) fun g _ ↦ hfiber g,
    setLIntegral_const, mul_comm, mul_assoc,
    ENNReal.mul_inv_cancel (slFundDomain_measure_ne_zero d) (slFundDomain_measure_ne_top d),
    mul_one]

/-- **Affine Markov bound:** for every measurable set `A ⊆ EuclideanSpace ℝ (Fin d)`,
`μ_d {Λ | (Λ ∩ A).Nonempty} ≤ volume A`. -/
theorem affineUnimodularMeasure_not_disjoint_le {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) :
    affineUnimodularMeasure d
      {Λ : AffineUnimodularSpace d | (affineLatticeOfCoset Λ ∩ A).Nonempty} ≤ volume A := by
  have hle : {Λ : AffineUnimodularSpace d | (affineLatticeOfCoset Λ ∩ A).Nonempty} =
      {Λ : AffineUnimodularSpace d | 1 ≤ ((affineLatticeOfCoset Λ ∩ A).encard : ℝ≥0∞)} := by
    ext Λ; simp only [Set.mem_ofPred_eq, ← Set.one_le_encard_iff_nonempty]
    rw [← ENat.toENNReal_one, ENat.toENNReal_le]
  rw [hle, ← lintegral_encard_affineLattice_inter hA]
  simpa only [one_mul] using
    mul_meas_ge_le_lintegral (measurable_encard_affineLattice_inter hA) 1

private lemma volume_inv_rpow_smul {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    volume ((τ ^ (1 / (d : ℝ)))⁻¹ • A) = volume A / ENNReal.ofReal τ := by
  let r : ℝ := τ ^ (1 / (d : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hτ _
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_pow : r ^ d = τ := by
    dsimp only [r]
    rw [← Real.rpow_natCast (τ ^ (1 / (d : ℝ))) d, ← Real.rpow_mul hτ.le,
      one_div_mul_cancel hd_ne, Real.rpow_one]
  rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hr_pos.le),
    finrank_euclideanSpace_fin, inv_pow, hr_pow, ENNReal.ofReal_inv_of_pos hτ,
    div_eq_mul_inv, mul_comm]

private lemma smul_inter_eq_image {d : ℕ} {r : ℝ} (hr : r ≠ 0)
    (S A : Set (EuclideanSpace ℝ (Fin d))) :
    (r • S) ∩ A = (r • ·) '' (S ∩ (r⁻¹ • A)) := by
  ext v; simp only [Set.mem_inter_iff, Set.mem_image]
  constructor
  · rintro ⟨hS, hA⟩
    exact ⟨r⁻¹ • v, ⟨(Set.mem_smul_set_iff_inv_smul_mem₀ hr S v).mp hS,
      Set.smul_mem_smul_set hA⟩, smul_inv_smul₀ hr v⟩
  · rintro ⟨w, ⟨hwS, a, haA, hwa⟩, rfl⟩
    exact ⟨Set.smul_mem_smul_set hwS, by rwa [← hwa, smul_inv_smul₀ hr]⟩

private lemma measurableSet_inv_smul {d : ℕ} {r : ℝ} (hr : r ≠ 0)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    MeasurableSet (r⁻¹ • A) := by
  have hpre : r⁻¹ • A = (r • ·) ⁻¹' A := by
    ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr)]
  rw [hpre]; exact hA.preimage (measurable_const_smul r)

/-- **Scaled affine first-moment formula:** for $d \ge 1$, covolume $\tau > 0$, and measurable
$A \subseteq \mathbb{R}^d$,
$$\int_{Y_d} | \tau^{1/d} \Lambda \cap A | \, d\mu_d(\Lambda) = \frac{\mathrm{vol}(A)}{\tau}.$$ -/
theorem lintegral_encard_scale_affineLattice_inter {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    ∫⁻ Λ : AffineUnimodularSpace d,
        (((τ ^ (1 / (d : ℝ))) • affineLatticeOfCoset Λ) ∩ A).encard
        ∂(affineUnimodularMeasure d) = volume A / ENNReal.ofReal τ := by
  let r : ℝ := τ ^ (1 / (d : ℝ))
  have hr_ne : r ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  simp_rw [show ∀ Λ : AffineUnimodularSpace d,
      (((τ ^ (1 / (d : ℝ))) • affineLatticeOfCoset Λ) ∩ A).encard =
        (affineLatticeOfCoset Λ ∩ (r⁻¹ • A)).encard from fun Λ ↦ by
      rw [smul_inter_eq_image hr_ne]
      exact (show Function.Injective (r • · : EuclideanSpace ℝ (Fin d) → _) from
        fun _ _ h ↦ smul_right_injective _ hr_ne h).encard_image _]
  rw [lintegral_encard_affineLattice_inter (measurableSet_inv_smul hr_ne hA),
    volume_inv_rpow_smul hd hτ A]

/-- **Scaled covolume-$\tau$ Markov bound:** for $d \ge 1$, $\tau > 0$, and measurable
$A \subseteq \mathbb{R}^d$,
$$\mu_d \{ \Lambda \in Y_d \mid (\tau^{1/d} \Lambda) \cap A \ne \varnothing \} \le
  \frac{\mathrm{vol}(A)}{\tau}.$$ -/
theorem affineUnimodularMeasure_scale_not_disjoint_le {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    affineUnimodularMeasure d {Λ : AffineUnimodularSpace d |
        (((τ ^ (1 / (d : ℝ))) • affineLatticeOfCoset Λ) ∩ A).Nonempty} ≤
      volume A / ENNReal.ofReal τ := by
  let r : ℝ := τ ^ (1 / (d : ℝ))
  have hr_ne : r ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  rw [show {Λ : AffineUnimodularSpace d |
      (((τ ^ (1 / (d : ℝ))) • affineLatticeOfCoset Λ) ∩ A).Nonempty} =
      {Λ : AffineUnimodularSpace d | (affineLatticeOfCoset Λ ∩ (r⁻¹ • A)).Nonempty} from by
    ext Λ; change (r • affineLatticeOfCoset Λ ∩ A).Nonempty ↔ _
    rw [smul_inter_eq_image hr_ne, Set.image_nonempty]; rfl]
  exact (affineUnimodularMeasure_not_disjoint_le (measurableSet_inv_smul hr_ne hA)).trans_eq
    (volume_inv_rpow_smul hd hτ A)

/-! ### 6. Open hitting sets and concrete `d = 2` witness -/

/-- For any open set $U \subseteq \mathbb{R}^d$, the hitting locus
$\{\Lambda \in Y_d \mid \Lambda \cap U \ne \varnothing\}$ is open in $Y_d$. -/
theorem isOpen_affineLattice_hit_of_isOpen {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) :
    IsOpen {Λ : AffineUnimodularSpace d | (affineLatticeOfCoset Λ ∩ U).Nonempty} := by
  rw [← (QuotientGroup.isQuotientMap_mk (affineSLIntSubgroup d)).isOpen_preimage]
  have hpre : (QuotientGroup.mk : AffineSL d → AffineUnimodularSpace d) ⁻¹'
      {Λ | (affineLatticeOfCoset Λ ∩ U).Nonempty} =
      ⋃ z : Fin d → ℤ, (fun p : AffineSL d ↦ p • WithLp.toLp 2 (fun i ↦ (z i : ℝ))) ⁻¹' U := by
    ext p; simp [Set.Nonempty, mem_affineLatticeOfElement_iff]
  rw [hpre]; exact isOpen_iUnion fun z ↦ hU.preimage (continuous_id.smul continuous_const)

/-- The origin $0 \in \mathbb{R}^d$ lies in the standard lattice `affineLatticeOfCoset
(QuotientGroup.mk 1)`. -/
theorem zero_mem_affineLatticeOfCoset_mk_one (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
      affineLatticeOfCoset (QuotientGroup.mk (1 : AffineSL d)) := by
  rw [affineLatticeOfCoset_mk, mem_affineLatticeOfElement_iff]
  refine ⟨0, ?_⟩
  have h0 : WithLp.toLp 2 (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by ext i; simp
  rw [h0, one_smul]

/-- Concrete $d = 2$ non-vacuity witness: a random planar affine unimodular lattice hits the open
unit disk with strictly positive $\mu_2$-probability. -/
theorem affineUnimodularMeasure_two_hit_unitBall_pos :
    0 < affineUnimodularMeasure 2 {Λ : AffineUnimodularSpace 2 |
      (affineLatticeOfCoset Λ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty} := by
  refine (isOpen_affineLattice_hit_of_isOpen Metric.isOpen_ball).measure_pos
    (affineUnimodularMeasure 2) ⟨QuotientGroup.mk (1 : AffineSL 2), ?_⟩
  exact ⟨0, zero_mem_affineLatticeOfCoset_mk_one 2, Metric.mem_ball_self zero_lt_one⟩

/-- Concrete $d = 2$ non-tautology witness: the event of hitting the open disk of radius $1/4$
around the origin has probability strictly between $0$ and $1$. -/
theorem affineUnimodularMeasure_two_hit_quarterBall_pos_and_lt_one :
    0 < affineUnimodularMeasure 2 {Λ : AffineUnimodularSpace 2 |
        (affineLatticeOfCoset Λ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)).Nonempty} ∧
      affineUnimodularMeasure 2 {Λ : AffineUnimodularSpace 2 |
        (affineLatticeOfCoset Λ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)).Nonempty} <
        1 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (1 / 4)
  refine ⟨(isOpen_affineLattice_hit_of_isOpen Metric.isOpen_ball).measure_pos
    (affineUnimodularMeasure 2) ⟨QuotientGroup.mk (1 : AffineSL 2),
      ⟨0, zero_mem_affineLatticeOfCoset_mk_one 2, Metric.mem_ball_self (by norm_num)⟩⟩, ?_⟩
  have hsub : B ⊆ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ''
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioo (-1 / 4 : ℝ) (1 / 4)) := fun v hv ↦ by
    refine ⟨v.ofLp, fun i _ ↦ ?_, rfl⟩
    have hlt := abs_lt.mp <| calc |v.ofLp i| = ‖v.ofLp i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖v‖ := PiLp.norm_apply_le v i
      _ < 1 / 4 := by simpa [B, Metric.mem_ball, dist_zero_right] using hv
    exact ⟨by linarith, hlt.2⟩
  have hvol_lt : volume B < 1 := by
    calc volume B ≤ volume ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ''
            Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioo (-1 / 4 : ℝ) (1 / 4))) := measure_mono hsub
      _ = volume (Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioo (-1 / 4 : ℝ) (1 / 4))) := by
          rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
            ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding.measurableSet_image.mpr
              (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)).nullMeasurableSet,
            ← MeasurableEquiv.coe_toLp,
            Set.preimage_image_eq _ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).injective]
      _ = ENNReal.ofReal (1 / 4) := by
          rw [Real.volume_pi_Ioo]; norm_num; rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num
      _ < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
  exact (affineUnimodularMeasure_not_disjoint_le Metric.isOpen_ball.measurableSet).trans_lt hvol_lt

end DisintegrationAndFirstMoment

end PaperLib.Dynamics

end
