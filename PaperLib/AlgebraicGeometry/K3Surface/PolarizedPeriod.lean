module

public import PaperLib.AlgebraicGeometry.K3Surface.Lattice
public import PaperLib.AlgebraicGeometry.K3Surface.PeriodDomain
public import PaperLib.AlgebraicGeometry.K3Surface.RootLattice
public import Mathlib.Topology.Algebra.Projectivization

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# K3 Period Domains, Polarized Period Domains, and Root Hyperplanes

standard Lean axioms K3 period-domain, polarized period-domain, and root-hyperplane
infrastructure built on
`PaperLib.AlgebraicGeometry.K3Surface.PeriodDomain`, `Projectivization`, and
`AlgebraicGeometry.k3Lattice`:

1. **Complex K3 space, period domain, Hodge subspaces, roots, and polarized domains**:
   `K3ComplexSpace`, `k3ComplexForm`, `k3ComplexRe`, `k3ComplexIm`, `k3RealToComplex`,
   `k3ComplexConj`, `k3ComplexConjProj`, `k3PeriodDomain`, Hodge subspaces (`k3Hodge20`,
   `k3Hodge02`, `k3Hodge11`, `k3RealHodge11`, `k3HodgePosCone`), roots and quotients (`k3Roots`,
   `k3AlgRoots`, `k3OrthRoots`, `k3RootQuotient`, `infinite_k3RootQuotient_iff`), and polarized
   domains (`k3MarkedPolarizedClosure`, `k3MarkedPolarizedDomain`, `k3PolarizedPeriodClosure`,
   `k3RootHyperplane`, `k3PolarizedPeriodDomain`).
2. **Continuity of algebraic roots, local finiteness, openness, root primitivity, and witnesses**:
   `k3_period_continuity` (Burns–Rapoport continuity lemma), `finite_k3OrthRoots_inter_hodge11`,
   `k3_rootHyperplanes_locallyFinite`, `isOpen_k3PolarizedPeriodDomain`,
   `isPrimitive_of_mem_k3Roots`, `neg_ne_self_of_mem_k3Roots`, `k3RootHyperplane_neg`, and
   `[Nontrivial]` non-vacuity witnesses.

## Main declarations

* `AlgebraicGeometry.K3ComplexSpace`, `AlgebraicGeometry.k3ComplexForm`,
  `AlgebraicGeometry.k3ComplexRe`, `AlgebraicGeometry.k3ComplexIm`,
  `AlgebraicGeometry.k3RealToComplex`, `AlgebraicGeometry.k3ComplexConj`,
  `AlgebraicGeometry.k3ComplexConjProj`, `AlgebraicGeometry.k3PeriodDomain`,
  `AlgebraicGeometry.k3Hodge20`, `AlgebraicGeometry.k3Hodge02`, `AlgebraicGeometry.k3Hodge11`,
  `AlgebraicGeometry.k3RealHodge11`, `AlgebraicGeometry.k3HodgePosCone`,
  `AlgebraicGeometry.k3Roots`, `AlgebraicGeometry.k3AlgRoots`, `AlgebraicGeometry.k3OrthRoots`,
  `AlgebraicGeometry.k3RootQuotient`, `AlgebraicGeometry.infinite_k3RootQuotient_iff`,
  `AlgebraicGeometry.k3MarkedPolarizedClosure`, `AlgebraicGeometry.k3MarkedPolarizedDomain`,
  `AlgebraicGeometry.k3PolarizedPeriodClosure`, `AlgebraicGeometry.k3RootHyperplane`,
  `AlgebraicGeometry.k3PolarizedPeriodDomain`.
* `AlgebraicGeometry.k3_period_continuity`, `AlgebraicGeometry.finite_k3OrthRoots_inter_hodge11`,
  `AlgebraicGeometry.k3_rootHyperplanes_locallyFinite`,
  `AlgebraicGeometry.isOpen_k3PolarizedPeriodDomain`,
  `AlgebraicGeometry.isPrimitive_of_mem_k3Roots`, `AlgebraicGeometry.neg_ne_self_of_mem_k3Roots`,
  `AlgebraicGeometry.k3RootHyperplane_neg`,
  `AlgebraicGeometry.k3PolarizedPeriod_nontrivial_witnesses`.
-/

public section

open Filter Module Topology ContinuousMap TauCeti
open scoped LinearAlgebra.Projectivization Matrix unitInterval

namespace AlgebraicGeometry

/-- Temporary stub for `--check-only` verification. -/
def IsPrimitiveLatticeVec {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : TauCeti.IntegralLattice V) (v : L) : Prop :=
  v ≠ 0 ∧ ∀ (n : ℤ) (w : L), n • w = v → IsUnit n

/-! ### 1. Complex K3 space, period domain, Hodge subspaces, roots, and polarized domains -/

/-- The complexified K3 lattice space
`K3ComplexSpace = EuclideanSpace ℂ (Fin 3) × EuclideanSpace ℂ (Fin 19)`. -/
abbrev K3ComplexSpace := EuclideanSpace ℂ (Fin 3) × EuclideanSpace ℂ (Fin 19)

/-- The canonical complex-bilinear symmetric form of signature $(3, 19)$ on `K3ComplexSpace`,
extending `indefForm 3 19` bilinearly (without conjugation). -/
@[expose] noncomputable def k3ComplexForm : LinearMap.BilinForm ℂ K3ComplexSpace :=
  LinearMap.mk₂ ℂ (fun u v ↦ ∑ i : Fin 3, u.1 i * v.1 i - ∑ j : Fin 19, u.2 j * v.2 j)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_left_comm,
        ← Finset.mul_sum]; ring)

/-- Definitional unfolding of `k3ComplexForm`. -/
theorem k3ComplexForm_def :
    k3ComplexForm =
      LinearMap.mk₂ ℂ (fun u v ↦ ∑ i : Fin 3, u.1 i * v.1 i - ∑ j : Fin 19, u.2 j * v.2 j)
        (fun _ _ _ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_mul,
            Finset.sum_add_distrib]; ring)
        (fun _ _ _ ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_assoc,
            ← Finset.mul_sum]; ring)
        (fun _ _ _ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, mul_add,
            Finset.sum_add_distrib]; ring)
        (fun _ _ _ ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_left_comm,
            ← Finset.mul_sum]; ring) := rfl

@[simp, grind =] theorem k3ComplexForm_apply (u v : K3ComplexSpace) :
    k3ComplexForm u v = ∑ i : Fin 3, u.1 i * v.1 i - ∑ j : Fin 19, u.2 j * v.2 j := rfl

/-- `k3ComplexForm` is symmetric. -/
theorem isSymm_k3ComplexForm : k3ComplexForm.IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr fun u v ↦ by
    simp only [k3ComplexForm_apply, mul_comm]

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- `k3ComplexForm` is jointly continuous. -/
theorem continuous_k3ComplexForm :
    Continuous (fun p : K3ComplexSpace × K3ComplexSpace ↦ k3ComplexForm p.1 p.2) := by
  have hc1 (i : Fin 3) : Continuous (fun z : K3ComplexSpace ↦ z.1 i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_fst
  have hc2 (j : Fin 19) : Continuous (fun z : K3ComplexSpace ↦ z.2 j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_snd
  exact (continuous_finset_sum' _ fun i _ ↦
    ((hc1 i).comp continuous_fst).mul ((hc1 i).comp continuous_snd)).sub
    (continuous_finset_sum' _ fun j _ ↦
      ((hc2 j).comp continuous_fst).mul ((hc2 j).comp continuous_snd))

/-- Coordinatewise real part `k3ComplexRe : K3ComplexSpace →ₗ[ℝ] K3RealSpace`. -/
@[expose] noncomputable def k3ComplexRe : K3ComplexSpace →ₗ[ℝ] K3RealSpace where
  toFun z := (WithLp.toLp 2 fun i ↦ (z.1 i).re, WithLp.toLp 2 fun j ↦ (z.2 j).re)
  map_add' _ _ := by apply Prod.ext <;> ext _ <;> simp
  map_smul' _ _ := by apply Prod.ext <;> ext _ <;> simp

/-- Coordinatewise imaginary part `k3ComplexIm : K3ComplexSpace →ₗ[ℝ] K3RealSpace`. -/
@[expose] noncomputable def k3ComplexIm : K3ComplexSpace →ₗ[ℝ] K3RealSpace where
  toFun z := (WithLp.toLp 2 fun i ↦ (z.1 i).im, WithLp.toLp 2 fun j ↦ (z.2 j).im)
  map_add' _ _ := by apply Prod.ext <;> ext _ <;> simp
  map_smul' _ _ := by apply Prod.ext <;> ext _ <;> simp

/-- Canonical inclusion `k3RealToComplex : K3RealSpace →ₗ[ℝ] K3ComplexSpace`. -/
@[expose] noncomputable def k3RealToComplex : K3RealSpace →ₗ[ℝ] K3ComplexSpace where
  toFun v := (WithLp.toLp 2 fun i ↦ (v.1 i : ℂ), WithLp.toLp 2 fun j ↦ (v.2 j : ℂ))
  map_add' _ _ := by apply Prod.ext <;> ext _ <;> simp
  map_smul' _ _ := by apply Prod.ext <;> ext _ <;> simp

/-- Coordinatewise complex conjugation `k3ComplexConj : K3ComplexSpace →ₗ⋆[ℂ] K3ComplexSpace`. -/
@[expose] noncomputable def k3ComplexConj : K3ComplexSpace →ₗ⋆[ℂ] K3ComplexSpace where
  toFun z := (WithLp.toLp 2 fun i ↦ starRingEnd ℂ (z.1 i),
    WithLp.toLp 2 fun j ↦ starRingEnd ℂ (z.2 j))
  map_add' _ _ := by apply Prod.ext <;> ext _ <;> simp
  map_smul' _ _ := by apply Prod.ext <;> ext _ <;> simp

@[simp] theorem k3ComplexRe_realToComplex (v : K3RealSpace) :
    k3ComplexRe (k3RealToComplex v) = v := by
  apply Prod.ext <;> ext _ <;> simp [k3ComplexRe, k3RealToComplex]

@[simp] theorem k3ComplexIm_realToComplex (v : K3RealSpace) :
    k3ComplexIm (k3RealToComplex v) = 0 := by
  apply Prod.ext <;> ext _ <;> simp [k3ComplexIm, k3RealToComplex]

@[simp] theorem k3ComplexConj_realToComplex (v : K3RealSpace) :
    k3ComplexConj (k3RealToComplex v) = k3RealToComplex v := by
  apply Prod.ext <;> ext _ <;> simp [k3ComplexConj, k3RealToComplex]

@[simp] theorem k3ComplexRe_I_smul_realToComplex (v : K3RealSpace) :
    k3ComplexRe (Complex.I • k3RealToComplex v) = 0 := by
  apply Prod.ext <;> ext _ <;> simp [k3ComplexRe, k3RealToComplex]

@[simp] theorem k3ComplexIm_I_smul_realToComplex (v : K3RealSpace) :
    k3ComplexIm (Complex.I • k3RealToComplex v) = v := by
  apply Prod.ext <;> ext _ <;> simp [k3ComplexIm, k3RealToComplex]

@[simp] theorem k3ComplexRe_conj (z : K3ComplexSpace) :
    k3ComplexRe (k3ComplexConj z) = k3ComplexRe z := by
  apply Prod.ext <;> ext _ <;> simp [k3ComplexRe, k3ComplexConj]

@[simp] theorem k3ComplexIm_conj (z : K3ComplexSpace) :
    k3ComplexIm (k3ComplexConj z) = -k3ComplexIm z := by
  apply Prod.ext <;> ext _ <;> simp [k3ComplexIm, k3ComplexConj]

@[simp] theorem k3ComplexConj_involutive (z : K3ComplexSpace) :
    k3ComplexConj (k3ComplexConj z) = z := by
  apply Prod.ext <;> ext _ <;> simp [k3ComplexConj]

theorem k3ComplexConj_injective : Function.Injective k3ComplexConj :=
  Function.Involutive.injective k3ComplexConj_involutive

theorem k3Complex_eq_re_add_I_im (z : K3ComplexSpace) :
    z = k3RealToComplex (k3ComplexRe z) + Complex.I • k3RealToComplex (k3ComplexIm z) := by
  apply Prod.ext <;> ext _ <;> apply Complex.ext <;>
    simp [k3RealToComplex, k3ComplexRe, k3ComplexIm]

theorem k3ComplexConj_eq_re_sub_I_im (z : K3ComplexSpace) :
    k3ComplexConj z =
      k3RealToComplex (k3ComplexRe z) - Complex.I • k3RealToComplex (k3ComplexIm z) := by
  apply Prod.ext <;> ext _ <;> apply Complex.ext <;>
    simp [k3ComplexConj, k3RealToComplex, k3ComplexRe, k3ComplexIm]

theorem k3ComplexForm_realToComplex (x y : K3RealSpace) :
    k3ComplexForm (k3RealToComplex x) (k3RealToComplex y) = (indefForm 3 19 x y : ℂ) := by
  simp only [k3ComplexForm_apply, k3RealToComplex, indefForm_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, LinearMap.coe_mk, AddHom.coe_mk,
    Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, mul_comm]

theorem k3ComplexForm_conj (u v : K3ComplexSpace) :
    k3ComplexForm (k3ComplexConj u) (k3ComplexConj v) = starRingEnd ℂ (k3ComplexForm u v) := by
  simp [k3ComplexForm_apply, k3ComplexConj]

theorem k3ComplexForm_realToComplex_right (v : K3RealSpace) (z : K3ComplexSpace) :
    k3ComplexForm (k3RealToComplex v) z =
      (indefForm 3 19 v (k3ComplexRe z) : ℂ) +
        Complex.I * (indefForm 3 19 v (k3ComplexIm z) : ℂ) := by
  conv_lhs => rw [k3Complex_eq_re_add_I_im z]
  simp only [map_add, map_smul, smul_eq_mul, k3ComplexForm_realToComplex]

theorem k3ComplexForm_self_re_im (z : K3ComplexSpace) :
    k3ComplexForm z z =
      ((indefForm 3 19 (k3ComplexRe z) (k3ComplexRe z) -
        indefForm 3 19 (k3ComplexIm z) (k3ComplexIm z) : ℝ) : ℂ) +
      Complex.I * ((2 * indefForm 3 19 (k3ComplexRe z) (k3ComplexIm z) : ℝ) : ℂ) := by
  conv_lhs => rw [k3Complex_eq_re_add_I_im z]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    k3ComplexForm_realToComplex, (isSymm_indefForm 3 19).eq (k3ComplexIm z)]
  push_cast
  linear_combination (indefForm 3 19 (k3ComplexIm z) (k3ComplexIm z) : ℂ) * Complex.I_sq

theorem k3ComplexForm_conj_self (z : K3ComplexSpace) :
    k3ComplexForm z (k3ComplexConj z) =
      ((indefForm 3 19 (k3ComplexRe z) (k3ComplexRe z) +
        indefForm 3 19 (k3ComplexIm z) (k3ComplexIm z) : ℝ) : ℂ) := by
  rw [k3ComplexConj_eq_re_sub_I_im z]
  nth_rw 1 [k3Complex_eq_re_add_I_im z]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, k3ComplexForm_realToComplex,
    (isSymm_indefForm 3 19).eq (k3ComplexIm z)]
  push_cast
  linear_combination -(indefForm 3 19 (k3ComplexIm z) (k3ComplexIm z) : ℂ) * Complex.I_sq

theorem k3Period_re_im_ortho_pos {z : K3ComplexSpace}
    (h0 : k3ComplexForm z z = 0) (hpos : 0 < (k3ComplexForm z (k3ComplexConj z)).re) :
    indefForm 3 19 (k3ComplexRe z) (k3ComplexRe z) =
      indefForm 3 19 (k3ComplexIm z) (k3ComplexIm z) ∧
    indefForm 3 19 (k3ComplexRe z) (k3ComplexIm z) = 0 ∧
    0 < indefForm 3 19 (k3ComplexRe z) (k3ComplexRe z) := by
  rw [k3ComplexForm_self_re_im] at h0
  rw [k3ComplexForm_conj_self, Complex.ofReal_re] at hpos
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.zero_re, zero_mul] at hre
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.zero_im, one_mul, zero_mul, zero_add] at him
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Continuous involutive homeomorphism induced by `k3ComplexConj` on `ℙ ℂ K3ComplexSpace`. -/
noncomputable def k3ComplexConjProj : ℙ ℂ K3ComplexSpace ≃ₜ ℙ ℂ K3ComplexSpace :=
  let f : ℙ ℂ K3ComplexSpace → ℙ ℂ K3ComplexSpace :=
    Projectivization.map k3ComplexConj k3ComplexConj_injective
  have hf_cont : Continuous f := by
    have hconj : Continuous (k3ComplexConj : K3ComplexSpace → K3ComplexSpace) := by
      have hc1 : Continuous (fun z : K3ComplexSpace ↦
          WithLp.toLp 2 fun i : Fin 3 ↦ starRingEnd ℂ (z.1 i)) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
          Complex.continuous_conj.comp ((PiLp.continuous_apply 2 _ i).comp continuous_fst))
      have hc2 : Continuous (fun z : K3ComplexSpace ↦
          WithLp.toLp 2 fun j : Fin 19 ↦ starRingEnd ℂ (z.2 j)) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
          Complex.continuous_conj.comp ((PiLp.continuous_apply 2 _ j).comp continuous_snd))
      exact hc1.prodMk hc2
    exact Projectivization.continuous_map k3ComplexConj_injective hconj
  have hinv : Function.Involutive f := fun φ ↦ by
    induction φ using Projectivization.ind with | h v hv =>
      change Projectivization.mk ℂ (k3ComplexConj (k3ComplexConj v)) _ = Projectivization.mk ℂ v hv
      simp only [k3ComplexConj_involutive]
  { toFun := f
    invFun := f
    left_inv := hinv
    right_inv := hinv
    continuous_toFun := hf_cont
    continuous_invFun := hf_cont }

/-- The **K3 period domain**
$\Phi = \{[\omega] \in \mathbb{P}(\Lambda_{\mathrm{K3}} \otimes \mathbb{C}) \mid
\langle \omega, \omega \rangle = 0,\; \langle \omega, \bar\omega \rangle > 0\}$. -/
@[expose] def k3PeriodDomain : Set (ℙ ℂ K3ComplexSpace) :=
  {φ | k3ComplexForm φ.rep φ.rep = 0 ∧ 0 < (k3ComplexForm φ.rep (k3ComplexConj φ.rep)).re}

/-- Definitional unfolding of `k3PeriodDomain`. -/
theorem k3PeriodDomain_def :
    k3PeriodDomain =
      {φ | k3ComplexForm φ.rep φ.rep = 0 ∧ 0 < (k3ComplexForm φ.rep (k3ComplexConj φ.rep)).re} :=
  rfl

/-- Representative-independent characterization of `k3PeriodDomain`. -/
theorem mem_k3PeriodDomain_mk_iff {z : K3ComplexSpace} (hz : z ≠ 0) :
    Projectivization.mk ℂ z hz ∈ k3PeriodDomain ↔
      k3ComplexForm z z = 0 ∧ 0 < (k3ComplexForm z (k3ComplexConj z)).re := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
  have ha' : (a : ℂ) • z = (Projectivization.mk ℂ z hz).rep := by simpa [Units.smul_def] using ha
  have h1 : k3ComplexForm (Projectivization.mk ℂ z hz).rep (Projectivization.mk ℂ z hz).rep =
      ((a : ℂ) ^ 2) * k3ComplexForm z z := by
    rw [← ha', map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  have h2 : (k3ComplexForm (Projectivization.mk ℂ z hz).rep
      (k3ComplexConj (Projectivization.mk ℂ z hz).rep)).re =
      ‖(a : ℂ)‖ ^ 2 * (k3ComplexForm z (k3ComplexConj z)).re := by
    rw [← ha', map_smul, LinearMap.smul_apply, map_smulₛₗ, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
  have ha2_ne : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 a.ne_zero
  have hnorm_pos : 0 < ‖(a : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr a.ne_zero)
  simp only [k3PeriodDomain, Set.mem_ofPred_eq, h1, h2, mul_eq_zero, ha2_ne, false_or,
    mul_pos_iff_of_pos_left hnorm_pos]

/-- Complex conjugation preserves `k3PeriodDomain`. -/
theorem k3ComplexConjProj_mem_k3PeriodDomain {φ : ℙ ℂ K3ComplexSpace} (hφ : φ ∈ k3PeriodDomain) :
    k3ComplexConjProj φ ∈ k3PeriodDomain := by
  have hne : k3ComplexConj φ.rep ≠ 0 := fun h ↦
    φ.rep_ne_zero (k3ComplexConj_injective (h.trans (map_zero _).symm))
  have hmk : k3ComplexConjProj φ = Projectivization.mk ℂ (k3ComplexConj φ.rep) hne := by
    conv_lhs => rw [← Projectivization.mk_rep φ]
    rfl
  rw [hmk, mem_k3PeriodDomain_mk_iff, k3ComplexForm_conj, k3ComplexConj_involutive,
    isSymm_k3ComplexForm.eq (k3ComplexConj φ.rep), hφ.1, map_zero]
  exact ⟨rfl, hφ.2⟩

/-- The Hodge $(2, 0)$ line $H^{2, 0}(\varphi) = \mathbb{C} \varphi \subset \mathbb{C}^{3, 19}$. -/
@[expose] noncomputable def k3Hodge20 (φ : ℙ ℂ K3ComplexSpace) : Submodule ℂ K3ComplexSpace :=
  Projectivization.submodule φ

theorem k3Hodge20_def (φ : ℙ ℂ K3ComplexSpace) :
    k3Hodge20 φ = Projectivization.submodule φ := rfl

@[simp, grind =] theorem mem_k3Hodge20_iff {φ : ℙ ℂ K3ComplexSpace} {z : K3ComplexSpace} :
    z ∈ k3Hodge20 φ ↔ z ∈ ℂ ∙ φ.rep := by
  rw [k3Hodge20_def, Projectivization.submodule_eq]

/-- The Hodge $(0, 2)$ line $H^{0, 2}(\varphi) = \overline{H^{2, 0}(\varphi)}$. -/
@[expose] noncomputable def k3Hodge02 (φ : ℙ ℂ K3ComplexSpace) : Submodule ℂ K3ComplexSpace :=
  Submodule.span ℂ {k3ComplexConj φ.rep}

theorem k3Hodge02_def (φ : ℙ ℂ K3ComplexSpace) :
    k3Hodge02 φ = Submodule.span ℂ {k3ComplexConj φ.rep} := rfl

@[simp, grind =] theorem mem_k3Hodge02_iff {φ : ℙ ℂ K3ComplexSpace} {z : K3ComplexSpace} :
    z ∈ k3Hodge02 φ ↔ z ∈ ℂ ∙ k3ComplexConj φ.rep := Iff.rfl

/-- The complex Hodge $(1, 1)$ subspace
$H^{1, 1}(\varphi) = (H^{2, 0}(\varphi) \oplus H^{0, 2}(\varphi))^\perp$. -/
@[expose] noncomputable def k3Hodge11 (φ : ℙ ℂ K3ComplexSpace) : Submodule ℂ K3ComplexSpace where
  carrier := {z | k3ComplexForm z φ.rep = 0 ∧ k3ComplexForm z (k3ComplexConj φ.rep) = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c _ h := ⟨by simp [h.1], by simp [h.2]⟩

theorem k3Hodge11_def (φ : ℙ ℂ K3ComplexSpace) :
    (k3Hodge11 φ : Set K3ComplexSpace) =
      {z | k3ComplexForm z φ.rep = 0 ∧ k3ComplexForm z (k3ComplexConj φ.rep) = 0} := rfl

@[simp, grind =] theorem mem_k3Hodge11_iff {φ : ℙ ℂ K3ComplexSpace} {z : K3ComplexSpace} :
    z ∈ k3Hodge11 φ ↔
      k3ComplexForm z φ.rep = 0 ∧ k3ComplexForm z (k3ComplexConj φ.rep) = 0 := Iff.rfl

/-- The real Hodge $(1, 1)$ space
$H^{1, 1}_{\mathbb{R}}(\varphi) = \{v \in \mathbb{R}^{3, 19} \mid
\langle v, \varphi \rangle = 0\}$. -/
@[expose] noncomputable def k3RealHodge11 (φ : ℙ ℂ K3ComplexSpace) : Submodule ℝ K3RealSpace where
  carrier := {v | k3ComplexForm (k3RealToComplex v) φ.rep = 0}
  add_mem' ha hb := by
    change k3ComplexForm (k3RealToComplex (_ + _)) φ.rep = 0
    rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c _ h := by
    change k3ComplexForm (k3RealToComplex (c • _)) φ.rep = 0
    rw [map_smul, show c • k3RealToComplex _ = (c : ℂ) • k3RealToComplex _ from rfl,
      map_smul, LinearMap.smul_apply, h, smul_zero]

theorem realToComplex_mem_k3Hodge11_iff {φ : ℙ ℂ K3ComplexSpace} {v : K3RealSpace} :
    k3RealToComplex v ∈ k3Hodge11 φ ↔ v ∈ k3RealHodge11 φ := by
  rw [mem_k3Hodge11_iff]
  constructor
  · exact fun h ↦ h.1
  · intro hv
    have hc : k3ComplexForm (k3RealToComplex v) (k3ComplexConj φ.rep) = 0 := by
      have hconj := congrArg (starRingEnd ℂ) hv
      rw [← k3ComplexForm_conj, k3ComplexConj_realToComplex, map_zero] at hconj
      exact hconj
    exact ⟨hv, hc⟩

theorem mem_k3RealHodge11_iff {φ : ℙ ℂ K3ComplexSpace} {v : K3RealSpace} :
    v ∈ k3RealHodge11 φ ↔
      indefForm 3 19 v (k3ComplexRe φ.rep) = 0 ∧ indefForm 3 19 v (k3ComplexIm φ.rep) = 0 := by
  change k3ComplexForm (k3RealToComplex v) φ.rep = 0 ↔ _
  rw [k3ComplexForm_realToComplex_right, Complex.ext_iff]
  simp

theorem mem_k3RealHodge11_mk_iff {z : K3ComplexSpace} (hz : z ≠ 0) {v : K3RealSpace} :
    v ∈ k3RealHodge11 (Projectivization.mk ℂ z hz) ↔
      k3ComplexForm (k3RealToComplex v) z = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
  have ha' : (a : ℂ) • z = (Projectivization.mk ℂ z hz).rep := by simpa [Units.smul_def] using ha
  change k3ComplexForm (k3RealToComplex v) (Projectivization.mk ℂ z hz).rep = 0 ↔ _
  rw [← ha', map_smul, smul_eq_mul, mul_eq_zero, or_iff_right a.ne_zero]

theorem mem_k3RealHodge11_conj_iff {φ : ℙ ℂ K3ComplexSpace} {v : K3RealSpace} :
    v ∈ k3RealHodge11 (k3ComplexConjProj φ) ↔ v ∈ k3RealHodge11 φ := by
  have hne : k3ComplexConj φ.rep ≠ 0 := fun h ↦
    φ.rep_ne_zero (k3ComplexConj_injective (h.trans (map_zero _).symm))
  have hmk : k3ComplexConjProj φ = Projectivization.mk ℂ (k3ComplexConj φ.rep) hne := by
    conv_lhs => rw [← Projectivization.mk_rep φ]
    rfl
  rw [hmk, mem_k3RealHodge11_mk_iff]
  have hreal_conj : k3ComplexConj (k3RealToComplex v) = k3RealToComplex v := by
    apply Prod.ext <;> ext _ <;> simp [k3ComplexConj, k3RealToComplex]
  rw [← hreal_conj, k3ComplexForm_conj, map_eq_zero]
  rfl

/-- The real Hodge positive cone
$C(\varphi) = \{v \in H^{1, 1}_{\mathbb{R}}(\varphi) \mid Q(v) > 0\}$. -/
@[expose] def k3HodgePosCone (φ : ℙ ℂ K3ComplexSpace) : Set K3RealSpace :=
  {v | v ∈ k3RealHodge11 φ ∧ 0 < indefForm 3 19 v v}

@[simp, grind =] theorem mem_k3HodgePosCone_iff {φ : ℙ ℂ K3ComplexSpace} {v : K3RealSpace} :
    v ∈ k3HodgePosCone φ ↔ v ∈ k3RealHodge11 φ ∧ 0 < indefForm 3 19 v v := Iff.rfl

-- `k3Roots` and `mem_k3Roots_iff` are imported from `RootLattice`.

/-- The set of algebraic $(-2)$-roots
$\Delta(\varphi) = \{\delta \in \Delta \mid \delta \in H^{1, 1}_{\mathbb{R}}(\varphi)\}$. -/
@[expose] def k3AlgRoots (φ : ℙ ℂ K3ComplexSpace) : Set k3Lattice :=
  {δ ∈ k3Roots | k3RealEmbed δ ∈ k3RealHodge11 φ}

@[simp, grind =] theorem mem_k3AlgRoots_iff {φ : ℙ ℂ K3ComplexSpace} {δ : k3Lattice} :
    δ ∈ k3AlgRoots φ ↔ δ ∈ k3Roots ∧ k3RealEmbed δ ∈ k3RealHodge11 φ := Iff.rfl

/-- The set of $(-2)$-roots orthogonal to a polarization vector $\kappa \in \mathbb{R}^{3, 19}$:
$\Delta_\kappa = \{\delta \in \Delta \mid B(\delta, \kappa) = 0\}$. -/
@[expose] def k3OrthRoots (κ : K3RealSpace) : Set k3Lattice :=
  {δ ∈ k3Roots | indefForm 3 19 (k3RealEmbed δ) κ = 0}

@[simp, grind =] theorem mem_k3OrthRoots_iff {κ : K3RealSpace} {δ : k3Lattice} :
    δ ∈ k3OrthRoots κ ↔ δ ∈ k3Roots ∧ indefForm 3 19 (k3RealEmbed δ) κ = 0 := Iff.rfl

/-- Equivalence relation identifying $\delta \sim -\delta$ on `k3OrthRoots κ`. -/
@[expose] def k3RootSetoid (κ : K3RealSpace) : Setoid (k3OrthRoots κ) where
  r a b := a.1 = b.1 ∨ a.1 = -b.1
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (neg_eq_iff_eq_neg.mp h.symm)),
     fun hab hbc ↦ by
       rcases hab with h1 | h1 <;> rcases hbc with h2 | h2
       · exact Or.inl (h1.trans h2)
       · exact Or.inr (h1.trans h2)
       · exact Or.inr (h1.trans (congrArg Neg.neg h2))
       · exact Or.inl (h1.trans ((congrArg Neg.neg h2).trans (neg_neg _)))⟩

/-- The quotient $\Delta_\kappa / \{\pm 1\}$ of orthogonal $(-2)$-roots modulo sign. -/
@[expose] def k3RootQuotient (κ : K3RealSpace) : Type := Quotient (k3RootSetoid κ)

/-- $\Delta_\kappa / \{\pm 1\}$ is infinite if and only if $\Delta_\kappa$ is infinite. -/
theorem infinite_k3RootQuotient_iff (κ : K3RealSpace) :
    Infinite (k3RootQuotient κ) ↔ (k3OrthRoots κ).Infinite := by
  rw [← Set.infinite_coe_iff]
  constructor
  · intro h
    exact @Infinite.of_surjective _ _ h (Quotient.mk (k3RootSetoid κ)) Quotient.mk_surjective
  · intro hinf
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hfib : ∀ q : k3RootQuotient κ,
        ({x : k3OrthRoots κ | Quotient.mk (k3RootSetoid κ) x = q}).Finite := by
      intro q
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q
      have hsub : {x : k3OrthRoots κ | Quotient.mk (k3RootSetoid κ) x = ⟦a⟧} ⊆
          (Subtype.val ⁻¹' ({a.1, -a.1} : Set k3Lattice)) := by
        intro x hx
        have hr : x.1 = a.1 ∨ x.1 = -a.1 := Quotient.exact hx
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hr
      exact ((Set.finite_singleton (-a.1)).insert a.1 |>.preimage
        Subtype.val_injective.injOn).subset
        hsub
    have huniv : (Set.univ : Set (k3OrthRoots κ)).Finite := by
      have heq : (Set.univ : Set (k3OrthRoots κ)) =
          ⋃ q : k3RootQuotient κ, {x | Quotient.mk (k3RootSetoid κ) x = q} :=
        Set.ext fun x ↦ ⟨fun _ ↦ Set.mem_iUnion.mpr ⟨⟦x⟧, rfl⟩, fun _ ↦ trivial⟩
      rw [heq]
      exact Set.finite_iUnion hfib
    exact hinf.not_finite (Set.finite_univ_iff.mp huniv)

/-- The closed marked polarized period space
$\overline{M} = \{(\varphi, \kappa) \in \Phi \times \mathbb{R}^{3, 19} \mid
\kappa \in C(\varphi)\}$. -/
@[expose] def k3MarkedPolarizedClosure : Set (ℙ ℂ K3ComplexSpace × K3RealSpace) :=
  {p | p.1 ∈ k3PeriodDomain ∧ p.2 ∈ k3HodgePosCone p.1}

theorem k3MarkedPolarizedClosure_def :
    k3MarkedPolarizedClosure = {p | p.1 ∈ k3PeriodDomain ∧ p.2 ∈ k3HodgePosCone p.1} := rfl

@[simp, grind =] theorem mem_k3MarkedPolarizedClosure_iff
    {p : ℙ ℂ K3ComplexSpace × K3RealSpace} :
    p ∈ k3MarkedPolarizedClosure ↔ p.1 ∈ k3PeriodDomain ∧ p.2 ∈ k3HodgePosCone p.1 := Iff.rfl

/-- The open marked polarized period space
$M = \{(\varphi, \kappa) \in \overline{M} \mid \forall \delta \in \Delta(\varphi),\;
B(\delta, \kappa) \ne 0\}$. -/
@[expose] def k3MarkedPolarizedDomain : Set (ℙ ℂ K3ComplexSpace × K3RealSpace) :=
  {p ∈ k3MarkedPolarizedClosure |
    ∀ δ ∈ k3AlgRoots p.1, indefForm 3 19 (k3RealEmbed δ) p.2 ≠ 0}

theorem k3MarkedPolarizedDomain_def :
    k3MarkedPolarizedDomain =
      {p ∈ k3MarkedPolarizedClosure |
        ∀ δ ∈ k3AlgRoots p.1, indefForm 3 19 (k3RealEmbed δ) p.2 ≠ 0} := rfl

@[simp, grind =] theorem mem_k3MarkedPolarizedDomain_iff
    {p : ℙ ℂ K3ComplexSpace × K3RealSpace} :
    p ∈ k3MarkedPolarizedDomain ↔
      p ∈ k3MarkedPolarizedClosure ∧
        ∀ δ ∈ k3AlgRoots p.1, indefForm 3 19 (k3RealEmbed δ) p.2 ≠ 0 := Iff.rfl

/-- The closed $\kappa$-polarized period domain
$\overline{M}_\kappa = \{\varphi \in \Phi \mid \kappa \in C(\varphi)\}$. -/
@[expose] def k3PolarizedPeriodClosure (κ : K3RealSpace) : Set (ℙ ℂ K3ComplexSpace) :=
  {φ ∈ k3PeriodDomain | κ ∈ k3HodgePosCone φ}

@[simp, grind =] theorem mem_k3PolarizedPeriodClosure_iff {κ : K3RealSpace}
    {φ : ℙ ℂ K3ComplexSpace} :
    φ ∈ k3PolarizedPeriodClosure κ ↔ φ ∈ k3PeriodDomain ∧ κ ∈ k3HodgePosCone φ := Iff.rfl

/-- The root hyperplane
$H_\delta = \{\varphi \in \overline{M}_\kappa \mid \delta \in H^{1, 1}_{\mathbb{R}}(\varphi)\}$. -/
@[expose] def k3RootHyperplane (κ : K3RealSpace) (δ : k3Lattice) : Set (ℙ ℂ K3ComplexSpace) :=
  {φ ∈ k3PolarizedPeriodClosure κ | k3RealEmbed δ ∈ k3RealHodge11 φ}

@[simp, grind =] theorem mem_k3RootHyperplane_iff {κ : K3RealSpace} {δ : k3Lattice}
    {φ : ℙ ℂ K3ComplexSpace} :
    φ ∈ k3RootHyperplane κ δ ↔
      φ ∈ k3PolarizedPeriodClosure κ ∧ k3RealEmbed δ ∈ k3RealHodge11 φ := Iff.rfl

/-- The open $\kappa$-polarized period domain
$M_\kappa = \overline{M}_\kappa \setminus \bigcup_{\delta \in \Delta_\kappa} H_\delta$. -/
@[expose] def k3PolarizedPeriodDomain (κ : K3RealSpace) : Set (ℙ ℂ K3ComplexSpace) :=
  k3PolarizedPeriodClosure κ \ ⋃ δ ∈ k3OrthRoots κ, k3RootHyperplane κ δ

theorem mem_k3PolarizedPeriodDomain_iff {κ : K3RealSpace} {φ : ℙ ℂ K3ComplexSpace} :
    φ ∈ k3PolarizedPeriodDomain κ ↔ (φ, κ) ∈ k3MarkedPolarizedDomain := by
  simp only [k3PolarizedPeriodDomain, Set.mem_sdiff, Set.mem_iUnion, not_exists,
    mem_k3PolarizedPeriodClosure_iff, mem_k3RootHyperplane_iff, mem_k3MarkedPolarizedDomain_iff,
    mem_k3MarkedPolarizedClosure_iff, mem_k3AlgRoots_iff, mem_k3OrthRoots_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun δ ⟨hδ, halg⟩ hκ ↦ h2 δ ⟨hδ, hκ⟩ ⟨h1, halg⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun δ ⟨hδ, hκ⟩ ⟨_, halg⟩ ↦ h2 δ ⟨hδ, halg⟩ hκ⟩

/-! ### 2. Continuity of algebraic roots, local finiteness, openness, and root primitivity -/

private lemma k3Polarized_pos_frame {κ₀ : K3RealSpace} {φ₀ : ℙ ℂ K3ComplexSpace}
    (hφ₀ : φ₀ ∈ k3PolarizedPeriodClosure κ₀) :
    let v : Fin 3 → K3RealSpace := ![κ₀, k3ComplexRe φ₀.rep, k3ComplexIm φ₀.rep]
    (∀ i, 0 < indefForm 3 19 (v i) (v i)) ∧
    (∀ i j, i ≠ j → indefForm 3 19 (v i) (v j) = 0) := by
  intro v
  obtain ⟨heq, horth, hpos⟩ := k3Period_re_im_ortho_pos hφ₀.1.1 hφ₀.1.2
  obtain ⟨hκ_re, hκ_im⟩ := mem_k3RealHodge11_iff.mp hφ₀.2.1
  have hsym := isSymm_indefForm 3 19
  have hv0 : v 0 = κ₀ := rfl
  have hv1 : v 1 = k3ComplexRe φ₀.rep := rfl
  have hv2 : v 2 = k3ComplexIm φ₀.rep := rfl
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · exact hφ₀.2.2
    · exact hpos
    · change indefForm 3 19 (k3ComplexIm φ₀.rep) (k3ComplexIm φ₀.rep) > 0
      simpa [← heq] using hpos
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hκ_re
    · exact hκ_im
    · change indefForm 3 19 (k3ComplexRe φ₀.rep) κ₀ = 0
      rw [hsym.eq]; exact hκ_re
    · exact absurd rfl hij
    · exact horth
    · change indefForm 3 19 (k3ComplexIm φ₀.rep) κ₀ = 0
      rw [hsym.eq]; exact hκ_im
    · change indefForm 3 19 (k3ComplexIm φ₀.rep) (k3ComplexRe φ₀.rep) = 0
      rw [hsym.eq]; exact horth
    · exact absurd rfl hij

private lemma tendsto_indefForm_left (u : K3RealSpace) {y : ℕ → K3RealSpace} {y₀ : K3RealSpace}
    (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n ↦ indefForm 3 19 u (y n)) atTop (𝓝 (indefForm 3 19 u y₀)) :=
  ((continuous_indefForm 3 19).comp
    (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hy

private lemma tendsto_indefForm_both {x y : ℕ → K3RealSpace} {x₀ y₀ : K3RealSpace}
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n ↦ indefForm 3 19 (x n) (y n)) atTop (𝓝 (indefForm 3 19 x₀ y₀)) := by
  have hx1 : Tendsto (fun n ↦ (x n).1) atTop (𝓝 x₀.1) := continuous_fst.continuousAt.tendsto.comp hx
  have hy1 : Tendsto (fun n ↦ (y n).1) atTop (𝓝 y₀.1) := continuous_fst.continuousAt.tendsto.comp hy
  have hx2 : Tendsto (fun n ↦ (x n).2) atTop (𝓝 x₀.2) := continuous_snd.continuousAt.tendsto.comp hx
  have hy2 : Tendsto (fun n ↦ (y n).2) atTop (𝓝 y₀.2) := continuous_snd.continuousAt.tendsto.comp hy
  exact (hx1.inner hy1).sub (hx2.inner hy2)

private lemma continuous_k3ComplexRe : Continuous (k3ComplexRe : K3ComplexSpace → K3RealSpace) := by
  refine Continuous.prodMk ?_ ?_
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      Complex.continuous_re.comp ((PiLp.continuous_apply 2 _ i).comp continuous_fst))
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      Complex.continuous_re.comp ((PiLp.continuous_apply 2 _ j).comp continuous_snd))

private lemma continuous_k3ComplexIm : Continuous (k3ComplexIm : K3ComplexSpace → K3RealSpace) := by
  refine Continuous.prodMk ?_ ?_
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      Complex.continuous_im.comp ((PiLp.continuous_apply 2 _ i).comp continuous_fst))
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      Complex.continuous_im.comp ((PiLp.continuous_apply 2 _ j).comp continuous_snd))

/-- **Burns–Rapoport continuity lemma for $(-2)$-roots.** Near any
`φ₀ ∈ k3PolarizedPeriodClosure κ₀`, any $(-2)$-root orthogonal to a nearby `(φ, κ)` is already
orthogonal to `(φ₀, κ₀)`. -/
theorem k3_period_continuity {κ₀ : K3RealSpace} {φ₀ : ℙ ℂ K3ComplexSpace}
    (hφ₀ : φ₀ ∈ k3PolarizedPeriodClosure κ₀) :
    ∃ U ∈ 𝓝 φ₀, ∃ K ∈ 𝓝 κ₀,
      ∀ φ ∈ U ∩ k3PeriodDomain, ∀ κ ∈ K, ∀ δ ∈ k3Roots,
        indefForm 3 19 (k3RealEmbed δ) κ = 0 →
        k3RealEmbed δ ∈ k3RealHodge11 φ →
        indefForm 3 19 (k3RealEmbed δ) κ₀ = 0 ∧ k3RealEmbed δ ∈ k3RealHodge11 φ₀ := by
  set z₀ : K3ComplexSpace := φ₀.rep
  have hz₀ : z₀ ≠ 0 := φ₀.rep_ne_zero
  obtain ⟨hv_pos, hv_orth⟩ := k3Polarized_pos_frame hφ₀
  have hre_cont : Continuous (k3ComplexRe : K3ComplexSpace → K3RealSpace) := continuous_k3ComplexRe
  have him_cont : Continuous (k3ComplexIm : K3ComplexSpace → K3RealSpace) := continuous_k3ComplexIm
  have hε : ∃ ε : ℝ, 0 < ε ∧
      ∀ z : K3ComplexSpace, ‖z - z₀‖ < ε → ∀ κ : K3RealSpace, ‖κ - κ₀‖ < ε →
        ∀ δ ∈ k3Roots, indefForm 3 19 (k3RealEmbed δ) κ = 0 →
          k3ComplexForm (k3RealToComplex (k3RealEmbed δ)) z = 0 →
          indefForm 3 19 (k3RealEmbed δ) κ₀ = 0 ∧ k3RealEmbed δ ∈ k3RealHodge11 φ₀ := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ z : K3ComplexSpace, ‖z - z₀‖ < (1 : ℝ) / (n + 1) ∧
        ∃ κ : K3RealSpace, ‖κ - κ₀‖ < (1 : ℝ) / (n + 1) ∧
          ∃ δ ∈ k3Roots, indefForm 3 19 (k3RealEmbed δ) κ = 0 ∧
            k3ComplexForm (k3RealToComplex (k3RealEmbed δ)) z = 0 ∧
            ¬ (indefForm 3 19 (k3RealEmbed δ) κ₀ = 0 ∧ k3RealEmbed δ ∈ k3RealHodge11 φ₀) := by
      intro n
      obtain ⟨z, hz, κ, hκ, δ, hδ, h1, h2, h3⟩ := hno (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨z, hz, κ, hκ, δ, hδ, h1, h2, fun ⟨a, b⟩ ↦ h3 a b⟩
    choose z hz κ hκ δ hδ hδκ hδz hbad using hseq
    have hlim_z : Tendsto z atTop (𝓝 z₀) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      exact (hz n).trans_le
        ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le)
    have hlim_κ : Tendsto κ atTop (𝓝 κ₀) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      exact (hκ n).trans_le
        ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le)
    have hδ_re : ∀ n, indefForm 3 19 (k3RealEmbed (δ n)) (k3ComplexRe (z n)) = 0 := fun n ↦ by
      have h := congrArg Complex.re (hδz n)
      rw [k3ComplexForm_realToComplex_right] at h
      simpa using h
    have hδ_im : ∀ n, indefForm 3 19 (k3RealEmbed (δ n)) (k3ComplexIm (z n)) = 0 := fun n ↦ by
      have h := congrArg Complex.im (hδz n)
      rw [k3ComplexForm_realToComplex_right] at h
      simpa using h
    by_cases hbdd : ∃ R : ℝ, Set.Infinite {n : ℕ | ‖k3RealEmbed (δ n)‖ ≤ R}
    · obtain ⟨R, hRinf⟩ := hbdd
      have hfinR : {x : k3Lattice | ‖k3RealEmbed x‖ ≤ R}.Finite := finite_k3RealEmbed_norm_le R
      have hfib : ∃ δ₀ ∈ {x : k3Lattice | ‖k3RealEmbed x‖ ≤ R}, Set.Infinite {n | δ n = δ₀} := by
        by_contra hall
        push Not at hall
        have hsub : {n : ℕ | ‖k3RealEmbed (δ n)‖ ≤ R} ⊆
            ⋃ x ∈ {x : k3Lattice | ‖k3RealEmbed x‖ ≤ R}, {n | δ n = x} := fun n hn ↦
          Set.mem_iUnion₂.mpr ⟨δ n, hn, rfl⟩
        exact hRinf ((hfinR.biUnion hall).subset hsub)
      obtain ⟨δ₀, -, hinf_fib⟩ := hfib
      have hfreq : ∃ᶠ n in atTop, δ n = δ₀ :=
        Nat.frequently_atTop_iff_infinite.mpr hinf_fib
      obtain ⟨n₀, hn₀⟩ := hinf_fib.nonempty
      have h1 : indefForm 3 19 (k3RealEmbed δ₀) κ₀ = 0 :=
        tendsto_nhds_unique_of_frequently_eq (tendsto_indefForm_left (k3RealEmbed δ₀) hlim_κ)
          tendsto_const_nhds (hfreq.mono fun n hn ↦ by rw [← hn]; exact hδκ n)
      have h2 : indefForm 3 19 (k3RealEmbed δ₀) (k3ComplexRe z₀) = 0 :=
        tendsto_nhds_unique_of_frequently_eq
          (tendsto_indefForm_left (k3RealEmbed δ₀) (hre_cont.continuousAt.tendsto.comp hlim_z))
          tendsto_const_nhds (hfreq.mono fun n hn ↦ by rw [← hn]; exact hδ_re n)
      have h3 : indefForm 3 19 (k3RealEmbed δ₀) (k3ComplexIm z₀) = 0 :=
        tendsto_nhds_unique_of_frequently_eq
          (tendsto_indefForm_left (k3RealEmbed δ₀) (him_cont.continuousAt.tendsto.comp hlim_z))
          tendsto_const_nhds (hfreq.mono fun n hn ↦ by rw [← hn]; exact hδ_im n)
      exact hbad n₀ ⟨by rw [hn₀]; exact h1, by rw [hn₀, mem_k3RealHodge11_iff]; exact ⟨h2, h3⟩⟩
    · push Not at hbdd
      have hnorm_pos : ∀ n, 0 < ‖k3RealEmbed (δ n)‖ := fun n ↦ by
        refine norm_pos_iff.mpr fun h0 ↦ ?_
        have hq := indefForm_k3RealEmbed (δ n) (δ n)
        rw [h0, map_zero, mem_k3Roots_iff.mp (hδ n)] at hq
        norm_num at hq
      have hnorm_atTop : Tendsto (fun n ↦ ‖k3RealEmbed (δ n)‖) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro R
        have hfin := hbdd R
        obtain ⟨N, -, hN⟩ := hfin.bddAbove.exists_ge 0
        refine ⟨N + 1, fun n hn ↦ ?_⟩
        by_contra hle
        push Not at hle
        have : n ≤ N := hN n hle.le
        omega
      let u : ℕ → K3RealSpace := fun n ↦ ‖k3RealEmbed (δ n)‖⁻¹ • k3RealEmbed (δ n)
      have hu_mem : ∀ n, u n ∈ Metric.sphere (0 : K3RealSpace) 1 := fun n ↦ by
        rw [mem_sphere_zero_iff_norm, _root_.norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (hnorm_pos n), inv_mul_cancel₀ (hnorm_pos n).ne']
      obtain ⟨u₀, hu₀_mem, sub, hsub_mono, hu_lim⟩ :=
        (isCompact_sphere (0 : K3RealSpace) 1).tendsto_subseq hu_mem
      have hκ_sub : Tendsto (fun k ↦ κ (sub k)) atTop (𝓝 κ₀) :=
        hlim_κ.comp hsub_mono.tendsto_atTop
      have hz_re_sub : Tendsto (fun k ↦ k3ComplexRe (z (sub k))) atTop (𝓝 (k3ComplexRe z₀)) :=
        hre_cont.continuousAt.tendsto.comp (hlim_z.comp hsub_mono.tendsto_atTop)
      have hz_im_sub : Tendsto (fun k ↦ k3ComplexIm (z (sub k))) atTop (𝓝 (k3ComplexIm z₀)) :=
        him_cont.continuousAt.tendsto.comp (hlim_z.comp hsub_mono.tendsto_atTop)
      have hu_κ : indefForm 3 19 u₀ κ₀ = 0 := by
        have ht : Tendsto (fun k ↦ indefForm 3 19 (u (sub k)) (κ (sub k))) atTop
            (𝓝 (indefForm 3 19 u₀ κ₀)) := tendsto_indefForm_both hu_lim hκ_sub
        have hzero : (fun k ↦ indefForm 3 19 (u (sub k)) (κ (sub k))) = fun _ ↦ 0 :=
          funext fun k ↦ by simp [u, hδκ (sub k)]
        rw [hzero] at ht
        exact tendsto_nhds_unique ht tendsto_const_nhds
      have hu_re : indefForm 3 19 u₀ (k3ComplexRe z₀) = 0 := by
        have ht : Tendsto (fun k ↦ indefForm 3 19 (u (sub k)) (k3ComplexRe (z (sub k)))) atTop
            (𝓝 (indefForm 3 19 u₀ (k3ComplexRe z₀))) := tendsto_indefForm_both hu_lim hz_re_sub
        have hzero : (fun k ↦ indefForm 3 19 (u (sub k)) (k3ComplexRe (z (sub k)))) =
            fun _ ↦ 0 := funext fun k ↦ by simp [u, hδ_re (sub k)]
        rw [hzero] at ht
        exact tendsto_nhds_unique ht tendsto_const_nhds
      have hu_im : indefForm 3 19 u₀ (k3ComplexIm z₀) = 0 := by
        have ht : Tendsto (fun k ↦ indefForm 3 19 (u (sub k)) (k3ComplexIm (z (sub k)))) atTop
            (𝓝 (indefForm 3 19 u₀ (k3ComplexIm z₀))) := tendsto_indefForm_both hu_lim hz_im_sub
        have hzero : (fun k ↦ indefForm 3 19 (u (sub k)) (k3ComplexIm (z (sub k)))) =
            fun _ ↦ 0 := funext fun k ↦ by simp [u, hδ_im (sub k)]
        rw [hzero] at ht
        exact tendsto_nhds_unique ht tendsto_const_nhds
      have hu_self : indefForm 3 19 u₀ u₀ = 0 := by
        have ht : Tendsto (fun k ↦ indefForm 3 19 (u (sub k)) (u (sub k))) atTop
            (𝓝 (indefForm 3 19 u₀ u₀)) := tendsto_indefForm_both hu_lim hu_lim
        have hval : (fun k ↦ indefForm 3 19 (u (sub k)) (u (sub k))) =
            fun k ↦ (-2 : ℝ) * (‖k3RealEmbed (δ (sub k))‖⁻¹) ^ 2 := funext fun k ↦ by
          simp only [u, map_smul, LinearMap.smul_apply, smul_eq_mul, indefForm_k3RealEmbed,
            mem_k3Roots_iff.mp (hδ (sub k)), Int.cast_neg, Int.cast_ofNat]
          ring
        have ht0 : Tendsto (fun k ↦ (-2 : ℝ) * (‖k3RealEmbed (δ (sub k))‖⁻¹) ^ 2) atTop (𝓝 0) := by
          have hinv : Tendsto (fun k ↦ ‖k3RealEmbed (δ (sub k))‖⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (hnorm_atTop.comp hsub_mono.tendsto_atTop)
          simpa using (tendsto_const_nhds (x := (-2 : ℝ))).mul (hinv.pow 2)
        rw [hval] at ht
        exact tendsto_nhds_unique ht ht0
      have hu0 : u₀ = 0 := by
        refine eq_zero_of_nonneg_orth_to_pos_frame hv_pos hv_orth (fun i ↦ ?_) hu_self.ge
        fin_cases i
        · exact hu_κ
        · exact hu_re
        · exact hu_im
      rw [mem_sphere_zero_iff_norm, hu0, norm_zero] at hu₀_mem
      norm_num at hu₀_mem
  obtain ⟨ε, hε_pos, hε_prop⟩ := hε
  let V : Set {z : K3ComplexSpace // z ≠ 0} := {z | ‖z.1 - z₀‖ < ε}
  have hV_open : IsOpen V :=
    isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const
  let U : Set (ℙ ℂ K3ComplexSpace) := Projectivization.mk' ℂ '' V
  have hU_open : IsOpen U := Projectivization.isOpenMap_mk' V hV_open
  have hφ₀_U : φ₀ ∈ U :=
    ⟨⟨z₀, hz₀⟩, by simp [V, hε_pos], Projectivization.mk_rep φ₀⟩
  refine ⟨U, hU_open.mem_nhds hφ₀_U, Metric.ball κ₀ ε, Metric.ball_mem_nhds κ₀ hε_pos, ?_⟩
  rintro φ ⟨⟨⟨z, hz⟩, hzV, rfl⟩, -⟩ κ hκ δ hδ hκδ hφδ
  rw [Metric.mem_ball, dist_eq_norm] at hκ
  exact hε_prop z hzV κ hκ δ hδ hκδ ((mem_k3RealHodge11_mk_iff hz).mp hφδ)

/-- At any `φ₀ ∈ k3PolarizedPeriodClosure κ₀`, only finitely many $(-2)$-roots lie in
`κ₀^⊥ ∩ H^{1, 1}_ℝ(φ₀)`. -/
theorem finite_k3OrthRoots_inter_hodge11 {κ₀ : K3RealSpace} {φ₀ : ℙ ℂ K3ComplexSpace}
    (hφ₀ : φ₀ ∈ k3PolarizedPeriodClosure κ₀) :
    {δ ∈ k3OrthRoots κ₀ | k3RealEmbed δ ∈ k3RealHodge11 φ₀}.Finite := by
  obtain ⟨hv_pos, hv_orth⟩ := k3Polarized_pos_frame hφ₀
  let S : Set K3RealSpace :=
    Metric.sphere (0 : K3RealSpace) 1 ∩
      {u | indefForm 3 19 u κ₀ = 0 ∧ indefForm 3 19 u (k3ComplexRe φ₀.rep) = 0 ∧
        indefForm 3 19 u (k3ComplexIm φ₀.rep) = 0}
  have hS_closed : IsClosed
      {u : K3RealSpace | indefForm 3 19 u κ₀ = 0 ∧ indefForm 3 19 u (k3ComplexRe φ₀.rep) = 0 ∧
        indefForm 3 19 u (k3ComplexIm φ₀.rep) = 0} := by
    have hc (w : K3RealSpace) : IsClosed {u : K3RealSpace | indefForm 3 19 u w = 0} :=
      isClosed_eq ((continuous_indefForm 3 19).comp (continuous_id.prodMk continuous_const))
        continuous_const
    exact (hc κ₀).inter ((hc (k3ComplexRe φ₀.rep)).inter (hc (k3ComplexIm φ₀.rep)))
  have hS_compact : IsCompact S := (isCompact_sphere 0 1).inter_right hS_closed
  by_cases hS : S.Nonempty
  · obtain ⟨u₀, hu₀, hmax⟩ := hS_compact.exists_isMaxOn hS
      ((continuous_indefForm 3 19).comp (continuous_id.prodMk continuous_id)).continuousOn
    have hm_neg : indefForm 3 19 u₀ u₀ < 0 := by
      by_contra hge
      push Not at hge
      have hu0 : u₀ = 0 := eq_zero_of_nonneg_orth_to_pos_frame hv_pos hv_orth (fun i ↦ by
        fin_cases i
        · exact hu₀.2.1
        · exact hu₀.2.2.1
        · exact hu₀.2.2.2) hge
      have h1 := mem_sphere_zero_iff_norm.mp hu₀.1
      rw [hu0, norm_zero] at h1
      norm_num at h1
    let R : ℝ := Real.sqrt (-2 / indefForm 3 19 u₀ u₀)
    refine (finite_k3RealEmbed_norm_le R).subset fun δ ⟨⟨hδ, hδκ⟩, hδφ⟩ ↦ ?_
    have hv_ne : k3RealEmbed δ ≠ 0 := fun h0 ↦ by
      have hq := indefForm_k3RealEmbed δ δ
      rw [h0, map_zero, mem_k3Roots_iff.mp hδ] at hq
      norm_num at hq
    have hnorm_pos : 0 < ‖k3RealEmbed δ‖ := norm_pos_iff.mpr hv_ne
    let u : K3RealSpace := ‖k3RealEmbed δ‖⁻¹ • k3RealEmbed δ
    have hu_S : u ∈ S := by
      obtain ⟨hre, him⟩ := mem_k3RealHodge11_iff.mp hδφ
      refine ⟨?_, by simp [u, hδκ], by simp [u, hre], by simp [u, him]⟩
      rw [mem_sphere_zero_iff_norm, _root_.norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hnorm_pos, inv_mul_cancel₀ hnorm_pos.ne']
    have hle : indefForm 3 19 u u ≤ indefForm 3 19 u₀ u₀ := hmax hu_S
    have hu_val : indefForm 3 19 u u = -2 / ‖k3RealEmbed δ‖ ^ 2 := by
      simp only [u, map_smul, LinearMap.smul_apply, smul_eq_mul, indefForm_k3RealEmbed,
        mem_k3Roots_iff.mp hδ, Int.cast_neg, Int.cast_ofNat]
      ring
    rw [hu_val, div_le_iff₀ (sq_pos_of_pos hnorm_pos)] at hle
    have hsq : ‖k3RealEmbed δ‖ ^ 2 ≤ -2 / indefForm 3 19 u₀ u₀ := by
      rw [le_div_iff_of_neg hm_neg]; linarith
    change ‖k3RealEmbed δ‖ ≤ R
    rw [← Real.sqrt_sq hnorm_pos.le]
    exact Real.sqrt_le_sqrt hsq
  · have hempty : {δ ∈ k3OrthRoots κ₀ | k3RealEmbed δ ∈ k3RealHodge11 φ₀} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro δ ⟨⟨hδ, hδκ⟩, hδφ⟩
      have hv_ne : k3RealEmbed δ ≠ 0 := fun h0 ↦ by
        have hq := indefForm_k3RealEmbed δ δ
        rw [h0, map_zero, mem_k3Roots_iff.mp hδ] at hq
        norm_num at hq
      have hnorm_pos : 0 < ‖k3RealEmbed δ‖ := norm_pos_iff.mpr hv_ne
      obtain ⟨hre, him⟩ := mem_k3RealHodge11_iff.mp hδφ
      refine hS ⟨‖k3RealEmbed δ‖⁻¹ • k3RealEmbed δ, ?_, by simp [hδκ], by simp [hre],
        by simp [him]⟩
      rw [mem_sphere_zero_iff_norm, _root_.norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hnorm_pos, inv_mul_cancel₀ hnorm_pos.ne']
    rw [hempty]
    exact Set.finite_empty

/-- **Local finiteness of the root hyperplane arrangement
$\{H_\delta\}_{\delta \in \Delta_\kappa}$.** Every point $\varphi_0 \in \overline{M}_\kappa$ has
an open neighborhood `U` meeting only finitely many hyperplanes `k3RootHyperplane κ δ`. -/
theorem k3_rootHyperplanes_locallyFinite {κ : K3RealSpace} {φ₀ : ℙ ℂ K3ComplexSpace}
    (hφ₀ : φ₀ ∈ k3PolarizedPeriodClosure κ) :
    ∃ U : Set (ℙ ℂ K3ComplexSpace), IsOpen U ∧ φ₀ ∈ U ∧
      {δ ∈ k3OrthRoots κ | (k3RootHyperplane κ δ ∩ U).Nonempty}.Finite := by
  obtain ⟨U₀, hU₀_nhds, K, hK_nhds, hcont⟩ := k3_period_continuity hφ₀
  obtain ⟨U, hU_sub, hU_open, hφ₀_U⟩ := mem_nhds_iff.mp hU₀_nhds
  refine ⟨U, hU_open, hφ₀_U, (finite_k3OrthRoots_inter_hodge11 hφ₀).subset ?_⟩
  rintro δ ⟨hδ, ⟨φ, hφH, hφU⟩⟩
  refine ⟨hδ, ?_⟩
  exact (hcont φ ⟨hU_sub hφU, hφH.1.1⟩ κ (mem_of_mem_nhds hK_nhds) δ hδ.1 hδ.2 hφH.2).2

/-- **Openness of $M_\kappa$ inside $\overline{M}_\kappa$.** The complement of all root
hyperplanes `{H_δ | δ ∈ k3OrthRoots κ}` is open in the subspace topology on
`k3PolarizedPeriodClosure κ`. -/
theorem isOpen_k3PolarizedPeriodDomain (κ : K3RealSpace) :
    IsOpen {φ : k3PolarizedPeriodClosure κ | φ.1 ∈ k3PolarizedPeriodDomain κ} := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨φ₀, hφ₀⟩ hmem
  obtain ⟨U₀, hU₀_nhds, K, hK_nhds, hcont⟩ := k3_period_continuity hφ₀
  obtain ⟨U, hU_sub, hU_open, hφ₀_U⟩ := mem_nhds_iff.mp hU₀_nhds
  refine ⟨Subtype.val ⁻¹' U, ?_, hU_open.preimage continuous_subtype_val, hφ₀_U⟩
  rintro ⟨φ, hφ⟩ hφU
  refine ⟨hφ, ?_⟩
  simp only [Set.mem_iUnion, mem_k3RootHyperplane_iff, not_exists]
  intro δ hδ ⟨_, hφδ⟩
  have h0 := (hcont φ ⟨hU_sub hφU, hφ.1⟩ κ (mem_of_mem_nhds hK_nhds) δ hδ.1 hδ.2 hφδ).2
  exact hmem.2 (Set.mem_iUnion₂.mpr ⟨δ, hδ, ⟨hφ₀, h0⟩⟩)

/-- Every $(-2)$-root in `k3Lattice` is primitive. -/
theorem isPrimitive_of_mem_k3Roots {δ : k3Lattice} (hδ : δ ∈ k3Roots) :
    IsPrimitiveLatticeVec k3Lattice δ := by
  rw [mem_k3Roots_iff] at hδ
  refine ⟨fun h0 ↦ by rw [h0, map_zero] at hδ; norm_num at hδ, ?_⟩
  intro n w hnw
  have hq : n ^ 2 * k3Lattice.integralForm w w = -2 := by
    have := congrArg (fun x ↦ k3Lattice.integralForm x x) hnw
    simpa [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, sq, mul_assoc, hδ] using this
  rw [Int.isUnit_iff]
  by_contra h
  push Not at h
  have hge4 : 4 ≤ n ^ 2 ∨ n = 0 := by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · left; nlinarith [show n ≤ -2 by omega]
    · right; rfl
    · left; nlinarith [show 2 ≤ n by omega]
  rcases hge4 with h4 | rfl
  · rcases le_or_gt 0 (k3Lattice.integralForm w w) with hm | hm
    · nlinarith [sq_nonneg n]
    · nlinarith [show k3Lattice.integralForm w w ≤ -1 by omega]
  · norm_num at hq

/-- Every $(-2)$-root satisfies `-\delta \ne \delta`. -/
theorem neg_ne_self_of_mem_k3Roots {δ : k3Lattice} (hδ : δ ∈ k3Roots) : -δ ≠ δ := by
  intro h
  have h2 : (2 : ℤ) • δ = 0 := by
    rw [two_zsmul, ← add_neg_cancel δ]; nth_rw 2 [← h]
  have hq := congrArg (fun x ↦ k3Lattice.integralForm x x) h2
  simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, map_zero,
    mem_k3Roots_iff.mp hδ] at hq
  norm_num at hq

/-- Root hyperplanes are invariant under negating the root: $H_{-\delta} = H_\delta$. -/
@[simp] theorem k3RootHyperplane_neg (κ : K3RealSpace) (δ : k3Lattice) :
    k3RootHyperplane κ (-δ) = k3RootHyperplane κ δ := by
  ext φ
  simp only [mem_k3RootHyperplane_iff, map_neg, Submodule.neg_mem_iff]

/-! ### 3. Concrete `[Nontrivial]` non-vacuity witnesses -/

section Witnesses

open IntegralLattice

private lemma hyperbolicPlane_basis_add_self :
    hyperbolicPlane.integralForm (hyperbolicPlaneBasis 0 + hyperbolicPlaneBasis 1)
      (hyperbolicPlaneBasis 0 + hyperbolicPlaneBasis 1) = 2 := by
  have hgram : ∀ i j : Fin 2,
      hyperbolicPlane.integralForm (hyperbolicPlaneBasis i) (hyperbolicPlaneBasis j) =
        if i = j then 0 else 1 := fun i j ↦ by
    rw [← hyperbolicPlane.gramMatrix_apply, gramMatrix_hyperbolicPlaneBasis]
    fin_cases i <;> fin_cases j <;> decide
  simp only [map_add, LinearMap.add_apply, hgram]; decide

/-- Concrete `[Nontrivial]` positive and negative witnesses for `k3PeriodDomain`, Hodge subspaces
(`k3Hodge20`, `k3Hodge02`, `k3Hodge11`, `k3RealHodge11`, `k3HodgePosCone`), root sets
(`k3AlgRoots`, `k3OrthRoots`), and polarized domains (`k3MarkedPolarizedClosure`,
`k3MarkedPolarizedDomain`, `k3PolarizedPeriodClosure`, `k3RootHyperplane`,
`k3PolarizedPeriodDomain`), including an explicit element of `k3PolarizedPeriodDomain`. -/
theorem k3PolarizedPeriod_nontrivial_witnesses :
    ∃ (φ φBad : ℙ ℂ K3ComplexSpace) (κ₀ κBad : K3RealSpace) (u₁ : k3Lattice),
      φ ∈ k3PeriodDomain ∧ φBad ∉ k3PeriodDomain ∧
      φ.rep ∈ k3Hodge20 φ ∧ 0 ∈ k3Hodge20 φ ∧ k3ComplexConj φ.rep ∈ k3Hodge02 φ ∧
      k3RealToComplex κ₀ ∈ k3Hodge11 φ ∧ k3RealToComplex (k3RealEmbed u₁) ∉ k3Hodge11 φ ∧
      κ₀ ∈ k3HodgePosCone φ ∧ κBad ∉ k3HodgePosCone φ ∧
      k3BaseRoot ∈ k3AlgRoots φ ∧ k3BaseRoot ∈ k3OrthRoots κ₀ ∧
      k3BaseRoot ∉ k3OrthRoots (k3RealEmbed k3BaseRoot) ∧
      (φ, κ₀) ∈ k3MarkedPolarizedClosure ∧ (φ, κBad) ∉ k3MarkedPolarizedClosure ∧
      φ ∈ k3PolarizedPeriodClosure κ₀ ∧ φBad ∉ k3PolarizedPeriodClosure κ₀ ∧
      φ ∈ k3RootHyperplane κ₀ k3BaseRoot ∧ φ ∉ k3PolarizedPeriodDomain κ₀ ∧
      (φ, κ₀) ∉ k3MarkedPolarizedDomain ∧
      (∃ κ : K3RealSpace, φ ∈ k3PolarizedPeriodDomain κ ∧ (φ, κ) ∈ k3MarkedPolarizedDomain) := by
  let u₀ : k3Lattice :=
    k3BlockEquiv.symm ((hyperbolicPlaneBasis 0 + hyperbolicPlaneBasis 1, 0, 0), (0, 0))
  let u₁ : k3Lattice :=
    k3BlockEquiv.symm ((0, hyperbolicPlaneBasis 0 + hyperbolicPlaneBasis 1, 0), (0, 0))
  let u₂ : k3Lattice :=
    k3BlockEquiv.symm ((0, 0, hyperbolicPlaneBasis 0 + hyperbolicPlaneBasis 1), (0, 0))
  let κ₀ : K3RealSpace := k3RealEmbed u₀
  let κBad : K3RealSpace := k3RealEmbed k3BaseIsotropic
  let z : K3ComplexSpace :=
    k3RealToComplex (k3RealEmbed u₁) + Complex.I • k3RealToComplex (k3RealEmbed u₂)
  have hh : hyperbolicPlane.integralForm (hyperbolicPlaneBasis 0 + hyperbolicPlaneBasis 1)
      (hyperbolicPlaneBasis 0 + hyperbolicPlaneBasis 1) = 2 := hyperbolicPlane_basis_add_self
  have hu00 : k3Lattice.integralForm u₀ u₀ = 2 := by
    rw [integralForm_k3Lattice_block_eq]
    dsimp [u₀]; simp only [k3BlockEquiv.apply_symm_apply, map_zero, add_zero]; exact hh
  have hu11 : k3Lattice.integralForm u₁ u₁ = 2 := by
    rw [integralForm_k3Lattice_block_eq]
    dsimp [u₁]; simp only [k3BlockEquiv.apply_symm_apply, map_zero, zero_add, add_zero]; exact hh
  have hu22 : k3Lattice.integralForm u₂ u₂ = 2 := by
    rw [integralForm_k3Lattice_block_eq]
    dsimp [u₂]; simp only [k3BlockEquiv.apply_symm_apply, map_zero, zero_add, add_zero]; exact hh
  have hu1 : 0 < indefForm 3 19 (k3RealEmbed u₁) (k3RealEmbed u₁) := by
    rw [indefForm_k3RealEmbed, hu11]; norm_num
  have hu0 : 0 < indefForm 3 19 κ₀ κ₀ := by
    rw [indefForm_k3RealEmbed, hu00]; norm_num
  have hz : z ≠ 0 := fun h0 ↦ by
    have hre := congrArg k3ComplexRe h0
    rw [map_add, k3ComplexRe_realToComplex, k3ComplexRe_I_smul_realToComplex, add_zero,
      map_zero] at hre
    have hpos : 0 < indefForm 3 19 (k3RealEmbed u₁) (k3RealEmbed u₁) := hu1
    rw [hre] at hpos; simp at hpos
  have hκ₀_ne : k3RealToComplex κ₀ ≠ 0 := fun h0 ↦ by
    have hre := congrArg k3ComplexRe h0
    rw [k3ComplexRe_realToComplex, map_zero] at hre
    have hpos : 0 < indefForm 3 19 κ₀ κ₀ := hu0
    rw [hre] at hpos; simp at hpos
  let φ : ℙ ℂ K3ComplexSpace := Projectivization.mk ℂ z hz
  let φBad : ℙ ℂ K3ComplexSpace := Projectivization.mk ℂ (k3RealToComplex κ₀) hκ₀_ne
  refine ⟨φ, φBad, κ₀, κBad, u₁, ?_⟩
  have hu01 : k3Lattice.integralForm u₀ u₁ = 0 := by
    rw [integralForm_k3Lattice_block_eq]; simp [u₀, u₁]
  have hu02 : k3Lattice.integralForm u₀ u₂ = 0 := by
    rw [integralForm_k3Lattice_block_eq]; simp [u₀, u₂]
  have hu12 : k3Lattice.integralForm u₁ u₂ = 0 := by
    rw [integralForm_k3Lattice_block_eq]; simp [u₁, u₂]
  have hr_u : ∀ (u : k3Lattice), (k3BlockEquiv u).2.1 = 0 →
      k3Lattice.integralForm k3BaseRoot u = 0 := by
    intro u hu
    refine (integralForm_orthogonalSum hyperbolicPlaneThree negativeE₈PairLattice
      k3BaseRoot u).trans ?_
    have hfst : orthogonalSumFst hyperbolicPlaneThree negativeE₈PairLattice k3BaseRoot = 0 :=
      orthogonalSumFst_inr hyperbolicPlaneThree negativeE₈PairLattice _
    have hsnd : orthogonalSumSnd hyperbolicPlaneThree negativeE₈PairLattice k3BaseRoot =
        orthogonalSumInl negativeTypeE₈RootLattice negativeTypeE₈RootLattice _ :=
      orthogonalSumSnd_inr hyperbolicPlaneThree negativeE₈PairLattice _
    rw [hfst, hsnd]
    simp only [map_zero, LinearMap.zero_apply, zero_add]
    refine (integralForm_orthogonalSum negativeTypeE₈RootLattice negativeTypeE₈RootLattice
      _ _).trans ?_
    rw [orthogonalSumFst_inl, orthogonalSumSnd_inl]
    have hfst_u : orthogonalSumFst negativeTypeE₈RootLattice negativeTypeE₈RootLattice
        (orthogonalSumSnd hyperbolicPlaneThree negativeE₈PairLattice u) = 0 := by
      have h1 : orthogonalSumFst negativeTypeE₈RootLattice negativeTypeE₈RootLattice
          (orthogonalSumSnd hyperbolicPlaneThree negativeE₈PairLattice u) =
          (k3BlockEquiv u).2.1 :=
        (orthogonalSumFst_apply negativeTypeE₈RootLattice negativeTypeE₈RootLattice _).trans <|
          congrArg (fun t ↦ (orthogonalSumCarrierEquiv negativeTypeE₈RootLattice
            negativeTypeE₈RootLattice t).1)
            (orthogonalSumSnd_apply hyperbolicPlaneThree negativeE₈PairLattice u)
      exact h1.trans hu
    rw [hfst_u]
    simp only [map_zero, LinearMap.zero_apply, add_zero]
  have hr0 : k3Lattice.integralForm k3BaseRoot u₀ = 0 := hr_u u₀ (by simp [u₀])
  have hr1 : k3Lattice.integralForm k3BaseRoot u₁ = 0 := hr_u u₁ (by simp [u₁])
  have hr2 : k3Lattice.integralForm k3BaseRoot u₂ = 0 := hr_u u₂ (by simp [u₂])
  have hz_re : k3ComplexRe z = k3RealEmbed u₁ := by simp [z]
  have hz_im : k3ComplexIm z = k3RealEmbed u₂ := by simp [z]
  have hquad : k3ComplexForm z z = 0 := by
    rw [k3ComplexForm_self_re_im, hz_re, hz_im, indefForm_k3RealEmbed, indefForm_k3RealEmbed,
      indefForm_k3RealEmbed, hu11, hu22, hu12]; simp
  have hpos : 0 < (k3ComplexForm z (k3ComplexConj z)).re := by
    rw [k3ComplexForm_conj_self, Complex.ofReal_re, hz_re, hz_im, indefForm_k3RealEmbed,
      indefForm_k3RealEmbed, hu11, hu22]; norm_num
  have hφ_mem : φ ∈ k3PeriodDomain := (mem_k3PeriodDomain_mk_iff hz).mpr ⟨hquad, hpos⟩
  have hφBad_not : φBad ∉ k3PeriodDomain := by
    rw [mem_k3PeriodDomain_mk_iff, k3ComplexForm_realToComplex, indefForm_k3RealEmbed, hu00]
    rintro ⟨h0, -⟩; norm_num at h0
  have hκ0_hodge : κ₀ ∈ k3RealHodge11 φ := by
    rw [mem_k3RealHodge11_mk_iff hz, k3ComplexForm_realToComplex_right, hz_re, hz_im,
      indefForm_k3RealEmbed, indefForm_k3RealEmbed, hu01, hu02]; simp
  have hu1_not_hodge : k3RealEmbed u₁ ∉ k3RealHodge11 φ := by
    rw [mem_k3RealHodge11_mk_iff hz, k3ComplexForm_realToComplex_right, hz_re, hz_im,
      indefForm_k3RealEmbed, indefForm_k3RealEmbed, hu11, hu12]
    intro h0; have := congrArg Complex.re h0; simp at this
  have hκ0_pos : 0 < indefForm 3 19 κ₀ κ₀ := hu0
  have hr_hodge : k3RealEmbed k3BaseRoot ∈ k3RealHodge11 φ := by
    rw [mem_k3RealHodge11_mk_iff hz, k3ComplexForm_realToComplex_right, hz_re, hz_im,
      indefForm_k3RealEmbed, indefForm_k3RealEmbed, hr1, hr2]; simp
  have hr_orth0 : k3BaseRoot ∈ k3OrthRoots κ₀ :=
    ⟨k3BaseRoot_mem_k3Roots, by rw [indefForm_k3RealEmbed, hr0]; norm_num⟩
  have hφ_clos : φ ∈ k3PolarizedPeriodClosure κ₀ := ⟨hφ_mem, hκ0_hodge, hκ0_pos⟩
  have hφ_hyp : φ ∈ k3RootHyperplane κ₀ k3BaseRoot := ⟨hφ_clos, hr_hodge⟩
  have hφ_not_dom : φ ∉ k3PolarizedPeriodDomain κ₀ :=
    fun h ↦ h.2 (Set.mem_iUnion₂.mpr ⟨k3BaseRoot, hr_orth0, hφ_hyp⟩)
  have hex_dom : ∃ κ : K3RealSpace,
      φ ∈ k3PolarizedPeriodDomain κ ∧ (φ, κ) ∈ k3MarkedPolarizedDomain := by
    let V : Submodule ℝ K3RealSpace :=
      LinearMap.ker ((indefForm 3 19).flip (k3ComplexRe φ.rep)) ⊓
      LinearMap.ker ((indefForm 3 19).flip (k3ComplexIm φ.rep))
    have hκ₀_V : κ₀ ∈ V := (mem_k3RealHodge11_iff.mp hκ0_hodge)
    let f : k3AlgRoots φ → (V →ₗ[ℝ] ℝ) := fun δ ↦
      ((indefForm 3 19).flip (k3RealEmbed δ.1)).comp V.subtype
    have hf_ne : ∀ δ : k3AlgRoots φ, f δ ≠ 0 := by
      intro δ h0
      have hδV : k3RealEmbed δ.1 ∈ V := mem_k3RealHodge11_iff.mp δ.2.2
      have hv0 := DFunLike.congr_fun h0 ⟨k3RealEmbed δ.1, hδV⟩
      simp only [f, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.BilinForm.flip_apply,
        LinearMap.zero_apply, indefForm_k3RealEmbed, mem_k3Roots_iff.mp δ.2.1] at hv0
      norm_num at hv0
    have hV_dense : Dense (⋂ δ : k3AlgRoots φ, (LinearMap.ker (f δ) : Set V)ᶜ) :=
      dense_iInter_compl_ker_of_countable f hf_ne
    have hU_open : IsOpen {v : V | 0 < indefForm 3 19 v.1 v.1} :=
      isOpen_lt continuous_const ((continuous_indefForm 3 19).comp
        (continuous_subtype_val.prodMk continuous_subtype_val))
    have hU_ne : ({v : V | 0 < indefForm 3 19 v.1 v.1} : Set V).Nonempty :=
      ⟨⟨κ₀, hκ₀_V⟩, hκ0_pos⟩
    obtain ⟨⟨κ, hκV⟩, hκ_pos, hκ_avoid⟩ := hV_dense.inter_open_nonempty _ hU_open hU_ne
    have hκ_hodge : κ ∈ k3RealHodge11 φ := mem_k3RealHodge11_iff.mpr hκV
    have hκ_marked : (φ, κ) ∈ k3MarkedPolarizedDomain := by
      refine ⟨⟨hφ_mem, hκ_hodge, hκ_pos⟩, fun δ hδ h0 ↦ ?_⟩
      have hm := Set.mem_iInter.mp hκ_avoid ⟨δ, hδ⟩
      apply hm
      simpa [f, LinearMap.mem_ker, (isSymm_indefForm 3 19).eq κ (k3RealEmbed δ)] using h0
    exact ⟨κ, mem_k3PolarizedPeriodDomain_iff.mpr hκ_marked, hκ_marked⟩
  exact ⟨hφ_mem, hφBad_not,
    by rw [mem_k3Hodge20_iff]; exact Submodule.mem_span_singleton_self _,
    Submodule.zero_mem _,
    by rw [mem_k3Hodge02_iff]; exact Submodule.mem_span_singleton_self _,
    realToComplex_mem_k3Hodge11_iff.mpr hκ0_hodge,
    fun h ↦ hu1_not_hodge (realToComplex_mem_k3Hodge11_iff.mp h),
    ⟨hκ0_hodge, hκ0_pos⟩,
    fun h ↦ by
      have h0 : indefForm 3 19 κBad κBad = 0 := by
        rw [indefForm_k3RealEmbed, integralForm_k3BaseIsotropic_self]; norm_num
      linarith [h.2],
    ⟨k3BaseRoot_mem_k3Roots, hr_hodge⟩,
    hr_orth0,
    fun h ↦ by
      have hq := h.2
      rw [indefForm_k3RealEmbed, mem_k3Roots_iff.mp k3BaseRoot_mem_k3Roots] at hq
      norm_num at hq,
    ⟨hφ_mem, hκ0_hodge, hκ0_pos⟩,
    fun h ↦ by
      have h0 : indefForm 3 19 κBad κBad = 0 := by
        rw [indefForm_k3RealEmbed, integralForm_k3BaseIsotropic_self]; norm_num
      linarith [h.2.2],
    hφ_clos,
    fun h ↦ hφBad_not h.1,
    hφ_hyp,
    hφ_not_dom,
    fun h ↦ hφ_not_dom (mem_k3PolarizedPeriodDomain_iff.mpr h),
    hex_dom⟩

end Witnesses

end AlgebraicGeometry
