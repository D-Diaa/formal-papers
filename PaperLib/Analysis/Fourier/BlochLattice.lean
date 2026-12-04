module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Planar Dual Lattices, Pontryagin Lattice Characters, and Nonabelian Bloch Multiplets

Euclidean dual lattices (`ZLattice.dual`) and Pontryagin unitary characters for discrete planar
lattices $\Gamma \subseteq \mathbb{C}$, polar and abelianization decompositions for complex
characters of arbitrary groups, nonabelian Bloch multiplets and their irreducible Schur dichotomy,
reusable unitary Pauli matrices and two-generator irreducibility criteria, simultaneous orthonormal
Bloch eigenbases for commuting unitary actions of finite abelian groups, and
non-square-integrability of nonzero unitary Bloch functions in $L^2(\mathbb{C})$.

## Main declarations

* `Complex.latticeOfUHP`, `Complex.mem_dual_latticeOfUHP_iff`, `Complex.dual_latticeOfUHP`,
  `Complex.dual_latticeOfUHP_eq_smul_neg`, `Complex.dual_latticeOfUHP_eq_smul_inv`: planar
  upper-half-plane lattices $\Lambda_\tau = \mathbb{Z} + \mathbb{Z}\tau$ and explicit dual-basis
  and complex homothety formulas for `ZLattice.dual (Complex.latticeOfUHP τ)`.
* `Complex.latticeChar`, `Complex.latticeChar_eq_one_iff_mem_dual`,
  `Complex.latticeCharEquiv`: unitary lattice characters and Pontryagin duality
  $\mathbb{C} / \Gamma^\vee \simeq \mathrm{Hom}(\Gamma, \mathbb{T})$.
* `MonoidHom.complexUnitsPolarEquiv`, `MonoidHom.abelianizationCircleEquiv`: polar decomposition
  and abelianization of complex characters.
* `LinearMap.IsBlochMultiplet`, `LinearMap.blochSubspace`, `LinearMap.IsIrreducibleUnitaryRep`,
  `LinearMap.IsBlochMultiplet.linearIndependent_or_eq_zero_of_isIrreducible`,
  `LinearMap.blochSubspace_invariant`: nonabelian Bloch multiplets, Schur dichotomy, and
  Bloch-subspace invariance.
* `LinearMap.charSubspace`, `LinearMap.charSubspace_isOrtho`, `LinearMap.iSup_charSubspace_eq_top`,
  `LinearMap.charSubspace_invariant`, `LinearMap.exists_orthonormalBasis_bloch_eigenvectors`:
  simultaneous orthonormal Bloch eigenbases for finite abelian unitary symmetries.
* `Complex.ae_eq_zero_of_memLp_two_of_quasiperiodic`: non-square-integrability of nonzero unitary
  Bloch functions on $\mathbb{C}$.
* `Complex.dual_latticeOfUHP_I`, `Complex.dual_latticeOfUHP_twoI_ne`,
  `LinearMap.pauliZMat`, `LinearMap.pauliXMat`, `LinearMap.pauliZUnitary`,
  `LinearMap.pauliXUnitary`, `LinearMap.pauliXUnitary_mul_pauliZUnitary_ne`,
  `LinearMap.isIrreducibleUnitaryRep_of_pauli`, `LinearMap.isIrreducibleUnitaryRep_pauliUnitaryRep`,
  `LinearMap.not_isIrreducibleUnitaryRep_trivial`, `LinearMap.isBlochMultiplet_stdBasis`,
  `LinearMap.not_isBlochMultiplet_const_pauliUnitaryRep`: reusable Pauli unitaries, two-generator
  irreducibility criterion, and positive and negative witnesses.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Pointwise RealInnerProductSpace

namespace Complex

/-! ### Planar upper-half-plane lattices and Euclidean dual-lattice formulas -/

private noncomputable def basisOfUHP (τ : UpperHalfPlane) : Module.Basis (Fin 2) ℝ ℂ :=
  Module.Basis.ofEquivFun
    { toFun z := ![z.re - z.im * (τ.re / τ.im), z.im / τ.im]
      invFun c := (c 0 : ℂ) + (c 1 : ℝ) • (τ : ℂ)
      left_inv z := by
        have him : τ.im ≠ 0 := τ.im_ne_zero
        refine Complex.ext ?_ (by
          simp only [Matrix.cons_val_one, add_im, ofReal_im, smul_im, UpperHalfPlane.coe_im,
            zero_add, smul_eq_mul]; exact div_mul_cancel₀ z.im him)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_re, ofReal_re, smul_re,
          UpperHalfPlane.coe_re, smul_eq_mul]; field_simp; ring
      right_inv c := by
        have him : τ.im ≠ 0 := τ.im_ne_zero
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, add_re, add_im, ofReal_re, ofReal_im,
            smul_re, smul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_add, smul_eq_mul]
          field_simp; ring
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_im, ofReal_im,
            smul_im, UpperHalfPlane.coe_im, zero_add, smul_eq_mul]
          exact mul_div_cancel_right₀ (c 1) him
      map_add' _ _ := by
        ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply, add_re, add_im] <;> ring
      map_smul' _ _ := by
        ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_re, smul_im,
          smul_eq_mul, RingHom.id_apply] <;> ring }

private lemma range_basisOfUHP (τ : UpperHalfPlane) :
    Set.range (basisOfUHP τ) = {(1 : ℂ), (τ : ℂ)} := by
  have hb0 : basisOfUHP τ 0 = 1 := by simp [basisOfUHP]
  have hb1 : basisOfUHP τ 1 = (τ : ℂ) := by simp [basisOfUHP]
  ext z; simp only [Set.mem_range, Fin.exists_fin_two, hb0, hb1, Set.mem_insert_iff,
    Set.mem_singleton_iff]; tauto

/-- The planar lattice `ℤ + ℤ τ ⊆ ℂ` generated by `1` and `τ` for `τ : UpperHalfPlane`. -/
def latticeOfUHP (τ : UpperHalfPlane) : Submodule ℤ ℂ := Submodule.span ℤ {(1 : ℂ), (τ : ℂ)}

/-- Definitional formula for `Complex.latticeOfUHP`. -/
theorem latticeOfUHP_def (τ : UpperHalfPlane) :
    latticeOfUHP τ = Submodule.span ℤ {(1 : ℂ), (τ : ℂ)} := rfl

/-- `1` belongs to `Complex.latticeOfUHP τ`. -/
@[simp]
theorem one_mem_latticeOfUHP (τ : UpperHalfPlane) : (1 : ℂ) ∈ latticeOfUHP τ :=
  Submodule.subset_span (Set.mem_insert 1 _)

/-- `(τ : ℂ)` belongs to `Complex.latticeOfUHP τ`. -/
@[simp]
theorem coe_mem_latticeOfUHP (τ : UpperHalfPlane) : (τ : ℂ) ∈ latticeOfUHP τ :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private lemma latticeOfUHP_eq_span_range (τ : UpperHalfPlane) :
    latticeOfUHP τ = Submodule.span ℤ (Set.range (basisOfUHP τ)) := by
  rw [latticeOfUHP_def, range_basisOfUHP]

/-- Discrete subgroup topology on `Complex.latticeOfUHP τ`. -/
instance instDiscreteTopologyLatticeOfUHP (τ : UpperHalfPlane) :
    DiscreteTopology (latticeOfUHP τ) := by rw [latticeOfUHP_eq_span_range]; infer_instance

/-- Every lattice `Complex.latticeOfUHP τ` (`τ : UpperHalfPlane`) is a full `ℤ`-lattice in `ℂ`. -/
instance instIsZLatticeLatticeOfUHP (τ : UpperHalfPlane) : IsZLattice ℝ (latticeOfUHP τ) where
  span_top := by rw [latticeOfUHP_eq_span_range]; exact ZSpan.span_top (basisOfUHP τ)

/-- Coordinate characterization of membership in `ZLattice.dual (Complex.latticeOfUHP τ)`:
`k ∈ (ℤ + ℤ τ)^∨` iff both `Re k` and `Re k * Re τ + Im k * Im τ` are integers. -/
theorem mem_dual_latticeOfUHP_iff {τ : UpperHalfPlane} {k : ℂ} :
    k ∈ ZLattice.dual (latticeOfUHP τ) ↔
      (∃ n : ℤ, k.re = n) ∧ (∃ m : ℤ, k.re * τ.re + k.im * τ.im = m) := by
  rw [ZLattice.mem_dual]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ γ hγ ↦ ?_⟩
  · simpa using h 1 (one_mem_latticeOfUHP τ)
  · obtain ⟨m, hm⟩ := h (τ : ℂ) (coe_mem_latticeOfUHP τ)
    refine ⟨m, ?_⟩
    simp only [Complex.inner, mul_re, conj_re, conj_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im] at hm
    linarith
  · rw [latticeOfUHP_def, Submodule.mem_span_pair] at hγ
    obtain ⟨a, b, rfl⟩ := hγ
    refine ⟨a * n + b * m, ?_⟩
    simp only [Complex.inner, zsmul_eq_mul, add_mul, add_re, mul_re, mul_im, conj_re, conj_im,
      intCast_re, intCast_im, one_re, one_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      Int.cast_add, Int.cast_mul]
    linear_combination (a : ℝ) * hn + (b : ℝ) * hm

/-- Explicit dual basis formula `(ℤ + ℤ τ)^∨ = ℤ(1 - (Re τ / Im τ) i) + ℤ((1 / Im τ) i)`. -/
theorem dual_latticeOfUHP (τ : UpperHalfPlane) :
    ZLattice.dual (latticeOfUHP τ) =
      Submodule.span ℤ {1 - (τ.re / τ.im : ℝ) * I, (1 / τ.im : ℝ) * I} := by
  have him : τ.im ≠ 0 := τ.im_ne_zero
  have hb0 : basisOfUHP τ 0 = 1 := by simp [basisOfUHP]
  have hb1 : basisOfUHP τ 1 = (τ : ℂ) := by simp [basisOfUHP]
  have hinner (z w : ℂ) : innerₗ ℂ z w = z.re * w.re + z.im * w.im := by
    rw [innerₗ_apply_apply, Complex.inner]; simp only [mul_re, conj_re, conj_im]; ring
  rw [latticeOfUHP_eq_span_range, ZLattice.dual_span_basis (basisOfUHP τ)]
  have hdb : ⇑(LinearMap.BilinForm.dualBasis (innerₗ ℂ) TauCeti.nondegenerate_inner
      (basisOfUHP τ)) = ![1 - (τ.re / τ.im : ℝ) * I, (1 / τ.im : ℝ) * I] := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hb0, hb1, hinner,
        sub_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        sub_im, one_im, mul_im, add_zero, zero_sub, UpperHalfPlane.coe_re,
        UpperHalfPlane.coe_im] <;> field_simp <;> ring
  rw [hdb]; congr 1; ext z
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- First homothety presentation `(ℤ + ℤ τ)^∨ = (i / Im τ) • (ℤ + ℤ(-τ))`. -/
theorem dual_latticeOfUHP_eq_smul_neg (τ : UpperHalfPlane) :
    ZLattice.dual (latticeOfUHP τ) =
      (I / (τ.im : ℂ)) • Submodule.span ℤ {(1 : ℂ), -(τ : ℂ)} := by
  have him : (τ.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr τ.im_ne_zero
  rw [dual_latticeOfUHP, Submodule.smul_span]; congr 1; ext z
  simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left, smul_eq_mul, mul_one]
  have hg1 : I / (τ.im : ℂ) = ((1 / τ.im : ℝ) : ℂ) * I := by push_cast; ring
  have hg2 : I / (τ.im : ℂ) * -(τ : ℂ) = 1 - ((τ.re / τ.im : ℝ) : ℂ) * I := by
    rw [τ.re_add_im.symm]; push_cast; field_simp
    calc -(I * ((τ.re : ℂ) + I * (τ.im : ℂ)))
      _ = -(I * (τ.re : ℂ)) - (I * I) * (τ.im : ℂ) := by ring
      _ = (τ.im : ℂ) - I * (τ.re : ℂ) := by rw [I_mul_I]; ring
  rw [hg2, hg1]; aesop

/-- Second homothety presentation `(ℤ + ℤ τ)^∨ = ((-i τ) / Im τ) • (ℤ + ℤ(-1 / τ))`. -/
theorem dual_latticeOfUHP_eq_smul_inv (τ : UpperHalfPlane) :
    ZLattice.dual (latticeOfUHP τ) =
      ((-I * (τ : ℂ)) / (τ.im : ℂ)) • Submodule.span ℤ {(1 : ℂ), -(1 : ℂ) / (τ : ℂ)} := by
  have htau0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [dual_latticeOfUHP_eq_smul_neg, Submodule.smul_span, Submodule.smul_span]
  congr 1; ext z
  simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left, smul_eq_mul, mul_one]
  have heq1 : (-I * (τ : ℂ)) / (τ.im : ℂ) = I / (τ.im : ℂ) * -(τ : ℂ) := by ring
  have heq2 : (-I * (τ : ℂ)) / (τ.im : ℂ) * (-(1 : ℂ) / (τ : ℂ)) = I / (τ.im : ℂ) := by field_simp
  rw [heq2, heq1]; aesop

/-! ### Lattice characters and Pontryagin dual isomorphism -/

/-- Unitary lattice character `Multiplicative.ofAdd γ ↦ Circle.exp (2 * π * ⟪k, γ⟫_ℝ)`. -/
noncomputable def latticeChar (Γ : Submodule ℤ ℂ) (k : ℂ) : Multiplicative Γ →* Circle where
  toFun g := Circle.exp (2 * Real.pi * inner ℝ k (Multiplicative.toAdd g).val)
  map_one' := by simp
  map_mul' _ _ := by rw [toAdd_mul, Submodule.coe_add, inner_add_right, mul_add, Circle.exp_add]

/-- Definitional formula for `Complex.latticeChar`. -/
theorem latticeChar_def (Γ : Submodule ℤ ℂ) (k : ℂ) (g : Multiplicative Γ) :
    latticeChar Γ k g =
      Circle.exp (2 * Real.pi * inner ℝ k (Multiplicative.toAdd g).val) := rfl

/-- Pointwise evaluation of `Complex.latticeChar` on `Multiplicative.ofAdd γ`. -/
@[simp, grind =]
theorem latticeChar_apply (Γ : Submodule ℤ ℂ) (k : ℂ) (γ : Γ) :
    latticeChar Γ k (Multiplicative.ofAdd γ) =
      Circle.exp (2 * Real.pi * inner ℝ k (γ : ℂ)) := by
  rw [latticeChar_def, toAdd_ofAdd]

/-- The zero wavevector induces the trivial unitary character on `Γ`. -/
@[simp]
theorem latticeChar_zero (Γ : Submodule ℤ ℂ) : latticeChar Γ 0 = 1 :=
  DFunLike.ext _ _ fun _ ↦ by simp [latticeChar_def]

/-- Addition of wavevectors corresponds to multiplication of unitary lattice characters. -/
theorem latticeChar_add (Γ : Submodule ℤ ℂ) (k₁ k₂ : ℂ) :
    latticeChar Γ (k₁ + k₂) = latticeChar Γ k₁ * latticeChar Γ k₂ :=
  DFunLike.ext _ _ fun _ ↦ by
    rw [MonoidHom.mul_apply, latticeChar_def, latticeChar_def, latticeChar_def,
      inner_add_left, mul_add, Circle.exp_add]

/-- Negating a wavevector inverts the corresponding unitary lattice character. -/
@[simp]
theorem latticeChar_neg (Γ : Submodule ℤ ℂ) (k : ℂ) :
    latticeChar Γ (-k) = (latticeChar Γ k)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← latticeChar_add, neg_add_cancel, latticeChar_zero])

/-- A wavevector `k ∈ ℂ` induces the trivial unitary character on `Γ` iff `k ∈ ZLattice.dual Γ`. -/
@[simp, grind =]
theorem latticeChar_eq_one_iff_mem_dual {Γ : Submodule ℤ ℂ} {k : ℂ} :
    latticeChar Γ k = 1 ↔ k ∈ ZLattice.dual Γ := by
  rw [DFunLike.ext_iff, Multiplicative.ofAdd.surjective.forall, ZLattice.mem_dual]
  refine ⟨fun h γ hγ ↦ ?_, fun h ⟨γ, hγ⟩ ↦ ?_⟩
  · have h1 := h ⟨γ, hγ⟩
    rw [latticeChar_apply, MonoidHom.one_apply, Circle.exp_eq_one] at h1
    obtain ⟨n, hn⟩ := h1
    exact ⟨n, mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (by linarith)⟩
  · obtain ⟨n, hn⟩ := h γ hγ
    rw [latticeChar_apply, MonoidHom.one_apply, hn]
    exact Circle.exp_two_pi_mul_int n

/-- Pontryagin dual isomorphism
`Multiplicative (ℂ ⧸ ZLattice.dual Γ) ≃* (Multiplicative Γ →* Circle)` for any full discrete
lattice `Γ ⊆ ℂ`. -/
noncomputable def latticeCharEquiv (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    Multiplicative (ℂ ⧸ ZLattice.dual Γ) ≃* (Multiplicative Γ →* Circle) :=
  MulEquiv.ofBijective
    (AddMonoidHom.toMultiplicativeLeft
      (QuotientAddGroup.lift (ZLattice.dual Γ).toAddSubgroup
        { toFun := fun k ↦ Additive.ofMul (latticeChar Γ k)
          map_zero' := by change latticeChar Γ 0 = 1; exact latticeChar_zero Γ
          map_add' := fun k₁ k₂ ↦ by
            change latticeChar Γ (k₁ + k₂) = _; exact latticeChar_add Γ k₁ k₂ }
        fun k hk ↦ by
          change latticeChar Γ k = 1; exact latticeChar_eq_one_iff_mem_dual.mpr hk))
    (by
      classical
      refine ⟨fun x₁ x₂ hx ↦ ?_, fun χ ↦ ?_⟩
      · obtain ⟨q₁, rfl⟩ := Multiplicative.ofAdd.surjective x₁
        obtain ⟨q₂, rfl⟩ := Multiplicative.ofAdd.surjective x₂
        obtain ⟨k₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
        obtain ⟨k₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
        congr 1; rw [Submodule.Quotient.eq', ← latticeChar_eq_one_iff_mem_dual]
        have hx' : latticeChar Γ k₁ = latticeChar Γ k₂ := hx
        rw [latticeChar_add, latticeChar_neg, hx', inv_mul_cancel]
      · have hfree : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
        have hfin : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
        let bℤ := Module.Free.chooseBasis ℤ Γ
        let bℝ : Module.Basis (Module.Free.ChooseBasisIndex ℤ Γ) ℝ ℂ := bℤ.ofZLatticeBasis ℝ Γ
        let bDual := LinearMap.BilinForm.dualBasis (innerₗ ℂ) TauCeti.nondegenerate_inner bℝ
        let θ := fun i ↦ Complex.arg (χ (Multiplicative.ofAdd (bℤ i)) : ℂ) / (2 * Real.pi)
        let k : ℂ := ∑ i, θ i • bDual i
        refine ⟨Multiplicative.ofAdd (Submodule.Quotient.mk k), DFunLike.ext _ _ fun g ↦ ?_⟩
        obtain ⟨γ, rfl⟩ := Multiplicative.ofAdd.surjective g
        have hγ_eq : γ = ∑ i, bℤ.repr γ i • bℤ i := (bℤ.sum_repr γ).symm
        have hlhs : latticeChar Γ k (Multiplicative.ofAdd γ) =
            ∏ i, (latticeChar Γ k (Multiplicative.ofAdd (bℤ i))) ^ (bℤ.repr γ i) := by
          conv_lhs => rw [hγ_eq]; simp only [ofAdd_sum, map_prod, ofAdd_zsmul, map_zpow]
        have hrhs : χ (Multiplicative.ofAdd γ) =
            ∏ i, (χ (Multiplicative.ofAdd (bℤ i))) ^ (bℤ.repr γ i) := by
          conv_lhs => rw [hγ_eq]; simp only [ofAdd_sum, map_prod, ofAdd_zsmul, map_zpow]
        change latticeChar Γ k (Multiplicative.ofAdd γ) = χ (Multiplicative.ofAdd γ)
        rw [hlhs, hrhs]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 1; rw [latticeChar_apply]
        have hinner : ⟪k, (bℤ i : ℂ)⟫ = θ i := by
          rw [(bℤ.ofZLatticeBasis_apply ℝ Γ i).symm, ← innerₗ_apply_apply]
          calc innerₗ ℂ k (bℝ i)
            _ = ∑ j, θ j * innerₗ ℂ (bDual j) (bℝ i) := by
                simp only [k, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
                  smul_eq_mul]
            _ = ∑ j, θ j * (if i = j then 1 else 0) := Finset.sum_congr rfl fun j _ ↦ by
                rw [LinearMap.BilinForm.apply_dualBasis_left TauCeti.nondegenerate_inner bℝ]
            _ = θ i := by simp
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        have hmul : 2 * Real.pi * θ i = Complex.arg (χ (Multiplicative.ofAdd (bℤ i)) : ℂ) := by
          simp only [θ]; field_simp
        rw [hinner, hmul, Circle.exp_arg])

/-- Pointwise evaluation of `Complex.latticeCharEquiv` on `Submodule.Quotient.mk k`. -/
@[simp, grind =]
theorem latticeCharEquiv_apply (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (k : ℂ) :
    latticeCharEquiv Γ (Multiplicative.ofAdd (Submodule.Quotient.mk k)) = latticeChar Γ k :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Pointwise evaluation of `Complex.latticeCharEquiv` on `QuotientAddGroup.mk k`. -/
@[simp, grind =]
theorem latticeCharEquiv_quotientAddGroupMk (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (k : ℂ) :
    latticeCharEquiv Γ (Multiplicative.ofAdd (QuotientAddGroup.mk k)) = latticeChar Γ k :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- Inverse evaluation of `Complex.latticeCharEquiv` on `Complex.latticeChar Γ k`. -/
@[simp, grind =]
theorem latticeCharEquiv_symm_latticeChar (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (k : ℂ) :
    (latticeCharEquiv Γ).symm (latticeChar Γ k) = Multiplicative.ofAdd (Submodule.Quotient.mk k) :=
  (latticeCharEquiv Γ).symm_apply_eq.mpr (latticeCharEquiv_apply Γ k).symm

end Complex

namespace MonoidHom

/-! ### Polar decomposition and abelianization of complex characters -/

/-- Polar decomposition `(Γ →* ℂˣ) ≃* (Γ →* Circle) × (Γ →* {r : ℝ // 0 < r})` for any group `Γ`. -/
noncomputable def complexUnitsPolarEquiv (Γ : Type*) [Group Γ] :
    (Γ →* ℂˣ) ≃* (Γ →* Circle) × (Γ →* {r : ℝ // 0 < r}) where
  toFun χ :=
    ((show Γ →* Circle from
      { toFun g := ⟨((χ g : ℂˣ) : ℂ) / (‖((χ g : ℂˣ) : ℂ)‖ : ℂ), by
          simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk]
          rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (χ g).ne_zero)]⟩
        map_one' := Circle.ext (by simp)
        map_mul' g₁ g₂ := Circle.ext (by
          change (((χ (g₁ * g₂) : ℂˣ) : ℂ) / (‖((χ (g₁ * g₂) : ℂˣ) : ℂ)‖ : ℂ)) =
            (((χ g₁ : ℂˣ) : ℂ) / (‖((χ g₁ : ℂˣ) : ℂ)‖ : ℂ)) *
              (((χ g₂ : ℂˣ) : ℂ) / (‖((χ g₂ : ℂˣ) : ℂ)‖ : ℂ))
          simp only [map_mul, Units.val_mul, norm_mul, Complex.ofReal_mul]; ring) }),
     (show Γ →* {r : ℝ // 0 < r} from
      { toFun g := ⟨‖((χ g : ℂˣ) : ℂ)‖, norm_pos_iff.mpr (χ g).ne_zero⟩
        map_one' := Subtype.ext (by simp)
        map_mul' _ _ := Subtype.ext (by simp) }))
  invFun p :=
    { toFun g := Units.mk0 ((p.1 g : ℂ) * ((p.2 g : ℝ) : ℂ))
        (mul_ne_zero (p.1 g).coe_ne_zero (Complex.ofReal_ne_zero.mpr (p.2 g).2.ne'))
      map_one' := by ext; simp
      map_mul' _ _ := by
        ext; simp only [Units.val_mk0, Units.val_mul, map_mul, Circle.coe_mul, Positive.val_mul,
          Complex.ofReal_mul]; ring }
  left_inv χ := DFunLike.ext _ _ fun g ↦ Units.ext <| by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
    exact div_mul_cancel₀ ((χ g : ℂˣ) : ℂ)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (χ g).ne_zero))
  right_inv := fun ⟨χ₁, χ₂⟩ ↦ Prod.ext
    (DFunLike.ext _ _ fun g ↦ Circle.ext <| by
      have hnorm : ‖(χ₁ g : ℂ) * ((χ₂ g : ℝ) : ℂ)‖ = (χ₂ g : ℝ) := by
        rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg (χ₂ g).2.le]
      change ((χ₁ g : ℂ) * ((χ₂ g : ℝ) : ℂ)) / (‖(χ₁ g : ℂ) * ((χ₂ g : ℝ) : ℂ)‖ : ℂ) = (χ₁ g : ℂ)
      rw [hnorm]; exact mul_div_cancel_right₀ (χ₁ g : ℂ) (Complex.ofReal_ne_zero.mpr (χ₂ g).2.ne'))
    (DFunLike.ext _ _ fun g ↦ Subtype.ext <| by
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, norm_mul, Circle.norm_coe,
        one_mul, Complex.norm_real, Real.norm_of_nonneg (χ₂ g).2.le])
  map_mul' χ₁ χ₂ := Prod.ext
    (DFunLike.ext _ _ fun g ↦ Circle.ext <| by
      change (((((χ₁ * χ₂) g : ℂˣ) : ℂ) / (‖(((χ₁ * χ₂) g : ℂˣ) : ℂ)‖ : ℂ))) =
        (((χ₁ g : ℂˣ) : ℂ) / (‖((χ₁ g : ℂˣ) : ℂ)‖ : ℂ)) *
          (((χ₂ g : ℂˣ) : ℂ) / (‖((χ₂ g : ℂˣ) : ℂ)‖ : ℂ))
      simp only [MonoidHom.mul_apply, Units.val_mul, norm_mul, Complex.ofReal_mul]; ring)
    (DFunLike.ext _ _ fun g ↦ Subtype.ext <| by
      change ‖(((χ₁ * χ₂) g : ℂˣ) : ℂ)‖ = ‖((χ₁ g : ℂˣ) : ℂ)‖ * ‖((χ₂ g : ℂˣ) : ℂ)‖
      simp only [MonoidHom.mul_apply, Units.val_mul, norm_mul])

/-- Forward evaluation of `MonoidHom.complexUnitsPolarEquiv` on the phase component. -/
@[simp, grind =]
theorem complexUnitsPolarEquiv_apply_fst {Γ : Type*} [Group Γ] (χ : Γ →* ℂˣ) (g : Γ) :
    ((complexUnitsPolarEquiv Γ χ).1 g : ℂ) = ((χ g : ℂˣ) : ℂ) / (‖((χ g : ℂˣ) : ℂ)‖ : ℂ) := rfl

/-- Forward evaluation of `MonoidHom.complexUnitsPolarEquiv` on the positive radial component. -/
@[simp, grind =]
theorem complexUnitsPolarEquiv_apply_snd {Γ : Type*} [Group Γ] (χ : Γ →* ℂˣ) (g : Γ) :
    ((complexUnitsPolarEquiv Γ χ).2 g : ℝ) = ‖((χ g : ℂˣ) : ℂ)‖ := rfl

/-- Inverse evaluation of `MonoidHom.complexUnitsPolarEquiv`. -/
@[simp, grind =]
theorem complexUnitsPolarEquiv_symm_apply {Γ : Type*} [Group Γ]
    (p : (Γ →* Circle) × (Γ →* {r : ℝ // 0 < r})) (g : Γ) :
    (((complexUnitsPolarEquiv Γ).symm p g : ℂˣ) : ℂ) = (p.1 g : ℂ) * ((p.2 g : ℝ) : ℂ) := rfl

/-- Multiplicative isomorphism `(Γ →* Circle) ≃* (Abelianization Γ →* Circle)` for any group `Γ`. -/
noncomputable def abelianizationCircleEquiv (Γ : Type*) [Group Γ] :
    (Γ →* Circle) ≃* (Group.Abelianization Γ →* Circle) where
  toEquiv := Group.Abelianization.lift
  map_mul' _ _ := DFunLike.ext _ _ fun x ↦ QuotientGroup.induction_on x fun _ ↦ rfl

/-- Forward evaluation of `MonoidHom.abelianizationCircleEquiv` on `Abelianization.of g`. -/
@[simp, grind =]
theorem abelianizationCircleEquiv_apply {Γ : Type*} [Group Γ] (χ : Γ →* Circle) (g : Γ) :
    abelianizationCircleEquiv Γ χ (Group.Abelianization.of g) = χ g := rfl

/-- Inverse evaluation of `MonoidHom.abelianizationCircleEquiv`. -/
@[simp, grind =]
theorem abelianizationCircleEquiv_symm_apply {Γ : Type*} [Group Γ]
    (ψ : Group.Abelianization Γ →* Circle) :
    (abelianizationCircleEquiv Γ).symm ψ = ψ.comp Group.Abelianization.of := rfl

end MonoidHom

namespace LinearMap

/-! ### Nonabelian Bloch multiplets, Schur dichotomy, and finite-group Bloch eigenbases -/

section BlochMultiplet

variable {Γ H : Type*} [Group Γ] [AddCommGroup H] [Module ℂ H] {n : ℕ}

/-- An `n`-tuple `ψ : Fin n → H` is a *Bloch multiplet* for `T : Γ →* (H →ₗ[ℂ] H)` and
`ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ` if `T γ` acts on linear combinations via `(ρ γ).mulVec`. -/
def IsBlochMultiplet (T : Γ →* (H →ₗ[ℂ] H)) (ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ)
    (ψ : Fin n → H) : Prop :=
  ∀ (γ : Γ) (v : Fin n → ℂ),
    T γ (∑ i, v i • ψ i) = ∑ i, (((ρ γ : Matrix (Fin n) (Fin n) ℂ).mulVec v) i) • ψ i

/-- Definitional expansion of `LinearMap.IsBlochMultiplet`. -/
theorem isBlochMultiplet_def (T : Γ →* (H →ₗ[ℂ] H)) (ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ)
    (ψ : Fin n → H) :
    IsBlochMultiplet T ρ ψ ↔ ∀ (γ : Γ) (v : Fin n → ℂ),
      T γ (∑ i, v i • ψ i) = ∑ i, (((ρ γ : Matrix (Fin n) (Fin n) ℂ).mulVec v) i) • ψ i := Iff.rfl

/-- Basis-element characterization of `LinearMap.IsBlochMultiplet`. -/
theorem isBlochMultiplet_iff_basis {T : Γ →* (H →ₗ[ℂ] H)}
    {ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ} {ψ : Fin n → H} :
    IsBlochMultiplet T ρ ψ ↔
      ∀ (γ : Γ) (j : Fin n), T γ (ψ j) = ∑ i, (ρ γ : Matrix (Fin n) (Fin n) ℂ) i j • ψ i := by
  refine ⟨fun h γ j ↦ by simpa [Matrix.mulVec_single, mul_one] using h γ (Pi.single j 1),
    fun h γ v ↦ ?_⟩
  calc T γ (∑ j, v j • ψ j)
    _ = ∑ j, v j • ∑ i, (ρ γ : Matrix (Fin n) (Fin n) ℂ) i j • ψ i := by
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, h γ j]
    _ = ∑ j, ∑ i, (v j * (ρ γ : Matrix (Fin n) (Fin n) ℂ) i j) • ψ i :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
    _ = ∑ i, ∑ j, ((ρ γ : Matrix (Fin n) (Fin n) ℂ) i j * v j) • ψ i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
    _ = ∑ i, (((ρ γ : Matrix (Fin n) (Fin n) ℂ).mulVec v) i) • ψ i :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_smul, Matrix.mulVec, dotProduct]

/-- The `ρ`-isotypic Bloch subspace of `H`, defined as the supremum of spans of all Bloch
multiplets `ψ : Fin n → H`. -/
def blochSubspace (T : Γ →* (H →ₗ[ℂ] H)) (ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ) : Submodule ℂ H :=
  sSup {S | ∃ ψ : Fin n → H, IsBlochMultiplet T ρ ψ ∧ S = Submodule.span ℂ (Set.range ψ)}

/-- Definitional formula for `LinearMap.blochSubspace`. -/
theorem blochSubspace_def (T : Γ →* (H →ₗ[ℂ] H)) (ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ) :
    blochSubspace T ρ =
      sSup {S | ∃ ψ : Fin n → H, IsBlochMultiplet T ρ ψ ∧ S = Submodule.span ℂ (Set.range ψ)} := rfl

/-- Every component `ψ i` of a Bloch multiplet `ψ` belongs to `LinearMap.blochSubspace T ρ`. -/
theorem mem_blochSubspace_of_isBlochMultiplet {T : Γ →* (H →ₗ[ℂ] H)}
    {ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ} {ψ : Fin n → H}
    (hψ : IsBlochMultiplet T ρ ψ) (i : Fin n) : ψ i ∈ blochSubspace T ρ := by
  have hle : Submodule.span ℂ (Set.range ψ) ≤ blochSubspace T ρ := le_sSup ⟨ψ, hψ, rfl⟩
  exact hle (Submodule.subset_span ⟨i, rfl⟩)

/-- Every operator `H_op : H →ₗ[ℂ] H` commuting with `T` maps Bloch multiplets to Bloch
multiplets. -/
theorem IsBlochMultiplet.comp_commute {T : Γ →* (H →ₗ[ℂ] H)}
    {ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ} {ψ : Fin n → H} {H_op : H →ₗ[ℂ] H}
    (hcomm : ∀ γ : Γ, H_op ∘ₗ T γ = T γ ∘ₗ H_op) (hψ : IsBlochMultiplet T ρ ψ) :
    IsBlochMultiplet T ρ (H_op ∘ ψ) := by
  rw [isBlochMultiplet_iff_basis] at hψ ⊢; intro γ j
  have hc := LinearMap.congr_fun (hcomm γ) (ψ j)
  simp only [LinearMap.coe_comp, Function.comp_apply] at hc ⊢
  rw [← hc, hψ γ j, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul H_op _ _

/-- Composing a linearly independent family `ψ` with `H_op` of trivial kernel preserves linear
independence. -/
theorem IsBlochMultiplet.linearIndependent_comp_of_ker_eq_bot {ψ : Fin n → H} {H_op : H →ₗ[ℂ] H}
    (hker : LinearMap.ker H_op = ⊥) (hlin : LinearIndependent ℂ ψ) :
    LinearIndependent ℂ (H_op ∘ ψ) := hlin.map' H_op hker

/-- A unitary matrix representation `ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ` is *irreducible* if
`0 < n` and every `ρ`-invariant subspace `W ≤ (Fin n → ℂ)` is `⊥` or `⊤`. -/
def IsIrreducibleUnitaryRep (ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ) : Prop :=
  0 < n ∧ ∀ W : Submodule ℂ (Fin n → ℂ),
    (∀ γ : Γ, ∀ w ∈ W, (ρ γ : Matrix (Fin n) (Fin n) ℂ).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤

/-- Definitional expansion of `LinearMap.IsIrreducibleUnitaryRep`. -/
theorem isIrreducibleUnitaryRep_def (ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ) :
    IsIrreducibleUnitaryRep ρ ↔ 0 < n ∧ ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ γ : Γ, ∀ w ∈ W, (ρ γ : Matrix (Fin n) (Fin n) ℂ).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤ := Iff.rfl

/-- Equivalence characterization of `LinearMap.IsIrreducibleUnitaryRep`. -/
theorem isIrreducibleUnitaryRep_iff {ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ} :
    IsIrreducibleUnitaryRep ρ ↔ 0 < n ∧ ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ γ : Γ, ∀ w ∈ W, (ρ γ : Matrix (Fin n) (Fin n) ℂ).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤ := Iff.rfl

/-- **Irreducible Schur dichotomy**: if `ρ` is irreducible, `H_op` commutes with `T`, and `ψ` is a
Bloch multiplet, then `H_op ∘ ψ` is either linearly independent over `ℂ` or identically zero. -/
theorem IsBlochMultiplet.linearIndependent_or_eq_zero_of_isIrreducible
    {T : Γ →* (H →ₗ[ℂ] H)} {ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ} {ψ : Fin n → H}
    {H_op : H →ₗ[ℂ] H} (hirr : IsIrreducibleUnitaryRep ρ)
    (hcomm : ∀ γ : Γ, H_op ∘ₗ T γ = T γ ∘ₗ H_op) (hψ : IsBlochMultiplet T ρ ψ) :
    LinearIndependent ℂ (H_op ∘ ψ) ∨ ∀ i : Fin n, H_op (ψ i) = 0 := by
  have hcomp : IsBlochMultiplet T ρ (H_op ∘ ψ) := hψ.comp_commute hcomm
  let Φ : (Fin n → ℂ) →ₗ[ℂ] H := Fintype.linearCombination ℂ (H_op ∘ ψ)
  have hΦ : ∀ v : Fin n → ℂ, Φ v = ∑ i, v i • H_op (ψ i) := Fintype.linearCombination_apply ℂ _
  have hinv : ∀ γ : Γ, ∀ v ∈ LinearMap.ker Φ,
      (ρ γ : Matrix (Fin n) (Fin n) ℂ).mulVec v ∈ LinearMap.ker Φ := fun γ v hv ↦ by
    rw [LinearMap.mem_ker, hΦ] at hv ⊢
    simpa only [Function.comp_apply, hv, map_zero] using (hcomp γ v).symm
  rcases hirr.2 (LinearMap.ker Φ) hinv with hbot | htop
  · refine Or.inl (Fintype.linearIndependent_iff.mpr fun v hv ↦ ?_)
    have hmem : v ∈ LinearMap.ker Φ := by rwa [LinearMap.mem_ker, hΦ]
    rw [hbot, Submodule.mem_bot] at hmem; exact congrFun hmem
  · refine Or.inr fun i ↦ ?_
    have hmem : Pi.single i (1 : ℂ) ∈ LinearMap.ker Φ := by rw [htop]; trivial
    rw [LinearMap.mem_ker, hΦ] at hmem; simpa using hmem

/-- **Invariance of the Bloch subspace**: any `H_op` commuting with `T` maps `blochSubspace T ρ`
into itself, without any injectivity assumption on `H_op`. -/
theorem blochSubspace_invariant {T : Γ →* (H →ₗ[ℂ] H)}
    {ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ} {H_op : H →ₗ[ℂ] H}
    (hcomm : ∀ γ : Γ, H_op ∘ₗ T γ = T γ ∘ₗ H_op) :
    Submodule.map H_op (blochSubspace T ρ) ≤ blochSubspace T ρ := by
  rw [Submodule.map_le_iff_le_comap, blochSubspace_def, sSup_le_iff]
  rintro S ⟨ψ, hψ, rfl⟩; rw [← Submodule.map_le_iff_le_comap, Submodule.map_span, ← Set.range_comp]
  exact le_sSup ⟨H_op ∘ ψ, hψ.comp_commute hcomm, rfl⟩

end BlochMultiplet

/-! ### Finite-group abelian unitary Bloch eigenbasis theorem -/

section CharSubspace

open scoped InnerProductSpace

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The `χ`-character subspace `{v ∈ H | ∀ g : G, T g v = (χ g : ℂ) • v}` of
`T : G →* (H →ₗᵢ[ℂ] H)`. -/
def charSubspace (T : G →* (H →ₗᵢ[ℂ] H)) (χ : G →* Circle) : Submodule ℂ H where
  carrier := {v : H | ∀ g : G, T g v = (χ g : ℂ) • v}
  zero_mem' _ := by simp
  add_mem' {u v} hu hv g := by rw [map_add, hu g, hv g, smul_add]
  smul_mem' _ _ hv g := by rw [LinearIsometry.map_smul, hv g, smul_comm]

/-- Definitional carrier equation for `LinearMap.charSubspace`. -/
theorem charSubspace_def (T : G →* (H →ₗᵢ[ℂ] H)) (χ : G →* Circle) :
    (charSubspace T χ : Set H) = {v : H | ∀ g : G, T g v = (χ g : ℂ) • v} := rfl

/-- Membership in `LinearMap.charSubspace T χ` holds iff every `T g` acts as `(χ g : ℂ) • ·`. -/
@[simp, grind =]
theorem mem_charSubspace_iff {T : G →* (H →ₗᵢ[ℂ] H)} {χ : G →* Circle} {v : H} :
    v ∈ charSubspace T χ ↔ ∀ g : G, T g v = (χ g : ℂ) • v := Iff.rfl

/-- Distinct unitary characters of `G` have mutually orthogonal character subspaces. -/
theorem charSubspace_isOrtho {T : G →* (H →ₗᵢ[ℂ] H)} {χ₁ χ₂ : G →* Circle} (hne : χ₁ ≠ χ₂) :
    charSubspace T χ₁ ⟂ charSubspace T χ₂ := by
  rw [Submodule.isOrtho_iff_inner_eq]; intro u hu v hv
  obtain ⟨g, hg⟩ : ∃ g : G, χ₁ g ≠ χ₂ g := by
    by_contra! hall; exact hne (DFunLike.ext _ _ hall)
  have hiso : ⟪T g u, T g v⟫_ℂ = ⟪u, v⟫_ℂ := (T g).inner_map_map u v
  rw [mem_charSubspace_iff.mp hu g, mem_charSubspace_iff.mp hv g,
    inner_smul_left, inner_smul_right, ← mul_assoc] at hiso
  have hunit : conj (χ₁ g : ℂ) * (χ₂ g : ℂ) ≠ 1 := fun h1 ↦ hg <| Circle.ext <| calc
    (χ₁ g : ℂ) = (χ₁ g : ℂ) * (conj (χ₁ g : ℂ) * (χ₂ g : ℂ)) := by rw [h1, mul_one]
    _ = ((χ₁ g : ℂ) * conj (χ₁ g : ℂ)) * (χ₂ g : ℂ) := by ring
    _ = (χ₂ g : ℂ) := by
        rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  have hsub : (conj (χ₁ g : ℂ) * (χ₂ g : ℂ) - 1) * ⟪u, v⟫_ℂ = 0 := by linear_combination hiso
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hunit)

/-- Each `charSubspace T χ` is invariant under any `H_op : H →ₗ[ℂ] H` commuting with all `T g`. -/
theorem charSubspace_invariant {T : G →* (H →ₗᵢ[ℂ] H)} {H_op : H →ₗ[ℂ] H}
    (hcomm : ∀ g : G, H_op ∘ₗ (T g).toLinearMap = (T g).toLinearMap ∘ₗ H_op) (χ : G →* Circle) :
    Submodule.map H_op (charSubspace T χ) ≤ charSubspace T χ := by
  rintro _ ⟨v, hv, rfl⟩ g
  have hc := LinearMap.congr_fun (hcomm g) v
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearIsometry.coe_toLinearMap] at hc
  rw [← hc, mem_charSubspace_iff.mp hv g, map_smul]

end CharSubspace

section FiniteAbelianBloch

open scoped InnerProductSpace

private noncomputable def circleHomEquivAddChar (G : Type*) [CommGroup G] [Finite G] :
    (G →* Circle) ≃ AddChar (Additive G) ℂ := by
  have : Finite (Additive G) := Finite.of_equiv G Additive.ofMul
  exact
    { toFun χ := AddChar.circleEquivComplex
        { toFun a := χ (Additive.toMul a), map_zero_eq_one' := χ.map_one,
          map_add_eq_mul' a b := χ.map_mul (Additive.toMul a) (Additive.toMul b) }
      invFun ψ :=
        { toFun g := (AddChar.circleEquivComplex.symm ψ) (Additive.ofMul g)
          map_one' := (AddChar.circleEquivComplex.symm ψ).map_zero_eq_one
          map_mul' _ _ := (AddChar.circleEquivComplex.symm ψ).map_add_eq_mul _ _ }
      left_inv χ := DFunLike.ext _ _ fun g ↦ congrArg (fun φ ↦ φ (Additive.ofMul g))
        (AddChar.circleEquivComplex.symm_apply_apply
          { toFun a := χ (Additive.toMul a), map_zero_eq_one' := χ.map_one,
            map_add_eq_mul' a b := χ.map_mul (Additive.toMul a) (Additive.toMul b) })
      right_inv ψ := DFunLike.ext _ _ fun a ↦
        congrArg (fun φ ↦ φ a) (AddChar.circleEquivComplex.apply_symm_apply ψ) }

variable {G H : Type*} [CommGroup G] [Finite G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For a finite commutative group `G` and unitary action `T`, the character subspaces span `⊤`. -/
theorem iSup_charSubspace_eq_top (T : G →* (H →ₗᵢ[ℂ] H)) :
    ⨆ χ : G →* Circle, charSubspace T χ = ⊤ := by
  classical
  cases nonempty_fintype G
  have hfinAdd : Finite (Additive G) := Finite.of_equiv G Additive.ofMul
  let _ : Fintype (Additive G) := Fintype.ofEquiv G Additive.ofMul
  let _ : Fintype (G →* Circle) := Fintype.ofEquiv _ (circleHomEquivAddChar G).symm
  rw [eq_top_iff]; intro v _
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let P : (G →* Circle) → H := fun χ ↦
    ((Fintype.card G : ℂ)⁻¹) • ∑ h : G, (Circle.coeHom (χ h⁻¹)) • T h v
  have hP_mem : ∀ χ : G →* Circle, P χ ∈ charSubspace T χ := fun χ g ↦ by
    change T g (P χ) = (Circle.coeHom (χ g)) • P χ
    simp only [P, LinearIsometry.map_smul, map_sum]
    rw [smul_comm (Circle.coeHom (χ g)) ((Fintype.card G : ℂ)⁻¹)]; congr 1; rw [Finset.smul_sum]
    refine Fintype.sum_bijective (fun h ↦ g * h) (Group.mulLeft_bijective g) _ _ fun h ↦ ?_
    have hmul : T g (T h v) = T (g * h) v := by rw [map_mul]; rfl
    have hsc : Circle.coeHom (χ h⁻¹) = Circle.coeHom (χ g) * Circle.coeHom (χ (g * h)⁻¹) := by
      rw [← map_mul, ← map_mul, mul_inv_rev, ← mul_assoc, mul_comm g h⁻¹, mul_assoc,
        mul_inv_cancel, mul_one]
    rw [hmul, smul_smul, ← hsc]
  have hsum : ∑ χ : G →* Circle, P χ = v := by
    simp only [P, ← Finset.smul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ h : G, (∑ χ : G →* Circle, (Circle.coeHom (χ h⁻¹)) • T h v) =
        if h = 1 then (Fintype.card G : ℂ) • T h v else 0 := fun h ↦ by
      rw [← Finset.sum_smul]
      have heq : (∑ χ : G →* Circle, Circle.coeHom (χ h⁻¹)) =
          ∑ ψ : AddChar (Additive G) ℂ, ψ (Additive.ofMul h⁻¹) :=
        Fintype.sum_equiv (circleHomEquivAddChar G) _ _ fun _ ↦ rfl
      have hcard_add : Fintype.card (Additive G) = Fintype.card G :=
        Fintype.card_congr Additive.ofMul.symm
      rw [heq, AddChar.sum_apply_eq_ite]; by_cases hh : h = 1 <;> simp [hh, hcard_add]
    have hid : T 1 v = v := by rw [map_one]; rfl
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hid,
      smul_smul, inv_mul_cancel₀ hcard, one_smul]
  rw [← hsum]; exact sum_mem fun χ _ ↦ Submodule.mem_iSup_of_mem χ (hP_mem χ)

/-- **Simultaneous Bloch eigenbasis theorem**: on a finite-dimensional complex inner product space
`H`, a symmetric operator `H_op` commuting with a unitary action `T` of a finite commutative group
`G` admits an orthonormal basis of simultaneous eigenvectors of `H_op` and all `T g`. -/
theorem exists_orthonormalBasis_bloch_eigenvectors [FiniteDimensional ℂ H]
    (T : G →* (H →ₗᵢ[ℂ] H)) {H_op : H →ₗ[ℂ] H} (hSymm : H_op.IsSymmetric)
    (hcomm : ∀ g : G, H_op ∘ₗ (T g).toLinearMap = (T g).toLinearMap ∘ₗ H_op) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (ev : Fin (Module.finrank ℂ H) → ℝ) (χ : Fin (Module.finrank ℂ H) → (G →* Circle)),
      (∀ i, H_op (b i) = (ev i : ℂ) • b i) ∧ (∀ i g, T g (b i) = (χ i g : ℂ) • b i) := by
  classical
  have hfinAdd : Finite (Additive G) := Finite.of_equiv G Additive.ofMul
  let _ : Fintype (G →* Circle) := Fintype.ofEquiv _ (circleHomEquivAddChar G).symm
  let V : (G →* Circle) → Submodule ℂ H := charSubspace T
  have horth : OrthogonalFamily ℂ (fun χ ↦ V χ) (fun χ ↦ (V χ).subtypeₗᵢ) :=
    fun _ _ hne u w ↦ Submodule.isOrtho_iff_inner_eq.mp (charSubspace_isOrtho hne) u.1 u.2 w.1 w.2
  have hisInt : DirectSum.IsInternal V :=
    horth.isInternal_iff.mpr ((Submodule.orthogonal_eq_bot_iff).mpr (iSup_charSubspace_eq_top T))
  have hinv : ∀ χ : G →* Circle, ∀ v ∈ V χ, H_op v ∈ V χ := fun χ v hv ↦
    charSubspace_invariant hcomm χ ⟨v, hv, rfl⟩
  let bχ := fun χ ↦ (hSymm.restrict_invariant (hinv χ)).eigenvectorBasis rfl
  let evχ := fun χ ↦ (hSymm.restrict_invariant (hinv χ)).eigenvalues rfl
  let bSigma := hisInt.collectedOrthonormalBasis horth bχ
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bSigma.toBasis).symm
  refine ⟨bSigma.reindex e, fun i ↦ evχ (e.symm i).1 (e.symm i).2, fun i ↦ (e.symm i).1,
    fun i ↦ ?_, fun i g ↦ ?_⟩
  · simp only [bSigma, OrthonormalBasis.reindex_apply]
    rw [show hisInt.collectedOrthonormalBasis horth bχ (e.symm i) =
      (bχ (e.symm i).1 (e.symm i).2 : H) by simp [DirectSum.IsInternal.collectedOrthonormalBasis]]
    exact congrArg Subtype.val
      ((hSymm.restrict_invariant (hinv (e.symm i).1)).apply_eigenvectorBasis rfl (e.symm i).2)
  · simp only [bSigma, OrthonormalBasis.reindex_apply]
    exact mem_charSubspace_iff.mp (hisInt.collectedOrthonormalBasis_mem horth bχ (e.symm i)) g

end FiniteAbelianBloch

end LinearMap

namespace Complex

/-! ### Non-square-integrability of nonzero unitary Bloch functions on `ℂ` -/

/-- Any `L²(ℂ)` function quasiperiodic with respect to a full discrete lattice `Γ ⊆ ℂ` and a
unitary character `χ : Multiplicative Γ →* Circle` vanishes almost everywhere on `ℂ`. -/
theorem ae_eq_zero_of_memLp_two_of_quasiperiodic
    {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {χ : Multiplicative Γ →* Circle} {ψ : ℂ → ℂ}
    (hq : ∀ (γ : Γ) (z : ℂ), ψ (z + (γ : ℂ)) = (χ (Multiplicative.ofAdd γ) : ℂ) * ψ z)
    (hψ : MeasureTheory.MemLp ψ 2 MeasureTheory.volume) :
    ψ =ᵐ[MeasureTheory.volume] 0 := by
  classical
  have hfree : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
  have hfin : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
  let bℤ := Module.Free.chooseBasis ℤ Γ
  let s : Set ℂ := ZSpan.fundamentalDomain (bℤ.ofZLatticeBasis ℝ Γ)
  have hfd : MeasureTheory.IsAddFundamentalDomain Γ s MeasureTheory.volume :=
    ZLattice.isAddFundamentalDomain bℤ MeasureTheory.volume
  have hvadd : MeasureTheory.VAddInvariantMeasure Γ ℂ MeasureTheory.volume :=
    ⟨fun c t _ ↦ MeasureTheory.measure_preimage_add MeasureTheory.volume (c : ℂ) t⟩
  have hrank : Module.finrank ℤ Γ = 2 := by
    rw [ZLattice.rank ℝ Γ, Module.finrank_eq_card_basis Complex.basisOneI]; simp
  obtain ⟨i₀⟩ : Nonempty (Module.Free.ChooseBasisIndex ℤ Γ) := by
    apply Fintype.card_pos_iff.mp; rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]; omega
  have hinf : Infinite Γ := Infinite.of_injective (fun n : ℤ ↦ n • bℤ i₀) fun _ _ hmn ↦ by
    simpa [map_zsmul] using congrArg (fun x : Γ ↦ bℤ.repr x i₀) hmn
  have hper : ∀ (γ : Γ) (z : ℂ), ‖ψ (γ +ᵥ z)‖ₑ ^ (2 : ℝ) = ‖ψ z‖ₑ ^ (2 : ℝ) := fun γ z ↦ by
    have hnorm : ‖ψ (γ +ᵥ z)‖ = ‖ψ z‖ := by
      rw [show γ +ᵥ z = z + (γ : ℂ) from add_comm (γ : ℂ) z, hq γ z, norm_mul, Circle.norm_coe,
        one_mul]
    rw [← ofReal_norm, ← ofReal_norm, hnorm]
  have hp0 : (2 : ENNReal) ≠ 0 := by norm_num
  have hptop : (2 : ENNReal) ≠ ⊤ := by norm_num
  have hlint_lt : ∫⁻ z, ‖ψ z‖ₑ ^ (2 : ℝ) ∂MeasureTheory.volume < ⊤ := by
    simpa using (MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hptop
      hψ.aestronglyMeasurable).mp hψ.eLpNorm_lt_top
  have htsum : ∫⁻ z, ‖ψ z‖ₑ ^ (2 : ℝ) ∂MeasureTheory.volume =
      ∑' _ : Γ, ∫⁻ z in s, ‖ψ z‖ₑ ^ (2 : ℝ) ∂MeasureTheory.volume := by
    rw [hfd.lintegral_eq_tsum'' (fun z ↦ ‖ψ z‖ₑ ^ (2 : ℝ))]
    exact tsum_congr fun γ ↦ by simp_rw [hper γ]
  have hcell_zero : ∫⁻ z in s, ‖ψ z‖ₑ ^ (2 : ℝ) ∂MeasureTheory.volume = 0 := by
    by_contra hc
    rw [htsum, ENNReal.tsum_const_eq_top_of_ne_zero (α := Γ) hc] at hlint_lt
    exact lt_irrefl _ hlint_lt
  have heLp_zero : MeasureTheory.eLpNorm ψ 2 MeasureTheory.volume = 0 := by
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hψ.aestronglyMeasurable,
      show (2 : ENNReal).toReal = 2 by norm_num, htsum, hcell_zero, tsum_zero]
    exact ENNReal.zero_rpow_of_pos (by positivity)
  exact (MeasureTheory.eLpNorm_eq_zero_iff hp0).mp heLp_zero

/-! ### Positive and negative witnesses -/

/-- Positive self-duality witness: the Gaussian lattice `ℤ + ℤ i` is self-dual. -/
@[simp]
theorem dual_latticeOfUHP_I :
    ZLattice.dual (latticeOfUHP UpperHalfPlane.I) = latticeOfUHP UpperHalfPlane.I := by
  rw [dual_latticeOfUHP, latticeOfUHP_def]; simp

/-- The rectangular point `2i` in the upper half-plane, used as a non-self-dual witness. -/
noncomputable def upperHalfPlaneTwoI : UpperHalfPlane := ⟨2 * I, by simp⟩

/-- Definitional formula for `Complex.upperHalfPlaneTwoI`. -/
theorem upperHalfPlaneTwoI_def : upperHalfPlaneTwoI = ⟨2 * I, by simp⟩ := rfl

/-- Complex coercion of `Complex.upperHalfPlaneTwoI`. -/
@[simp, grind =]
theorem coe_upperHalfPlaneTwoI : (upperHalfPlaneTwoI : ℂ) = 2 * I := rfl

/-- Real part of `Complex.upperHalfPlaneTwoI`. -/
@[simp]
theorem re_upperHalfPlaneTwoI : upperHalfPlaneTwoI.re = 0 := by
  simp [← UpperHalfPlane.coe_re]

/-- Imaginary part of `Complex.upperHalfPlaneTwoI`. -/
@[simp]
theorem im_upperHalfPlaneTwoI : upperHalfPlaneTwoI.im = 2 := by
  simp [← UpperHalfPlane.coe_im]

/-- Negative self-duality witness: `ℤ + ℤ(2i)` is strictly distinct from its dual lattice. -/
theorem dual_latticeOfUHP_twoI_ne :
    ZLattice.dual (latticeOfUHP upperHalfPlaneTwoI) ≠ latticeOfUHP upperHalfPlaneTwoI := by
  intro heq
  have hmem : ((1 / 2 : ℝ) : ℂ) * I ∈ ZLattice.dual (latticeOfUHP upperHalfPlaneTwoI) := by
    rw [dual_latticeOfUHP]; apply Submodule.subset_span; simp
  rw [heq, latticeOfUHP_def] at hmem
  have him_even : ∀ z ∈ Submodule.span ℤ {(1 : ℂ), (upperHalfPlaneTwoI : ℂ)},
      ∃ m : ℤ, z.im = 2 * (m : ℝ) := fun z hz ↦ Submodule.span_induction
    (by rintro w (rfl | hw); · exact ⟨0, by simp⟩
        rw [Set.mem_singleton_iff] at hw; subst hw; exact ⟨1, by simp⟩)
    ⟨0, by simp⟩
    (fun _ _ _ _ ⟨mx, hmx⟩ ⟨my, hmy⟩ ↦ ⟨mx + my, by push_cast; simp [add_im, hmx, hmy]; ring⟩)
    (fun n x _ ⟨mx, hmx⟩ ↦ ⟨n * mx, by
      rw [show (n • x).im = (n : ℝ) * x.im by simp [zsmul_eq_mul], hmx]; push_cast; ring⟩) hz
  obtain ⟨m, hm⟩ := him_even (((1 / 2 : ℝ) : ℂ) * I) hmem
  rw [show (((1 / 2 : ℝ) : ℂ) * I).im = 1 / 2 by simp] at hm
  have hint : 4 * m = 1 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
  omega

end Complex

namespace LinearMap

/-! ### Reusable Pauli unitary matrices, two-generator irreducibility, and Bloch witnesses -/

section PauliUnitary

open scoped commutatorElement

/-- Underlying `2 × 2` complex Pauli `Z` matrix `TauCeti.pauli ![0, 0, 1] = diag(1, -1)`. -/
def pauliZMat : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

/-- Definitional formula for `LinearMap.pauliZMat`. -/
theorem pauliZMat_def : pauliZMat = TauCeti.pauli ![0, 0, 1] := rfl

/-- Entrywise evaluation of `LinearMap.pauliZMat`. -/
@[simp, grind =]
theorem pauliZMat_apply (i j : Fin 2) :
    pauliZMat i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliZMat_def, TauCeti.pauli_apply]

/-- `LinearMap.pauliZMat` is an involution: `Z * Z = 1`. -/
@[simp]
theorem pauliZMat_mul_self : pauliZMat * pauliZMat = 1 := by
  rw [pauliZMat_def, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

/-- `LinearMap.pauliZMat` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem pauliZMat_mem_unitaryGroup : pauliZMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, pauliZMat_def, Matrix.star_eq_conjTranspose,
    (TauCeti.isHermitian_pauli ![0, 0, 1]).eq, ← pauliZMat_def, pauliZMat_mul_self]

/-- Underlying `2 × 2` complex Pauli `X` swap matrix
`TauCeti.pauli ![1, 0, 0] = [[0, 1], [1, 0]]`. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- Definitional formula for `LinearMap.pauliXMat`. -/
theorem pauliXMat_def : pauliXMat = TauCeti.pauli ![1, 0, 0] := rfl

/-- Entrywise evaluation of `LinearMap.pauliXMat`. -/
@[simp, grind =]
theorem pauliXMat_apply (i j : Fin 2) : pauliXMat i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [pauliXMat_def, TauCeti.pauli_apply]

/-- `LinearMap.pauliXMat` is an involution: `X * X = 1`. -/
@[simp]
theorem pauliXMat_mul_self : pauliXMat * pauliXMat = 1 := by
  rw [pauliXMat_def, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

/-- `LinearMap.pauliXMat` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem pauliXMat_mem_unitaryGroup : pauliXMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, pauliXMat_def, Matrix.star_eq_conjTranspose,
    (TauCeti.isHermitian_pauli ![1, 0, 0]).eq, ← pauliXMat_def, pauliXMat_mul_self]

/-- Anticommutation `X * Z = -(Z * X)` of `LinearMap.pauliXMat` and `LinearMap.pauliZMat`. -/
theorem pauliXMat_mul_pauliZMat : pauliXMat * pauliZMat = -(pauliZMat * pauliXMat) := by
  have hdot : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 0 := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [pauliXMat_def, pauliZMat_def, TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli,
    hdot, dotProduct_comm ![0, 0, 1], hdot, ← cross_anticomm, map_neg]
  simp

/-- Non-commutativity of `LinearMap.pauliXMat` and `LinearMap.pauliZMat`. -/
theorem pauliXMat_mul_pauliZMat_ne : pauliXMat * pauliZMat ≠ pauliZMat * pauliXMat := by
  intro h
  have hneg : -(pauliZMat * pauliXMat) = pauliZMat * pauliXMat := by
    rwa [← pauliXMat_mul_pauliZMat]
  have h1 := congrArg (fun M ↦ pauliZMat * M * pauliXMat) hneg
  simp only [mul_neg, neg_mul, mul_assoc, pauliXMat_mul_self, mul_one, pauliZMat_mul_self] at h1
  have h00 := congr_fun (congr_fun h1 0) 0
  simp at h00
  norm_num at h00

/-- Pauli `Z` matrix `diag(1, -1)` packaged in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
def pauliZUnitary : Matrix.unitaryGroup (Fin 2) ℂ := ⟨pauliZMat, pauliZMat_mem_unitaryGroup⟩

/-- Definitional formula for `LinearMap.pauliZUnitary`. -/
theorem pauliZUnitary_def : pauliZUnitary = ⟨pauliZMat, pauliZMat_mem_unitaryGroup⟩ := rfl

/-- Underlying matrix of `LinearMap.pauliZUnitary`. -/
@[simp, grind =]
theorem coe_pauliZUnitary : (pauliZUnitary : Matrix (Fin 2) (Fin 2) ℂ) = pauliZMat := rfl

/-- `LinearMap.pauliZUnitary` has order dividing `2` in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
@[simp]
theorem pauliZUnitary_mul_self : pauliZUnitary * pauliZUnitary = 1 :=
  Subtype.ext pauliZMat_mul_self

/-- `LinearMap.pauliZUnitary` is self-inverse in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
@[simp]
theorem pauliZUnitary_inv : pauliZUnitary⁻¹ = pauliZUnitary :=
  inv_eq_of_mul_eq_one_right pauliZUnitary_mul_self

/-- Pauli `X` swap matrix packaged in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
def pauliXUnitary : Matrix.unitaryGroup (Fin 2) ℂ := ⟨pauliXMat, pauliXMat_mem_unitaryGroup⟩

/-- Definitional formula for `LinearMap.pauliXUnitary`. -/
theorem pauliXUnitary_def : pauliXUnitary = ⟨pauliXMat, pauliXMat_mem_unitaryGroup⟩ := rfl

/-- Underlying matrix of `LinearMap.pauliXUnitary`. -/
@[simp, grind =]
theorem coe_pauliXUnitary : (pauliXUnitary : Matrix (Fin 2) (Fin 2) ℂ) = pauliXMat := rfl

/-- `LinearMap.pauliXUnitary` has order dividing `2` in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
@[simp]
theorem pauliXUnitary_mul_self : pauliXUnitary * pauliXUnitary = 1 :=
  Subtype.ext pauliXMat_mul_self

/-- `LinearMap.pauliXUnitary` is self-inverse in `Matrix.unitaryGroup (Fin 2) ℂ`. -/
@[simp]
theorem pauliXUnitary_inv : pauliXUnitary⁻¹ = pauliXUnitary :=
  inv_eq_of_mul_eq_one_right pauliXUnitary_mul_self

/-- Non-commutativity of `LinearMap.pauliXUnitary` and `LinearMap.pauliZUnitary`. -/
theorem pauliXUnitary_mul_pauliZUnitary_ne :
    pauliXUnitary * pauliZUnitary ≠ pauliZUnitary * pauliXUnitary := fun h ↦
  pauliXMat_mul_pauliZMat_ne (congrArg Subtype.val h)

/-- The group commutator `⁅pauliZUnitary, pauliXUnitary⁆` squares to `1` in `U(2)`. -/
@[simp]
theorem commutator_pauliZUnitary_pauliXUnitary_mul_self :
    ⁅pauliZUnitary, pauliXUnitary⁆ * ⁅pauliZUnitary, pauliXUnitary⁆ = 1 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [commutatorElement_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Two-generator Pauli irreducibility criterion**: any two-dimensional unitary representation
`ρ : G →* Matrix.unitaryGroup (Fin 2) ℂ` whose image contains `pauliZUnitary` and `pauliXUnitary`
is irreducible on `Fin 2 → ℂ`. -/
theorem isIrreducibleUnitaryRep_of_pauli {G : Type*} [Group G]
    (ρ : G →* Matrix.unitaryGroup (Fin 2) ℂ) (gZ gX : G)
    (hgZ : ρ gZ = pauliZUnitary) (hgX : ρ gX = pauliXUnitary) :
    IsIrreducibleUnitaryRep ρ := by
  refine ⟨by omega, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · refine Or.inr (eq_top_iff.mpr fun v _ ↦ ?_)
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hZ : pauliZMat.mulVec w ∈ W := by simpa [hgZ] using hW gZ w hwW
    have hX_inv : ∀ u ∈ W, pauliXMat.mulVec u ∈ W := fun u hu ↦ by simpa [hgX] using hW gX u hu
    have hw_ne : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
      by_contra! hall; exact hw0 (funext fun i ↦ by fin_cases i <;> simp [hall])
    have hplus : ![(2 : ℂ) * w 0, 0] ∈ W := by
      suffices w + pauliZMat.mulVec w = ![(2 : ℂ) * w 0, 0] by
        rw [← this]; exact W.add_mem hwW hZ
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct]; ring
      · simp [Matrix.mulVec, dotProduct]
    have hminus : ![(0 : ℂ), (2 : ℂ) * w 1] ∈ W := by
      suffices w - pauliZMat.mulVec w = ![(0 : ℂ), (2 : ℂ) * w 1] by
        rw [← this]; exact W.sub_mem hwW hZ
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct]
      · simp [Matrix.mulVec, dotProduct]; ring
    have he : ![(1 : ℂ), 0] ∈ W ∧ ![(0 : ℂ), 1] ∈ W := by
      rcases hw_ne with hw0_ne | hw1_ne
      · have h2 : (2 : ℂ) * w 0 ≠ 0 := mul_ne_zero two_ne_zero hw0_ne
        have he0 : ![(1 : ℂ), 0] ∈ W := by
          suffices ((2 : ℂ) * w 0)⁻¹ • ![(2 : ℂ) * w 0, 0] = ![(1 : ℂ), 0] by
            rw [← this]; exact W.smul_mem _ hplus
          ext i; fin_cases i
          · exact inv_mul_cancel₀ h2
          · simp
        refine ⟨he0, ?_⟩
        suffices pauliXMat.mulVec ![(1 : ℂ), 0] = ![(0 : ℂ), 1] by
          rw [← this]; exact hX_inv _ he0
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · have h2 : (2 : ℂ) * w 1 ≠ 0 := mul_ne_zero two_ne_zero hw1_ne
        have he1 : ![(0 : ℂ), 1] ∈ W := by
          suffices ((2 : ℂ) * w 1)⁻¹ • ![(0 : ℂ), (2 : ℂ) * w 1] = ![(0 : ℂ), 1] by
            rw [← this]; exact W.smul_mem _ hminus
          ext i; fin_cases i
          · simp
          · exact inv_mul_cancel₀ h2
        refine ⟨?_, he1⟩
        suffices pauliXMat.mulVec ![(0 : ℂ), 1] = ![(1 : ℂ), 0] by
          rw [← this]; exact hX_inv _ he1
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv : v = v 0 • ![(1 : ℂ), 0] + v 1 • ![(0 : ℂ), 1] := by ext i; fin_cases i <;> simp
    rw [hv]; exact W.add_mem (W.smul_mem (v 0) he.1) (W.smul_mem (v 1) he.2)

/-- Two-dimensional unitary representation of `FreeGroup (Fin 2)` generated by Pauli `Z` and `X`. -/
def pauliUnitaryRep : FreeGroup (Fin 2) →* Matrix.unitaryGroup (Fin 2) ℂ :=
  FreeGroup.lift ![pauliZUnitary, pauliXUnitary]

/-- Definitional formula for `LinearMap.pauliUnitaryRep`. -/
theorem pauliUnitaryRep_def :
    pauliUnitaryRep = FreeGroup.lift ![pauliZUnitary, pauliXUnitary] := rfl

/-- Evaluation of `LinearMap.pauliUnitaryRep` on the first free generator `FreeGroup.of 0`. -/
@[simp, grind =]
theorem pauliUnitaryRep_of_zero : pauliUnitaryRep (FreeGroup.of 0) = pauliZUnitary := by
  simp [pauliUnitaryRep_def]

/-- Evaluation of `LinearMap.pauliUnitaryRep` on the second free generator `FreeGroup.of 1`. -/
@[simp, grind =]
theorem pauliUnitaryRep_of_one : pauliUnitaryRep (FreeGroup.of 1) = pauliXUnitary := by
  simp [pauliUnitaryRep_def]

/-- Positive irreducibility witness: `LinearMap.pauliUnitaryRep` is irreducible on `Fin 2 → ℂ`. -/
theorem isIrreducibleUnitaryRep_pauliUnitaryRep : IsIrreducibleUnitaryRep pauliUnitaryRep :=
  isIrreducibleUnitaryRep_of_pauli pauliUnitaryRep (FreeGroup.of 0) (FreeGroup.of 1)
    pauliUnitaryRep_of_zero pauliUnitaryRep_of_one

/-- Negative irreducibility witness: the trivial unitary representation on `Fin 2 → ℂ` is
reducible. -/
theorem not_isIrreducibleUnitaryRep_trivial :
    ¬ IsIrreducibleUnitaryRep (1 : FreeGroup (Fin 2) →* Matrix.unitaryGroup (Fin 2) ℂ) := by
  rw [isIrreducibleUnitaryRep_iff]; rintro ⟨_, hW⟩
  let W : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {![(1 : ℂ), 0]}
  rcases hW W (fun _ _ hw ↦ by simpa using hw) with hbot | htop
  · have hmem : ![(1 : ℂ), 0] ∈ W := Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hmem; exact one_ne_zero (congrFun hmem 0)
  · have hmem : ![(0 : ℂ), 1] ∈ W := by rw [htop]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h01 : (0 : ℂ) = 1 := by simpa using congrFun hc (1 : Fin 2)
    exact zero_ne_one h01

/-- Canonical linear representation `(Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)` induced by `ρ`. -/
def unitaryRepToLin {Γ : Type*} [Group Γ] {n : ℕ}
    (ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ) : Γ →* ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) where
  toFun γ := Matrix.toLin' (ρ γ : Matrix (Fin n) (Fin n) ℂ)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [Matrix.toLin'_mul]

/-- Definitional formula for `LinearMap.unitaryRepToLin`. -/
theorem unitaryRepToLin_def {Γ : Type*} [Group Γ] {n : ℕ}
    (ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ) (γ : Γ) :
    unitaryRepToLin ρ γ = Matrix.toLin' (ρ γ : Matrix (Fin n) (Fin n) ℂ) := rfl

/-- Pointwise evaluation of `LinearMap.unitaryRepToLin`. -/
@[simp, grind =]
theorem unitaryRepToLin_apply {Γ : Type*} [Group Γ] {n : ℕ}
    (ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ) (γ : Γ) (v : Fin n → ℂ) :
    unitaryRepToLin ρ γ v = (ρ γ : Matrix (Fin n) (Fin n) ℂ).mulVec v := rfl

/-- Positive Bloch multiplet witness: the standard basis of `Fin n → ℂ` is a Bloch multiplet for
`(unitaryRepToLin ρ, ρ)`. -/
theorem isBlochMultiplet_stdBasis {Γ : Type*} [Group Γ] {n : ℕ}
    (ρ : Γ →* Matrix.unitaryGroup (Fin n) ℂ) :
    IsBlochMultiplet (unitaryRepToLin ρ) ρ (fun j : Fin n ↦ Pi.single j (1 : ℂ)) := by
  rw [isBlochMultiplet_iff_basis]; intro γ j; ext k; simp [Matrix.mulVec_single, Pi.single_apply]

/-- Negative Bloch multiplet witness: the constant pair `(e₀, e₀)` in `Fin 2 → ℂ` is not a Bloch
multiplet for `LinearMap.pauliUnitaryRep`. -/
theorem not_isBlochMultiplet_const_pauliUnitaryRep :
    ¬ IsBlochMultiplet (unitaryRepToLin pauliUnitaryRep) pauliUnitaryRep
        (fun _ : Fin 2 ↦ ![(1 : ℂ), 0]) := by
  rw [isBlochMultiplet_iff_basis]; intro h
  have h0 := congrFun (h (FreeGroup.of 1) 0) 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0

end PauliUnitary

end LinearMap
