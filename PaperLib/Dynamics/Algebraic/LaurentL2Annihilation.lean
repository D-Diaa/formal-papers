module

public import PaperLib.Dynamics.Algebraic.AlgebraicDCC
public import PaperLib.Dynamics.Algebraic.HaarMixing
public import PaperLib.Dynamics.Algebraic.LaurentPolynomial
public import PaperLib.Topology.Algebra.PontryaginDual.SchefferCohomology

import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Laurent Module Annihilation and $L^2$ Rigidity on Mixing Torus Duals

Harmonic-analytic and Pontryagin-dual tools underpinning Bhattacharya–Ward's affine rigidity
theorem for mixing finite-entropy $\mathbb{Z}^d$-actions on compact connected abelian groups:

1. **Dual Laurent polynomial multiplication**: `PontryaginDual.laurentDualMul`, the left action
   $(f, \chi) \mapsto \prod_{m \in \mathrm{supp}(f)} (m \cdot \chi)^{f_m}$ of
   $R_d = \mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}]$ on `PontryaginDual X` (packaged without
   extra global `Module` instances so downstream files may declare their own).
2. **Finite entropy forces $R_d$-torsion**: if $(X, \mathbb{Z}^d)$ has finite topological entropy,
   every character $\chi \in \widehat{X}$ has a nonzero annihilator $f \in R_d \setminus \{0\}$
   with `laurentDualMul f χ = 1` (else $X$ admits a continuous equivariant surjection onto
   $\mathbb{T}^{\mathbb{Z}^d}$, contradicting finite entropy).
3. **Strong mixing forces trivial character stabilizers**: if $(X, \mathbb{Z}^d)$ is mixing and
   $\psi \in \widehat{X} \setminus \{1\}$, then $\gamma \cdot \psi = \psi$ implies $\gamma = 1$.
4. **Nullity of nonzero Laurent zero-loci**: for $f \in R_d \setminus \{0\}$, the trigonometric
   polynomial $\sum_m f_m e_m$ vanishes only on a `volume`-null subset of $\mathbb{T}^d$.
5. **$\ell^2(\mathbb{Z}^d)$ Laurent convolution annihilation**: any continuous function
   $\varphi \in C(X, \mathbb{C})$ satisfying $\varphi(1) = 0$ and annihilated by a nonzero
   $f \in R_d$ along $\mathbb{Z}^d$-translates under a mixing action is identically zero.

## Main declarations

- `PontryaginDual.laurentDualMul`: explicit $R_d$-action on `PontryaginDual X`.
- `Dynamics.exists_ne_zero_laurentDualMul_eq_one_of_hasFiniteTopologicalEntropy`: finite topological
  entropy implies every character is $R_d$-torsion.
- `Dynamics.eq_one_of_precompSMul_eq_of_isMixing`: strong mixing implies trivial stabilizer in
  $\mathbb{Z}^d$ for nontrivial characters.
- `Dynamics.evalUnitAddTorus`, `Dynamics.volume_evalUnitAddTorus_eq_zero`: trigonometric evaluation
  of $f \in R_d$ on `UnitAddTorus (Fin d)` and `volume`-nullity of its zero locus for $f \ne 0$.
- `Dynamics.eq_zero_of_laurent_annihilated_of_isMixing`: vanishing of Laurent-annihilated continuous
  functions normalized at $1$ under strong mixing.
- Positive and sharpness witnesses `Dynamics.eq_zero_of_laurent_annihilated_shift_circle`,
  `Dynamics.not_eq_one_of_precompSMul_eq_trivial_circle`, and
  `Dynamics.not_eq_zero_of_laurent_annihilated_without_one_vanishing`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology UniformSpace UnitAddTorus
open scoped ComplexConjugate ENNReal Topology Uniformity

namespace PontryaginDual

section LaurentDualMul

variable {d : ℕ} {X : Type*} [CommGroup X] [TopologicalSpace X]
  [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
  [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]

/-- Left action of `LaurentPolynomialZ d` on `PontryaginDual X` given by
`(f, χ) ↦ ∏ m ∈ f.coeff.support, (precompSMul (Multiplicative.ofAdd m) χ) ^ (f.coeff m)`. -/
def laurentDualMul (f : LaurentPolynomialZ d) (χ : PontryaginDual X) : PontryaginDual X :=
  f.coeff.prod fun m c ↦ (precompSMul (Multiplicative.ofAdd m) χ) ^ c

/-- Definitional unfolding lemma for `PontryaginDual.laurentDualMul`. -/
theorem laurentDualMul_def (f : LaurentPolynomialZ d) (χ : PontryaginDual X) :
    laurentDualMul f χ =
      f.coeff.prod fun m c ↦ (precompSMul (Multiplicative.ofAdd m) χ) ^ c := by rfl

@[simp]
theorem laurentDualMul_zero (χ : PontryaginDual X) :
    laurentDualMul (0 : LaurentPolynomialZ d) χ = 1 := by
  simp [laurentDualMul]

@[simp]
theorem laurentDualMul_add (f g : LaurentPolynomialZ d) (χ : PontryaginDual X) :
    laurentDualMul (f + g) χ = laurentDualMul f χ * laurentDualMul g χ := by
  rw [laurentDualMul_def, laurentDualMul_def, laurentDualMul_def, AddMonoidAlgebra.coeff_add]
  exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun _ ↦ zpow_add _)

@[simp]
theorem laurentDualMul_monomialZ (m : Fin d → ℤ) (c : ℤ) (χ : PontryaginDual X) :
    laurentDualMul (LaurentPolynomialZ.monomialZ d m c) χ =
      (precompSMul (Multiplicative.ofAdd m) χ) ^ c := by
  rw [laurentDualMul_def, LaurentPolynomialZ.monomialZ_def, AddMonoidAlgebra.coeff_single,
    Finsupp.prod_single_index (zpow_zero _)]

@[simp]
theorem laurentDualMul_uMonomial (m : Fin d → ℤ) (χ : PontryaginDual X) :
    laurentDualMul (LaurentPolynomialZ.uMonomial d m) χ =
      precompSMul (Multiplicative.ofAdd m) χ := by
  rw [LaurentPolynomialZ.uMonomial_def, laurentDualMul_monomialZ, zpow_one]

@[simp]
theorem laurentDualMul_one (χ : PontryaginDual X) :
    laurentDualMul (1 : LaurentPolynomialZ d) χ = χ := by
  rw [← LaurentPolynomialZ.uMonomial_zero, laurentDualMul_uMonomial, ofAdd_zero, precompSMul_one]

@[simp]
theorem laurentDualMul_map_one (f : LaurentPolynomialZ d) :
    laurentDualMul f (1 : PontryaginDual X) = 1 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add g h ihg ihh => simp [ihg, ihh]
  | single m c =>
    change laurentDualMul (LaurentPolynomialZ.monomialZ d m c) 1 = 1
    rw [laurentDualMul_monomialZ, precompSMul_map_one, one_zpow]

/-- Finite sums in `LaurentPolynomialZ d` act via products under `laurentDualMul`. -/
theorem laurentDualMul_sum {ι : Type*} (s : Finset ι) (g : ι → LaurentPolynomialZ d)
    (χ : PontryaginDual X) :
    laurentDualMul (∑ i ∈ s, g i) χ = ∏ i ∈ s, laurentDualMul (g i) χ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, Finset.prod_insert hi, ih]

/-- Multiplicativity of `laurentDualMul f` in the character argument `χ`. -/
theorem laurentDualMul_mul_right (f : LaurentPolynomialZ d) (χ₁ χ₂ : PontryaginDual X) :
    laurentDualMul f (χ₁ * χ₂) = laurentDualMul f χ₁ * laurentDualMul f χ₂ := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add g h ihg ihh => simp [ihg, ihh, mul_assoc, mul_left_comm]
  | single m c =>
    change laurentDualMul (LaurentPolynomialZ.monomialZ d m c) (χ₁ * χ₂) =
      laurentDualMul (LaurentPolynomialZ.monomialZ d m c) χ₁ *
        laurentDualMul (LaurentPolynomialZ.monomialZ d m c) χ₂
    rw [laurentDualMul_monomialZ, laurentDualMul_monomialZ, laurentDualMul_monomialZ,
      precompSMul_map_mul, mul_zpow]

/-- Left associativity of `laurentDualMul` under Laurent polynomial multiplication. -/
theorem laurentDualMul_mul (f g : LaurentPolynomialZ d) (χ : PontryaginDual X) :
    laurentDualMul (f * g) χ = laurentDualMul f (laurentDualMul g χ) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q ihp ihq => simp [add_mul, ihp, ihq]
  | single m₁ c₁ =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q ihp ihq =>
      simp only [mul_add, laurentDualMul_add, laurentDualMul_mul_right]
      rw [ihp, ihq]
    | single m₂ c₂ =>
      change laurentDualMul
          (LaurentPolynomialZ.monomialZ d m₁ c₁ * LaurentPolynomialZ.monomialZ d m₂ c₂) χ =
        laurentDualMul (LaurentPolynomialZ.monomialZ d m₁ c₁)
          (laurentDualMul (LaurentPolynomialZ.monomialZ d m₂ c₂) χ)
      rw [LaurentPolynomialZ.monomialZ_mul, laurentDualMul_monomialZ, laurentDualMul_monomialZ,
        laurentDualMul_monomialZ]
      have hpow : precompSMul (Multiplicative.ofAdd m₁)
          (precompSMul (Multiplicative.ofAdd m₂) χ ^ c₂) =
          (precompSMul (Multiplicative.ofAdd (m₁ + m₂)) χ) ^ c₂ := by
        rw [← precompSMulHom_apply, map_zpow, precompSMulHom_apply, ofAdd_add,
          precompSMul_mul_group]
      rw [hpow, ← zpow_mul, mul_comm c₂ c₁]

end LaurentDualMul

end PontryaginDual

namespace Dynamics

section FiniteEntropyTorsion

private lemma pontryaginDual_prod_apply {X ι : Type*} [CommGroup X] [TopologicalSpace X]
    (s : Finset ι) (f : ι → PontryaginDual X) (x : X) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    change (f a) x * (∏ i ∈ s, f i) x = _
    rw [ih]

/-- If $(X, \mathbb{Z}^d)$ has finite topological entropy on a compact commutative group $X$ with a
continuous automorphism action, then every continuous character $\chi \in \widehat{X}$ is
annihilated by a nonzero Laurent polynomial $f \in R_d \setminus \{0\}$. -/
theorem exists_ne_zero_laurentDualMul_eq_one_of_hasFiniteTopologicalEntropy
    {d : ℕ} {X : Type*} [CommGroup X] [UniformSpace X] [CompactSpace X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hent : HasFiniteTopologicalEntropy d X) (χ : PontryaginDual X) :
    ∃ f : LaurentPolynomialZ d, f ≠ 0 ∧ PontryaginDual.laurentDualMul f χ = 1 := by
  classical
  by_contra hnone
  push Not at hnone
  let G := Multiplicative (Fin d → ℤ)
  let hCircle : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let ψCircle : X →ₜ* (G → Circle) :=
    { toFun := fun x γ ↦ χ (γ⁻¹ • x)
      map_one' := funext fun γ ↦ by rw [smul_one, _root_.map_one]; rfl
      map_mul' := fun x y ↦ funext fun γ ↦ by rw [smul_mul', _root_.map_mul]; rfl
      continuous_toFun := continuous_pi fun γ ↦ χ.continuous.comp (continuous_const_smul γ⁻¹) }
  have hsurj_circle : Function.Surjective ψCircle := by
    by_contra hns
    let H : Subgroup (G → Circle) := ψCircle.toMonoidHom.range
    have : IsClosed (H : Set (G → Circle)) :=
      (isCompact_range ψCircle.continuous).isClosed
    have ⟨y₀, hy₀⟩ : ∃ y₀ : G → Circle, y₀ ∉ H := by
      by_contra hall
      push Not at hall
      exact hns fun y ↦ hall y
    let _ : T3Space ((G → Circle) ⧸ H) := QuotientGroup.instT3Space H
    let q : (G → Circle) →ₜ* ((G → Circle) ⧸ H) :=
      { toMonoidHom := QuotientGroup.mk' H
        continuous_toFun := QuotientGroup.continuous_mk }
    have hqy₀ : q y₀ ≠ 1 := fun h1 ↦ hy₀ ((QuotientGroup.eq_one_iff y₀).mp h1)
    obtain ⟨ωbar, hωbar⟩ := PontryaginDual.exists_apply_ne_one hqy₀
    let ω : PontryaginDual (G → Circle) := ωbar.comp q
    have hω_ne : ω ≠ 1 := fun h1 ↦ hωbar <| by
      have h := congrArg (fun φ : PontryaginDual (G → Circle) ↦ φ y₀) h1
      change ωbar (q y₀) = 1
      exact h
    have hω_comp : ∀ x : X, ω (ψCircle x) = 1 := fun x ↦ by
      have hmem : ψCircle x ∈ H := ⟨x, rfl⟩
      have hq1 : q (ψCircle x) = 1 := (QuotientGroup.eq_one_iff (ψCircle x)).mpr hmem
      change ωbar (q (ψCircle x)) = 1
      rw [hq1, _root_.map_one]
    obtain ⟨e, he⟩ := PontryaginDual.surjective_piCircleMonomial ω
    have he_ne : e ≠ 0 := fun h0 ↦ hω_ne <| by
      rw [← he, h0, PontryaginDual.piCircleMonomial_zero]
    let f : LaurentPolynomialZ d :=
      ∑ γ ∈ e.support, LaurentPolynomialZ.monomialZ d (Multiplicative.toAdd γ) (e γ)
    have hf_ne : f ≠ 0 := fun hf0 ↦ he_ne <| by
      ext γ₀
      have hval := congrArg (fun p : LaurentPolynomialZ d ↦ p.coeff (Multiplicative.toAdd γ₀)) hf0
      rw [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply] at hval
      simp only [LaurentPolynomialZ.monomialZ_def, AddMonoidAlgebra.coeff_single] at hval
      rw [Finsupp.coe_finsetSum, Finset.sum_apply] at hval
      simp only [Finsupp.single_apply] at hval
      have hsum : (∑ γ ∈ e.support, if Multiplicative.toAdd γ = Multiplicative.toAdd γ₀
          then e γ else 0) = e γ₀ := by
        by_cases hγ₀ : γ₀ ∈ e.support
        · rw [Finset.sum_eq_single γ₀]
          · simp
          · intro γ _ hne
            split_ifs with heq
            · exact absurd (Multiplicative.toAdd.injective heq) hne
            · rfl
          · intro hnot; exact absurd hγ₀ hnot
        · rw [Finsupp.notMem_support_iff.mp hγ₀]
          refine Finset.sum_eq_zero fun γ hγ ↦ ?_
          split_ifs with heq
          · exact absurd (Multiplicative.toAdd.injective heq ▸ hγ) hγ₀
          · rfl
      change e γ₀ = 0
      exact hsum.symm.trans hval
    have hf_one : PontryaginDual.laurentDualMul f χ = 1 := by
      refine PontryaginDual.ext fun x ↦ ?_
      dsimp only [f]
      rw [PontryaginDual.laurentDualMul_sum, pontryaginDual_prod_apply]
      have hprod : (∏ γ ∈ e.support, PontryaginDual.laurentDualMul
          (LaurentPolynomialZ.monomialZ d (Multiplicative.toAdd γ) (e γ)) χ x) =
          ω (ψCircle x) := by
        rw [← he, PontryaginDual.piCircleMonomial_apply, Finsupp.prod]
        refine Finset.prod_congr rfl fun γ _ ↦ ?_
        rw [PontryaginDual.laurentDualMul_monomialZ, ofAdd_toAdd]
        let ev : PontryaginDual X →* Circle :=
          { toFun := fun φ ↦ φ x, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
        change ev (PontryaginDual.precompSMul γ χ ^ e γ) = ψCircle x γ ^ e γ
        rw [map_zpow ev, show ev (PontryaginDual.precompSMul γ χ) = ψCircle x γ by
          change PontryaginDual.precompSMul γ χ x = χ (γ⁻¹ • x)
          rw [PontryaginDual.precompSMul_apply]]
      rw [hprod, hω_comp x]
      rfl
    exact hnone f hf_ne hf_one
  let ψ : X → ShiftSpace G UnitAddCircle := fun x γ ↦ hCircle.symm (ψCircle x γ)
  have hψ_cont : Continuous ψ := continuous_pi fun γ ↦
    hCircle.symm.continuous.comp ((continuous_apply γ).comp ψCircle.continuous)
  have hψ_uc : UniformContinuous ψ := CompactSpace.uniformContinuous_of_continuous hψ_cont
  have hψ_equiv : IsEquivariant G ψ := fun g x ↦ ShiftSpace.ext fun γ ↦ by
    change hCircle.symm (χ (γ⁻¹ • (g • x))) = hCircle.symm (χ ((g⁻¹ * γ)⁻¹ • x))
    rw [mul_inv_rev, inv_inv, mul_smul]
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj_circle (fun γ ↦ hCircle (y γ))
    refine ⟨x, ShiftSpace.ext fun γ ↦ ?_⟩
    have hγ := congrFun hx γ
    change hCircle.symm (ψCircle x γ) = y γ
    rw [hγ, hCircle.symm_apply_apply]
  have hle := zdTopologicalEntropy_le_of_equivariant_surjective hψ_uc hψ_equiv hψ_surj
  rw [zdTopologicalEntropy_shiftSpace_unitAddCircle d] at hle
  exact (top_le_iff.mp hle) |> hent.ne

end FiniteEntropyTorsion

section MixingStabilizer

/-- **Strong mixing implies trivial stabilizer on nontrivial characters**: if $(X, \mathbb{Z}^d)$
is strongly mixing for normalized Haar probability measure and $\chi \in \widehat{X} \setminus
\{1\}$, then any $\gamma \in \mathbb{Z}^d$ fixing $\chi$ must equal $1$. -/
theorem eq_one_of_precompSMul_eq_of_isMixing {d : ℕ} {X : Type*} [CommGroup X]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hmix : IsMixing (Multiplicative (Fin d → ℤ)) X)
    {χ : PontryaginDual X} (hχ : χ ≠ 1) {γ : Multiplicative (Fin d → ℤ)}
    (hfix : PontryaginDual.precompSMul γ χ = χ) : γ = 1 := by
  by_contra hγ1
  have hpow_inj : Function.Injective (fun n : ℕ ↦ γ ^ n) := fun m n hmn ↦ by
    dsimp only at hmn
    wlog hle : m ≤ n generalizing m n
    · exact (this n m hmn.symm (le_of_not_ge hle)).symm
    have hdiff : γ ^ (n - m) = 1 := by
      have : γ ^ m * γ ^ (n - m) = γ ^ m * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hmn]
      exact mul_left_cancel this
    have hv : Multiplicative.toAdd γ ≠ 0 := fun h0 ↦ hγ1 (Multiplicative.toAdd.injective h0)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hki : ((n - m : ℕ) : ℤ) * Multiplicative.toAdd γ i = 0 := by
      have := congrArg (fun g : Multiplicative (Fin d → ℤ) ↦ Multiplicative.toAdd g i) hdiff
      simpa [toAdd_pow] using this
    have hk0 : n - m = 0 := by
      rcases mul_eq_zero.mp hki with hz | hz
      · exact Nat.cast_eq_zero.mp hz
      · exact False.elim (hi hz)
    omega
  have hx₀ : ∃ x₀ : X, χ x₀ ≠ 1 := by
    by_contra hno; push Not at hno
    exact hχ (PontryaginDual.ext hno)
  obtain ⟨x₀, hx₀⟩ := hx₀
  let r : ℝ := ‖(χ x₀ : ℂ) - 1‖ / 2
  have hr_pos : 0 < r := by
    have : (χ x₀ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hx₀ (Circle.ext h)
    exact div_pos (norm_pos_iff.mpr this) two_pos
  let f : X → ℝ := fun x ↦ ‖(χ x : ℂ) - 1‖
  have hf_cont : Continuous f :=
    ((continuous_subtype_val.comp χ.continuous).sub continuous_const).norm
  let A : Set X := {x | f x < r}
  let B : Set X := {x | r < f x}
  have hA_open : IsOpen A := isOpen_lt hf_cont continuous_const
  have hB_open : IsOpen B := isOpen_lt continuous_const hf_cont
  have h1A : (1 : X) ∈ A := by simp [A, f, hr_pos]
  have hx₀B : x₀ ∈ B := by
    have hlt : 0 < ‖(χ x₀ : ℂ) - 1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx₀ (Circle.ext h))
    change r < f x₀
    have hf₀ : f x₀ = ‖(χ x₀ : ℂ) - 1‖ := rfl
    rw [hf₀]
    dsimp only [r]
    linarith
  let μ := haarProbMeasure X
  have hμA_pos : 0 < μ A := hA_open.measure_pos μ ⟨1, h1A⟩
  have hμB_pos : 0 < μ B := hB_open.measure_pos μ ⟨x₀, hx₀B⟩
  have hAB_disj : Disjoint A B :=
    Set.disjoint_left.mpr fun x hxA hxB ↦
      not_lt_of_gt (show f x < r from hxA) (show r < f x from hxB)
  have hsum_le : μ A + μ B ≤ 1 := by
    rw [← measure_union hAB_disj hB_open.measurableSet]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hμA_lt : μ A < 1 := by
    by_contra hge
    have h1 : 1 ≤ μ A := not_lt.mp hge
    have hadd : 1 + μ B ≤ 1 := le_trans (add_le_add_left h1 (μ B)) hsum_le
    have hB0 : μ B = 0 := by
      have : 1 + μ B ≤ 1 + 0 := by simpa using hadd
      exact le_antisymm (WithTop.le_of_add_le_add_left ENNReal.one_ne_top this) zero_le
    exact hμB_pos.ne' hB0
  have hfix_pow : ∀ n : ℕ, PontryaginDual.precompSMul (γ ^ n) χ = χ := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, PontryaginDual.precompSMul_mul_group, hfix, ih]
  have himg_A : ∀ n : ℕ, ((γ ^ n • ·) '' A) = A := fun n ↦ by
    ext x
    simp only [Set.mem_image]
    refine ⟨?_, fun hx ↦ ⟨(γ ^ n)⁻¹ • x, ?_, smul_inv_smul _ _⟩⟩
    · rintro ⟨y, hy, rfl⟩
      have hχeq : χ (γ ^ n • y) = χ y := by
        simpa [PontryaginDual.precompSMul_apply] using
          congrArg (fun ψ : PontryaginDual X ↦ ψ (γ ^ n • y)) (hfix_pow n).symm
      simpa [A, f, hχeq] using hy
    · have hχeq : χ ((γ ^ n)⁻¹ • x) = χ x := by
        simpa [PontryaginDual.precompSMul_apply] using
          congrArg (fun ψ : PontryaginDual X ↦ ψ x) (hfix_pow n)
      simpa [A, f, hχeq] using hx
  have htend := (hmix.2 A A hA_open.measurableSet hA_open.measurableSet).comp
    hpow_inj.tendsto_cofinite
  have hconst : ((fun γ ↦ haarProbMeasure X (A ∩ (γ • ·) '' A)) ∘ fun n : ℕ ↦ γ ^ n) =
      fun _ ↦ μ A := funext fun n ↦ by
    change μ (A ∩ (γ ^ n • ·) '' A) = μ A
    rw [himg_A n, Set.inter_self]
  rw [hconst] at htend
  have heq_mul : μ A = μ A * μ A := tendsto_nhds_unique tendsto_const_nhds htend
  have hne_top : μ A ≠ ⊤ := (hμA_lt.trans_le le_top).ne
  have hx_real_pos : 0 < (μ A).toReal := ENNReal.toReal_pos hμA_pos.ne' hne_top
  have hx_real_lt : (μ A).toReal < 1 := by
    simpa [ENNReal.toReal_one] using (ENNReal.toReal_strict_mono ENNReal.one_ne_top) hμA_lt
  have hx_sq : (μ A).toReal = (μ A).toReal * (μ A).toReal := by
    simpa [ENNReal.toReal_mul] using congrArg ENNReal.toReal heq_mul
  nlinarith

end MixingStabilizer

section TorusNullityAndL2Annihilation

/-- Trigonometric polynomial evaluation of $f \in R_d$ on `UnitAddTorus (Fin d)`. -/
def evalUnitAddTorus {d : ℕ} (f : LaurentPolynomialZ d) (z : UnitAddTorus (Fin d)) : ℂ :=
  ∑ m ∈ f.coeff.support, (f.coeff m : ℂ) * mFourier m z

@[simp]
theorem evalUnitAddTorus_zero {d : ℕ} (z : UnitAddTorus (Fin d)) :
    evalUnitAddTorus (0 : LaurentPolynomialZ d) z = 0 := by
  simp [evalUnitAddTorus]

/-- Rewrites `evalUnitAddTorus f z` as a `Finsupp.sum` over the coefficients of `f`. -/
theorem evalUnitAddTorus_eq_finsupp_sum {d : ℕ} (f : LaurentPolynomialZ d)
    (z : UnitAddTorus (Fin d)) :
    evalUnitAddTorus f z = f.coeff.sum fun m c ↦ (c : ℂ) * mFourier m z := by
  unfold evalUnitAddTorus
  rfl

/-- Additivity of `evalUnitAddTorus` in the Laurent polynomial argument. -/
theorem evalUnitAddTorus_add {d : ℕ} (f g : LaurentPolynomialZ d) (z : UnitAddTorus (Fin d)) :
    evalUnitAddTorus (f + g) z = evalUnitAddTorus f z + evalUnitAddTorus g z := by
  simp only [evalUnitAddTorus_eq_finsupp_sum, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

/-- Evaluation of a scaled Laurent monomial `LaurentPolynomialZ.monomialZ d m c` on
`UnitAddTorus (Fin d)`. -/
theorem evalUnitAddTorus_monomialZ {d : ℕ} (m : Fin d → ℤ) (c : ℤ) (z : UnitAddTorus (Fin d)) :
    evalUnitAddTorus (LaurentPolynomialZ.monomialZ d m c) z = (c : ℂ) * mFourier m z := by
  simp [evalUnitAddTorus_eq_finsupp_sum, LaurentPolynomialZ.monomialZ_def,
    Finsupp.sum_single_index]

/-- Multiplicativity of `evalUnitAddTorus` in the Laurent polynomial argument. -/
theorem evalUnitAddTorus_mul {d : ℕ} (f g : LaurentPolynomialZ d) (z : UnitAddTorus (Fin d)) :
    evalUnitAddTorus (f * g) z = evalUnitAddTorus f z * evalUnitAddTorus g z := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q ihp ihq => simp [add_mul, evalUnitAddTorus_add, ihp, ihq]
  | single m₁ c₁ =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q ihp ihq => simp [mul_add, evalUnitAddTorus_add, ihp, ihq]
    | single m₂ c₂ =>
      change evalUnitAddTorus
          (LaurentPolynomialZ.monomialZ d m₁ c₁ * LaurentPolynomialZ.monomialZ d m₂ c₂) z =
        evalUnitAddTorus (LaurentPolynomialZ.monomialZ d m₁ c₁) z *
          evalUnitAddTorus (LaurentPolynomialZ.monomialZ d m₂ c₂) z
      rw [LaurentPolynomialZ.monomialZ_mul, evalUnitAddTorus_monomialZ,
        evalUnitAddTorus_monomialZ, evalUnitAddTorus_monomialZ, mFourier_add]
      push_cast; ring

/-- Continuity of trigonometric evaluation `evalUnitAddTorus f` on `UnitAddTorus (Fin d)`. -/
theorem continuous_evalUnitAddTorus {d : ℕ} (f : LaurentPolynomialZ d) :
    Continuous (evalUnitAddTorus f) := by
  classical
  have hfun : evalUnitAddTorus f =
      fun z ↦ ∑ m ∈ f.coeff.support, (f.coeff m : ℂ) * mFourier m z := by
    ext z
    unfold evalUnitAddTorus
    rfl
  rw [hfun]
  induction f.coeff.support using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a _ ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_const.mul (mFourier a).continuous).add ih

/-- The zero locus $\{z \in \mathbb{T}^d : f(z) = 0\}$ of a nonzero Laurent polynomial $f \in R_d$
has Haar `volume` zero on `UnitAddTorus (Fin d)`. -/
theorem volume_evalUnitAddTorus_eq_zero {d : ℕ} {f : LaurentPolynomialZ d} (hf : f ≠ 0) :
    volume {z : UnitAddTorus (Fin d) | evalUnitAddTorus f z = 0} = 0 := by
  classical
  have hshift : ∃ k : Fin d → ℤ, ∀ m ∈ f.coeff.support, ∀ i : Fin d, 0 ≤ k i + m i := by
    rcases f.coeff.support.eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, fun m hm _ ↦ absurd (hemp ▸ hm) (Finset.notMem_empty m)⟩
    · refine ⟨fun i ↦ -(f.coeff.support.inf' hne fun m ↦ m i), fun m hm i ↦ ?_⟩
      have hle : f.coeff.support.inf' hne (fun m ↦ m i) ≤ m i := Finset.inf'_le _ hm
      dsimp only
      omega
  obtain ⟨k, hk⟩ := hshift
  let g : LaurentPolynomialZ d := LaurentPolynomialZ.uMonomial d k * f
  have hg_ne : g ≠ 0 := fun h0 ↦ hf <| by
    have h1 := congrArg (LaurentPolynomialZ.uMonomial d (-k) * ·) h0
    simpa [g, ← mul_assoc, LaurentPolynomialZ.uMonomial_neg_mul] using h1
  have hg_supp : ∀ m ∈ g.coeff.support, ∀ i : Fin d, 0 ≤ m i := fun m hm i ↦ by
    have hm_ne : g.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    have hcoeff : g.coeff m = f.coeff (m - k) := by
      dsimp only [g]
      rw [LaurentPolynomialZ.uMonomial_def, LaurentPolynomialZ.monomialZ_def,
        AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp)]
      simp only [one_mul]
      have heq : (f.coeff.sum fun m₂ r₂ ↦ if k + m₂ = m then r₂ else 0) =
          f.coeff.sum fun m₂ r₂ ↦ if m₂ = m - k then r₂ else 0 := by
        refine Finsupp.sum_congr fun m₂ _ ↦ ?_
        by_cases h1 : k + m₂ = m
        · have h2 : m₂ = m - k := eq_sub_of_add_eq' h1
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
        · have h2 : m₂ ≠ m - k := fun h ↦ h1 (by rw [h, add_sub_cancel])
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2)]
      rw [heq, Finsupp.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · exact (Finsupp.notMem_support_iff.mp hmem).symm
    rw [hcoeff] at hm_ne
    have hm' : m - k ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hm_ne
    have := hk (m - k) hm' i
    change 0 ≤ k i + (m i - k i) at this
    omega
  let P : MvPolynomial (Fin d) ℂ :=
    ∑ m ∈ g.coeff.support,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat)
        (g.coeff m : ℂ)
  have hP_ne : P ≠ 0 := by
    obtain ⟨m₀, hm₀⟩ := Finsupp.support_nonempty_iff.mpr
      fun h0 ↦ hg_ne (AddMonoidAlgebra.coeff_eq_zero.mp h0)
    let α₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (m₀ i).toNat
    intro h0
    have hc : P.coeff α₀ = 0 := by rw [h0, AddMonoidAlgebra.coeff_zero]; rfl
    rw [MvPolynomial.coeff_sum] at hc
    simp_rw [MvPolynomial.coeff_monomial] at hc
    rw [Finset.sum_eq_single m₀] at hc
    · simp only [α₀, ↓reduceIte, Int.cast_eq_zero] at hc
      exact Finsupp.mem_support_iff.mp hm₀ hc
    · intro m hm hne
      have hne' : (Finsupp.equivFunOnFinite.symm fun i ↦ (m i).toNat) ≠ α₀ := fun heq ↦ hne <| by
        ext i
        have hi := hg_supp m hm i
        have hi₀ := hg_supp m₀ hm₀ i
        have hval := congrArg (fun u : Fin d →₀ ℕ ↦ u i) heq
        change (m i).toNat = (m₀ i).toNat at hval
        omega
      simp [hne']
    · intro hnot; exact absurd hm₀ hnot
  have hP_eval : ∀ z : UnitAddTorus (Fin d),
      MvPolynomial.toUnitAddTorus (Fin d) P z = evalUnitAddTorus g z := fun z ↦ by
    rw [MvPolynomial.toUnitAddTorus_apply]
    dsimp only [P]
    rw [evalUnitAddTorus_eq_finsupp_sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [MvPolynomial.eval_monomial]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    change (∏ i : Fin d, (fourier 1 (z i)) ^ (m i).toNat) = mFourier m z
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi := hg_supp m hm i
    rw [← zpow_natCast, Int.toNat_of_nonneg hi, fourier_one, fourier_apply,
      AddCircle.toCircle_zsmul, Circle.coe_zpow]
  have hset : {z : UnitAddTorus (Fin d) | evalUnitAddTorus f z = 0} =
      {z : UnitAddTorus (Fin d) | MvPolynomial.toUnitAddTorus (Fin d) P z = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, hP_eval z]
    have hg_eval : evalUnitAddTorus g z = mFourier k z * evalUnitAddTorus f z := by
      dsimp only [g]
      rw [evalUnitAddTorus_mul, LaurentPolynomialZ.uMonomial_def, evalUnitAddTorus_monomialZ,
        Int.cast_one, one_mul]
    have hmf_ne : mFourier k z ≠ 0 := by
      change (∏ i : Fin d, fourier (k i) (z i)) ≠ 0
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
        rw [fourier_apply]
        exact Circle.coe_ne_zero _
    rw [hg_eval, mul_eq_zero, or_iff_right hmf_ne]
  rw [hset]
  exact MvPolynomial.volume_setOfPred_toUnitAddTorus_eq_zero hP_ne

private lemma isProbabilityMeasure_torusVol {d : Type*} [Fintype d] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  infer_instance

private def lpCastVol {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private lemma mFourierCoeff_lpCastVol {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (k : d → ℤ) :
    mFourierCoeff (lpCastVol h f) k = mFourierCoeff f k := by
  subst h; rfl

private def torusMFourierRepr {d : Type*} [Fintype d] :
    Lp ℂ 2 (volume : Measure (UnitAddTorus d)) ≃ₗᵢ[ℂ] lp (fun _ : d → ℤ ↦ ℂ) 2 :=
  (lpCastVol (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := d))).trans mFourierBasis.repr

private lemma torusMFourierRepr_apply {d : Type*} [Fintype d]
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (k : d → ℤ) :
    torusMFourierRepr f k = mFourierCoeff (f : UnitAddTorus d → ℂ) k :=
  (mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastVol _ f k)

private lemma integral_finset_sum_fun {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure α) (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  have hmain : Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      obtain ⟨hint_s, hsum_s⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hint_i : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
      simp_rw [Finset.sum_insert hi]
      exact ⟨hint_i.add hint_s, (integral_add hint_i hint_s).trans (by rw [hsum_s])⟩
  exact hmain.2

/-- **$\ell^2(\mathbb{Z}^d)$ Laurent convolution annihilation theorem**: if $(X, \mathbb{Z}^d)$ is
strongly mixing on a compact abelian topological group $X$, and $\varphi \in C(X, \mathbb{C})$
satisfies $\varphi(1) = 0$ together with a nontrivial linear recurrence
$\sum_{m \in \mathrm{supp}(f)} f_m\,\varphi((-m) \cdot x) = 0$ ($f \in R_d \setminus \{0\}$), then
$\varphi(x) = 0$ for all $x \in X$. -/
theorem eq_zero_of_laurent_annihilated_of_isMixing {d : ℕ} {X : Type*} [CommGroup X]
    [UniformSpace X] [MeasurableSpace X] [BorelSpace X] [IsTopologicalGroup X]
    [CompactSpace X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hmix : IsMixing (Multiplicative (Fin d → ℤ)) X)
    {φ : C(X, ℂ)} (hφ1 : φ 1 = 0) {f : LaurentPolynomialZ d} (hf : f ≠ 0)
    (hann : ∀ x : X, ∑ m ∈ f.coeff.support,
      (f.coeff m : ℂ) * φ ((Multiplicative.ofAdd (-m)) • x) = 0)
    (x : X) : φ x = 0 := by
  classical
  have hhaar_eq : TauCeti.haarProb X = haarProbMeasure X :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure (TauCeti.haarProb X) (haarProbMeasure X)
  have hfourier_ne : ∀ ψ : PontryaginDual X, ψ ≠ 1 → PontryaginDual.fourierCoeff φ ψ = 0 := by
    intro ψ hψ
    let a : (Fin d → ℤ) → ℂ := fun k ↦
      PontryaginDual.fourierCoeff φ (PontryaginDual.precompSMul (Multiplicative.ofAdd k) ψ)
    have hinj : Function.Injective
        (fun k : Fin d → ℤ ↦ PontryaginDual.precompSMul (Multiplicative.ofAdd k) ψ) := by
      intro k₁ k₂ hk
      have h12 : PontryaginDual.precompSMul (Multiplicative.ofAdd k₁) ψ =
          PontryaginDual.precompSMul (Multiplicative.ofAdd k₂) ψ := hk
      have hfix : PontryaginDual.precompSMul (Multiplicative.ofAdd (k₁ - k₂)) ψ = ψ := by
        rw [sub_eq_add_neg, add_comm, ofAdd_add, PontryaginDual.precompSMul_mul_group, h12,
          ← PontryaginDual.precompSMul_mul_group, ← ofAdd_add, neg_add_cancel, ofAdd_zero,
          PontryaginDual.precompSMul_one]
      have h1 := eq_one_of_precompSMul_eq_of_isMixing hmix hψ hfix
      have hk0 : k₁ - k₂ = 0 := Multiplicative.ofAdd.injective h1
      exact sub_eq_zero.mp hk0
    have ha_sum : Summable (fun k : Fin d → ℤ ↦ ‖a k‖ ^ 2) :=
      (PontryaginDual.summable_norm_sq_fourierCoeff φ).comp_injective hinj
    have ha_mem : Memℓp a 2 := memℓp_gen <| by
      simpa using ha_sum
    let A : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
      (torusMFourierRepr (d := Fin d)).symm ⟨a, ha_mem⟩
    have hA_coeff : ∀ k : Fin d → ℤ, mFourierCoeff (A : UnitAddTorus (Fin d) → ℂ) k = a k := by
      intro k
      rw [← torusMFourierRepr_apply]
      exact congrArg (fun v : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ↦ v k)
        ((torusMFourierRepr (d := Fin d)).apply_symm_apply ⟨a, ha_mem⟩)
    let P : C(UnitAddTorus (Fin d), ℂ) :=
      ⟨evalUnitAddTorus f, continuous_evalUnitAddTorus f⟩
    have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) :=
      isProbabilityMeasure_torusVol
    have hPA_mem : MemLp (fun z ↦ P z * (A : UnitAddTorus (Fin d) → ℂ) z) 2 volume := by
      have hsmul : MemLp (fun z ↦ ‖P‖ * (A : UnitAddTorus (Fin d) → ℂ) z) 2 volume :=
        (Lp.memLp A).const_smul (‖P‖ : ℂ)
      have haesm : AEStronglyMeasurable
          (fun z ↦ P z * (A : UnitAddTorus (Fin d) → ℂ) z) volume :=
        P.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable A)
      refine hsmul.mono haesm (ae_of_all _ fun z ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg P)]
      exact mul_le_mul_of_nonneg_right (P.norm_coe_le_norm z) (norm_nonneg _)
    let PA : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := hPA_mem.toLp _
    have hPA_ae : (PA : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
        fun z ↦ P z * (A : UnitAddTorus (Fin d) → ℂ) z :=
      hPA_mem.coeFn_toLp
    have hconv_zero : ∀ k : Fin d → ℤ,
        ∑ m ∈ f.coeff.support, (f.coeff m : ℂ) * a (k - m) = 0 := fun k ↦ by
      let ψk : PontryaginDual X := PontryaginDual.precompSMul (Multiplicative.ofAdd k) ψ
      have ha_shift : ∀ m : Fin d → ℤ,
          a (k - m) = ∫ y : X, star (ψk y : ℂ) * φ ((Multiplicative.ofAdd (-m)) • y)
            ∂(haarProbMeasure X) := fun m ↦ by
        dsimp only [a]
        rw [PontryaginDual.fourierCoeff_def, hhaar_eq]
        let g : Multiplicative (Fin d → ℤ) := Multiplicative.ofAdd (-m)
        let eHomeo : X ≃ₜ* X :=
          { MulDistribMulAction.toMulEquiv X g with
            continuous_toFun := continuous_const_smul g
            continuous_invFun := continuous_const_smul g⁻¹ }
        let e : X ≃ᵐ X := eHomeo.toHomeomorph.toMeasurableEquiv
        have he_mp : MeasurePreserving e (haarProbMeasure X) (haarProbMeasure X) :=
          ⟨eHomeo.continuous.measurable, haarProbMeasure_map_continuousMulEquiv eHomeo⟩
        let F : X → ℂ := fun y ↦
          star (PontryaginDual.precompSMul (Multiplicative.ofAdd (k - m)) ψ y : ℂ) * φ y
        rw [← he_mp.integral_comp' (g := F)]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        have heq_char : PontryaginDual.precompSMul (Multiplicative.ofAdd (k - m)) ψ (e y) =
            ψk y := by
          rw [PontryaginDual.precompSMul_apply]
          dsimp only [ψk]
          rw [PontryaginDual.precompSMul_apply]
          change ψ ((Multiplicative.ofAdd (k - m))⁻¹ • (g • y)) =
            ψ ((Multiplicative.ofAdd k)⁻¹ • y)
          rw [← mul_smul]
          congr 2
          change Multiplicative.ofAdd (-(k - m)) * Multiplicative.ofAdd (-m) =
            Multiplicative.ofAdd (-k)
          rw [← ofAdd_add]
          congr 1; abel
        simp only [F, heq_char]
        rfl
      simp_rw [ha_shift, ← integral_const_mul]
      have hint : ∀ m ∈ f.coeff.support, Integrable (fun y : X ↦
          (f.coeff m : ℂ) * (star (ψk y : ℂ) * φ ((Multiplicative.ofAdd (-m)) • y)))
          (haarProbMeasure X) := fun m _ ↦ by
        refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
        exact continuous_const.mul ((Complex.continuous_conj.comp
          (continuous_subtype_val.comp ψk.continuous)).mul
            (φ.continuous.comp (continuous_const_smul (Multiplicative.ofAdd (-m)))))
      rw [← integral_finset_sum_fun (haarProbMeasure X) f.coeff.support _ hint]
      have hsum_eq : (fun y : X ↦ ∑ m ∈ f.coeff.support,
            (f.coeff m : ℂ) * (star (ψk y : ℂ) * φ ((Multiplicative.ofAdd (-m)) • y))) =
          fun _ ↦ (0 : ℂ) := funext fun y ↦ by
        have hfac : (∑ m ∈ f.coeff.support,
              (f.coeff m : ℂ) * (star (ψk y : ℂ) * φ ((Multiplicative.ofAdd (-m)) • y))) =
            star (ψk y : ℂ) * ∑ m ∈ f.coeff.support,
              (f.coeff m : ℂ) * φ ((Multiplicative.ofAdd (-m)) • y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hfac, hann y, mul_zero]
      rw [hsum_eq, integral_zero]
    have hPA_coeff : ∀ k : Fin d → ℤ,
        mFourierCoeff (PA : UnitAddTorus (Fin d) → ℂ) k = 0 := fun k ↦ by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have hae_k : (fun z ↦ mFourier (-k) z • (PA : UnitAddTorus (Fin d) → ℂ) z) =ᵐ[volume]
          fun z ↦ ∑ m ∈ f.coeff.support,
            (f.coeff m : ℂ) * (mFourier (-(k - m)) z * (A : UnitAddTorus (Fin d) → ℂ) z) := by
        filter_upwards [hPA_ae] with z hz
        rw [smul_eq_mul, hz]
        change mFourier (-k) z * ((∑ m ∈ f.coeff.support,
          (f.coeff m : ℂ) * mFourier m z) * (A : UnitAddTorus (Fin d) → ℂ) z) = _
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hkm : mFourier (-k) z * mFourier m z = mFourier (-(k - m)) z := by
          rw [← mFourier_add]
          congr 1; abel
        calc mFourier (-k) z * ((f.coeff m : ℂ) * mFourier m z *
              (A : UnitAddTorus (Fin d) → ℂ) z)
            = (f.coeff m : ℂ) * ((mFourier (-k) z * mFourier m z) *
                (A : UnitAddTorus (Fin d) → ℂ) z) := by ring
          _ = (f.coeff m : ℂ) * (mFourier (-(k - m)) z * (A : UnitAddTorus (Fin d) → ℂ) z) := by
              rw [hkm]
      rw [integral_congr_ae hae_k]
      have hint_torus : ∀ m ∈ f.coeff.support, Integrable (fun z : UnitAddTorus (Fin d) ↦
            (f.coeff m : ℂ) * (mFourier (-(k - m)) z * (A : UnitAddTorus (Fin d) → ℂ) z))
          volume := fun m _ ↦ by
        refine Integrable.const_mul ?_ _
        refine ((Lp.memLp A).integrable one_le_two).bdd_mul
          (mFourier (-(k - m))).continuous.aestronglyMeasurable
          (ae_of_all _ fun z ↦ (mFourier (-(k - m))).norm_coe_le_norm z |>.trans_eq mFourier_norm)
      rw [integral_finset_sum_fun volume f.coeff.support _ hint_torus]
      have hterm : ∀ m ∈ f.coeff.support,
          (∫ z, (f.coeff m : ℂ) * (mFourier (-(k - m)) z * (A : UnitAddTorus (Fin d) → ℂ) z)
            ∂volume) = (f.coeff m : ℂ) * a (k - m) := fun m _ ↦ by
        rw [integral_const_mul, ← smul_eq_mul]
        congr 1
        simp_rw [← smul_eq_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
        exact hA_coeff (k - m)
      rw [Finset.sum_congr rfl hterm]
      exact hconv_zero k
    have hPA_repr0 : torusMFourierRepr PA = 0 := by
      ext k
      rw [torusMFourierRepr_apply, hPA_coeff k]
      rfl
    have hPA0 : PA = 0 := (torusMFourierRepr (d := Fin d)).injective (by
      simpa using hPA_repr0)
    have hP_mul_A_ae : (fun z ↦ P z * (A : UnitAddTorus (Fin d) → ℂ) z) =ᵐ[volume] 0 :=
      hPA_ae.symm.trans (hPA0 ▸ Lp.coeFn_zero ℂ 2 volume)
    have hP_nz_ae : ∀ᵐ z : UnitAddTorus (Fin d) ∂volume, P z ≠ 0 := by
      rw [ae_iff]
      simp only [not_ne_iff]
      exact volume_evalUnitAddTorus_eq_zero hf
    have hA_ae0 : (A : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
        ((0 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
          UnitAddTorus (Fin d) → ℂ) := by
      refine hP_mul_A_ae.mp (hP_nz_ae.mp ((Lp.coeFn_zero ℂ 2 volume).mono fun z h0 hnz hmul ↦ ?_))
      rw [h0]
      exact (mul_eq_zero.mp hmul).resolve_left hnz
    have hA0 : A = 0 := Lp.ext hA_ae0
    have ha0 : a 0 = 0 := by
      rw [← hA_coeff 0, ← torusMFourierRepr_apply, hA0, map_zero]
      rfl
    simpa [a, PontryaginDual.precompSMul_one] using ha0
  let c : ℂ := PontryaginDual.fourierCoeff φ 1
  let φc : C(X, ℂ) := ContinuousMap.const X c
  have hfc : ∀ ψ : PontryaginDual X,
      PontryaginDual.fourierCoeff φ ψ = PontryaginDual.fourierCoeff φc ψ := fun ψ ↦ by
    have h1 : PontryaginDual.fourierCoeff φc ψ =
        c * ∫ g : X, star ((ψ g : ℂ)) ∂(TauCeti.haarProb X) := by
      rw [PontryaginDual.fourierCoeff_def]
      simp_rw [φc, ContinuousMap.const_apply, mul_comm _ c]
      exact integral_const_mul c _
    have hint_one : (∫ g : X, star (ψ g : ℂ) ∂(TauCeti.haarProb X)) =
        if ψ = 1 then (1 : ℂ) else 0 := by
      have hconj : (∫ g : X, star (ψ g : ℂ) ∂(TauCeti.haarProb X)) =
          starRingEnd ℂ (∫ g : X, (ψ g : ℂ) ∂(TauCeti.haarProb X)) := by
        rw [Complex.star_def]
        exact integral_conj (f := fun g : X ↦ (ψ g : ℂ)) (μ := TauCeti.haarProb X)
      rw [hconj, PontryaginDual.integral_eq_ite ψ]
      split_ifs <;> simp
    rw [h1, hint_one]
    by_cases hψ : ψ = 1
    · subst hψ; simp [c]
    · simp [hψ, hfourier_ne ψ hψ]
  have hφ_eq : φ = φc := PontryaginDual.eq_of_forall_fourierCoeff_eq hfc
  have hc0 : c = 0 := by
    have := congrArg (fun f : C(X, ℂ) ↦ f 1) hφ_eq
    simpa [φc, hφ1] using this.symm
  have hx := congrArg (fun f : C(X, ℂ) ↦ f x) hφ_eq
  simpa [φc, hc0] using hx

end TorusNullityAndL2Annihilation

section Witnesses

/-- Positive witness for `eq_zero_of_laurent_annihilated_of_isMixing`: on the mixing full
$\mathbb{Z}$-shift $X = \mathbb{T}^{\mathbb{Z}}$ (`ShiftSpace (Multiplicative (Fin 1 → ℤ)) Circle`),
any $\varphi \in C(X, \mathbb{C})$ satisfying $\varphi(1) = 0$ and annihilated by $f = 1 \in R_1$
vanishes everywhere via `eq_zero_of_laurent_annihilated_of_isMixing`. -/
theorem eq_zero_of_laurent_annihilated_shift_circle :
    let G := Multiplicative (Fin 1 → ℤ)
    let X := ShiftSpace G Circle
    have : Countable G := (Equiv.countable_iff Multiplicative.toAdd).mpr inferInstance
    let _ : BorelSpace X := ShiftSpace.instBorelSpace
    IsMixing G X ∧
      ∀ (φ : C(X, ℂ)), φ 1 = 0 →
        (∀ x : X, ∑ m ∈ (1 : LaurentPolynomialZ 1).coeff.support,
          ((1 : LaurentPolynomialZ 1).coeff m : ℂ) * φ ((Multiplicative.ofAdd (-m)) • x) = 0) →
        ∀ x : X, φ x = 0 := by
  let G := Multiplicative (Fin 1 → ℤ)
  let X := ShiftSpace G Circle
  have : Countable G := (Equiv.countable_iff Multiplicative.toAdd).mpr inferInstance
  let _ : BorelSpace X := ShiftSpace.instBorelSpace
  have hmix : IsMixing G X := isMixing_shiftSpace
  exact ⟨hmix, fun _ hφ1 hann x ↦
    eq_zero_of_laurent_annihilated_of_isMixing hmix hφ1
      (one_ne_zero : (1 : LaurentPolynomialZ 1) ≠ 0) hann x⟩

/-- Sharpness witness for mixing in `eq_one_of_precompSMul_eq_of_isMixing`: on `Circle` equipped
with the trivial $\mathbb{Z}$-action, the nontrivial character `zpowHom 1` is fixed by the
generator $1 \in \mathbb{Z} \setminus \{0\}$. -/
theorem not_eq_one_of_precompSMul_eq_trivial_circle :
    let _ : MulDistribMulAction (Multiplicative (Fin 1 → ℤ)) Circle :=
      { smul := fun _ z ↦ z
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl
        smul_one := fun _ ↦ rfl
        smul_mul := fun _ _ _ ↦ rfl }
    let _ : ContinuousConstSMul (Multiplicative (Fin 1 → ℤ)) Circle :=
      ⟨fun _ ↦ continuous_id⟩
    let γ : Multiplicative (Fin 1 → ℤ) := Multiplicative.ofAdd (fun _ ↦ 1)
    let χ : PontryaginDual Circle := PontryaginDual.zpowHom 1
    χ ≠ 1 ∧ PontryaginDual.precompSMul γ χ = χ ∧ γ ≠ 1 := by
  let _ : MulDistribMulAction (Multiplicative (Fin 1 → ℤ)) Circle :=
    { smul := fun _ z ↦ z
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_one := fun _ ↦ rfl
      smul_mul := fun _ _ _ ↦ rfl }
  let _ : ContinuousConstSMul (Multiplicative (Fin 1 → ℤ)) Circle :=
    ⟨fun _ ↦ continuous_id⟩
  refine ⟨fun h1 ↦ ?_, PontryaginDual.ext fun _ ↦ by
      rw [PontryaginDual.precompSMul_apply]; rfl, fun h1 ↦ ?_⟩
  · have hc := congrArg (fun φ : PontryaginDual Circle ↦ ((φ (-1 : Circle) : Circle) : ℂ)) h1
    norm_num [PontryaginDual.zpowHom_apply] at hc
  · have := congrArg (fun g : Multiplicative (Fin 1 → ℤ) ↦ Multiplicative.toAdd g 0) h1
    norm_num at this

/-- Sharpness witness for $\varphi(1) = 0$ in `eq_zero_of_laurent_annihilated_of_isMixing`: on the
mixing full $\mathbb{Z}$-shift $X = \mathbb{T}^{\mathbb{Z}}$, the nonzero polynomial
$f = u_1 - 1 \in R_1 \setminus \{0\}$ annihilates the nonzero constant function $\varphi \equiv 1$,
showing that the normalization $\varphi(1) = 0$ cannot be omitted. -/
theorem not_eq_zero_of_laurent_annihilated_without_one_vanishing :
    let G := Multiplicative (Fin 1 → ℤ)
    let X := ShiftSpace G Circle
    have : Countable G := (Equiv.countable_iff Multiplicative.toAdd).mpr inferInstance
    let _ : BorelSpace X := ShiftSpace.instBorelSpace
    let φ : C(X, ℂ) := ContinuousMap.const X 1
    let f : LaurentPolynomialZ 1 :=
      LaurentPolynomialZ.uMonomial 1 (fun _ ↦ 1) - 1
    IsMixing G X ∧ f ≠ 0 ∧ (∀ x : X, ∑ m ∈ f.coeff.support,
      (f.coeff m : ℂ) * φ ((Multiplicative.ofAdd (-m)) • x) = 0) ∧ φ 1 ≠ 0 := by
  let G := Multiplicative (Fin 1 → ℤ)
  let X := ShiftSpace G Circle
  have : Countable G := (Equiv.countable_iff Multiplicative.toAdd).mpr inferInstance
  let _ : BorelSpace X := ShiftSpace.instBorelSpace
  let φ : C(X, ℂ) := ContinuousMap.const X 1
  let m₀ : Fin 1 → ℤ := fun _ ↦ 1
  let f : LaurentPolynomialZ 1 := LaurentPolynomialZ.uMonomial 1 m₀ - 1
  have hm0 : (0 : Fin 1 → ℤ) ≠ m₀ := fun h ↦ by
    have := congrFun h 0
    norm_num [m₀] at this
  have hcoeff : ∀ m : Fin 1 → ℤ,
      f.coeff m = (if m = m₀ then 1 else 0) - (if m = 0 then 1 else 0) := fun m ↦ by
    dsimp only [f]
    rw [← LaurentPolynomialZ.uMonomial_zero, AddMonoidAlgebra.coeff_sub]
    simp_rw [LaurentPolynomialZ.uMonomial_def, LaurentPolynomialZ.monomialZ_def,
      AddMonoidAlgebra.coeff_single, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    simp only [eq_comm]
  have hc0_val : f.coeff 0 = -1 := by
    rw [hcoeff 0, ite_eq_right_of_eq_false _ _ (eq_false hm0),
      ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    norm_num
  have hcm₀_val : f.coeff m₀ = 1 := by
    rw [hcoeff m₀, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      ite_eq_right_of_eq_false _ _ (eq_false hm0.symm)]
    norm_num
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : LaurentPolynomialZ 1 ↦ p.coeff 0) h0
    rw [hc0_val, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    norm_num at hc
  refine ⟨isMixing_shiftSpace, hf_ne, fun x ↦ ?_, one_ne_zero⟩
  have hsub : f.coeff.support ⊆ ({0, m₀} : Finset (Fin 1 → ℤ)) := fun m hm ↦ by
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hc0 : f.coeff m = 0 := by
      rw [hcoeff m, ite_eq_right_of_eq_false _ _ (eq_false hnot.2),
        ite_eq_right_of_eq_false _ _ (eq_false hnot.1), sub_zero]
    exact Finsupp.mem_support_iff.mp hm hc0
  rw [Finset.sum_subset hsub (fun m _ hm ↦ by
      rw [Finsupp.notMem_support_iff.mp hm, Int.cast_zero, zero_mul]),
    Finset.sum_pair hm0, hc0_val, hcm₀_val]
  simp only [ContinuousMap.const_apply]
  norm_num

end Witnesses

end Dynamics

end

