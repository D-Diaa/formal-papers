module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelWeil.ConvergentSiegelWeil
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Tactic.FinCases
import TauCeti.NumberTheory.NumberField.Quadratic.Model

/-!
# Norm-One Unitary Orbit Transitivity and First-Term Residue Calculus

Paper-independent algebraic, arithmetic, and analytic foundations for the first-term
Siegel--Weil identity on rank-one unitary spaces and meromorphic simple-pole residue calculus,
verified under standard Lean axioms.

## Main definitions

* `PaperLib.UnitarySiegelWeil.normOneUnitaryGroup`, `PaperLib.UnitarySiegelWeil.normFiber`,
  `PaperLib.UnitarySiegelWeil.rankOneSesqForm`,
  `PaperLib.UnitarySiegelWeil.rankOneIsometryGroupEquivNormOne`:
  norm-one unitary group $U_1(E, \sigma)$, norm fibers $N_\beta(E, \sigma)$, canonical rank-one
  form $B_1(x, y) = \sigma(x) y$, and isomorphism $U(E, B_1) \simeq^* U_1(E, \sigma)$.
* `PaperLib.UnitarySiegelWeil.anisoU1Space`:
  the anisotropic rank-one Hermitian space over $\mathbb{Q}(\sqrt{-3})$.
* `PaperLib.UnitarySiegelWeil.HasSimplePoleResidue`:
  simple-pole residue predicate at $s_0 \in \mathbb{C}$.

## Main results

* `PaperLib.UnitarySiegelWeil.normOneUnitaryGroup_simplyTransitive_normFiber`,
  `PaperLib.UnitarySiegelWeil.gramMatrixTuple_rankOne_iff`:
  simple transitivity of $U_1(E, \sigma)$ on nonzero norm fibers and Gram matrix characterization.
* `PaperLib.UnitarySiegelWeil.isAnisotropicHermitian_anisoU1Space`,
  `PaperLib.UnitarySiegelWeil.hermitianWittIndex_anisoU1Space`:
  anisotropy and vanishing Witt index of `anisoU1Space` over $\mathbb{Q}(\sqrt{-3})$.
* `PaperLib.UnitarySiegelWeil.firstTermResidueTransfer`,
  `PaperLib.UnitarySiegelWeil.hasSimplePoleResidue_meromorphicOrderAt_ge_neg_one`:
  continuous-multiplier residue transfer and meromorphic order lower bound $\ge -1$.

## References

* A. Ichino, *A regularized Siegel–Weil formula for unitary groups*, Math. Z. 247 (2004), 241–277.
* W. T. Gan, Y. Qiu, and S. Takeda, *The regularized Siegel–Weil formula (the second term
  identity) and the Rallis inner product formula*, Invent. Math. 198 (2014), 739–831.
* S. Yamana, *L-functions and theta correspondence for classical groups*, Invent. Math. 196 (2014),
  651–732.
-/

public section

noncomputable section

open Filter Topology

namespace PaperLib.UnitarySiegelWeil

/-! ### 1. Norm-One Unitary Group, Rank-One Isometry Identification, and Norm Fibers -/

section NormOneOrbit

/-- The norm-one unitary subgroup $U_1(E, \sigma) = \{u \in E^\times \mid u \sigma(u) = 1\}$ of
a commutative ring $E$ equipped with a ring endomorphism $\sigma$. -/
@[expose]
def normOneUnitaryGroup (E : Type*) [CommRing E] (σ : E →+* E) : Subgroup Eˣ where
  carrier := {u : Eˣ | (u : E) * σ (u : E) = 1}
  mul_mem' {u v} hu hv := by
    change ((u * v : Eˣ) : E) * σ ((u * v : Eˣ) : E) = 1
    simp only [Units.val_mul, map_mul]
    calc ((u : E) * (v : E)) * (σ (u : E) * σ (v : E))
        = ((u : E) * σ (u : E)) * ((v : E) * σ (v : E)) := by ring
      _ = 1 * 1 := by rw [hu, hv]
      _ = 1 := mul_one 1
  one_mem' := by
    change ((1 : Eˣ) : E) * σ ((1 : Eˣ) : E) = 1
    simp
  inv_mem' {u} hu := by
    change ((u⁻¹ : Eˣ) : E) * σ ((u⁻¹ : Eˣ) : E) = 1
    calc ((u⁻¹ : Eˣ) : E) * σ ((u⁻¹ : Eˣ) : E)
        = (((u⁻¹ : Eˣ) : E) * σ ((u⁻¹ : Eˣ) : E)) * ((u : E) * σ (u : E)) := by
          rw [hu, mul_one]
      _ = (((u⁻¹ : Eˣ) : E) * (u : E)) * (σ ((u⁻¹ : Eˣ) : E) * σ (u : E)) := by ring
      _ = (((u⁻¹ : Eˣ) : E) * (u : E)) * σ (((u⁻¹ : Eˣ) : E) * (u : E)) := by
          rw [← map_mul]
      _ = 1 := by simp

/-- Membership characterization for `normOneUnitaryGroup`. -/
@[simp, grind =]
theorem mem_normOneUnitaryGroup_iff {E : Type*} [CommRing E] {σ : E →+* E} {u : Eˣ} :
    u ∈ normOneUnitaryGroup E σ ↔ (u : E) * σ (u : E) = 1 := Iff.rfl

/-- The norm fiber $\{x \in E \mid x \sigma(x) = \beta\}$ of $\beta \in E$ under a ring
endomorphism $\sigma$. -/
@[expose]
def normFiber (E : Type*) [CommSemiring E] (σ : E →+* E) (β : E) : Set E :=
  {x | x * σ x = β}

/-- Membership characterization for `normFiber`. -/
@[simp, grind =]
theorem mem_normFiber_iff {E : Type*} [CommSemiring E] {σ : E →+* E} {β x : E} :
    x ∈ normFiber E σ β ↔ x * σ x = β := Iff.rfl

/-- Over a field $E$, the norm-one unitary group $U_1(E, \sigma)$ acts simply transitively on
every nonempty norm fiber `normFiber E σ β` with $\beta \neq 0$. -/
theorem normOneUnitaryGroup_simplyTransitive_normFiber {E : Type*} [Field E] {σ : E →+* E}
    {β : E} (hβ : β ≠ 0) {x y : E} (hx : x ∈ normFiber E σ β) (hy : y ∈ normFiber E σ β) :
    ∃! u : normOneUnitaryGroup E σ, (u.1 : E) * x = y := by
  rw [mem_normFiber_iff] at hx hy
  have hx0 : x ≠ 0 := by
    intro h0
    apply hβ
    simpa [h0] using hx.symm
  have hy0 : y ≠ 0 := by
    intro h0
    apply hβ
    simpa [h0] using hy.symm
  let u₀ : Eˣ := Units.mk0 (y * x⁻¹) (mul_ne_zero hy0 (inv_ne_zero hx0))
  have hu₀_mem : u₀ ∈ normOneUnitaryGroup E σ := by
    rw [mem_normOneUnitaryGroup_iff]
    change (y * x⁻¹) * σ (y * x⁻¹) = 1
    rw [map_mul, map_inv₀]
    calc (y * x⁻¹) * (σ y * (σ x)⁻¹)
        = (y * σ y) * (x * σ x)⁻¹ := by
          rw [mul_inv]
          ring
      _ = β * β⁻¹ := by rw [hx, hy]
      _ = 1 := mul_inv_cancel₀ hβ
  refine ⟨⟨u₀, hu₀_mem⟩, ?_, ?_⟩
  · change (y * x⁻¹) * x = y
    rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
  · intro v hv
    apply Subtype.ext
    apply Units.ext
    have hmul : (v.1 : E) * x = (u₀ : E) * x := by
      calc (v.1 : E) * x = y := hv
        _ = (u₀ : E) * x := by
          change y = (y * x⁻¹) * x
          rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    exact mul_right_cancel₀ hx0 hmul

/-- The canonical rank-one $\sigma$-Hermitian sesquilinear form $B_1(x, y) = \sigma(x) y$ on a
commutative semiring $E$. -/
@[expose]
def rankOneSesqForm (E : Type*) [CommSemiring E] (σ : E →+* E) :
    E →ₛₗ[σ] E →ₗ[E] E where
  toFun x :=
    { toFun := fun y ↦ σ x * y
      map_add' := fun y₁ y₂ ↦ by ring
      map_smul' := fun c y ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    change σ (x₁ + x₂) * y = σ x₁ * y + σ x₂ * y
    rw [map_add, add_mul]
  map_smul' c x := LinearMap.ext fun y ↦ by
    change σ (c * x) * y = σ c * (σ x * y)
    rw [map_mul, mul_assoc]

@[simp, grind =]
theorem rankOneSesqForm_apply {E : Type*} [CommSemiring E] (σ : E →+* E) (x y : E) :
    rankOneSesqForm E σ x y = σ x * y := rfl

theorem isSymm_rankOneSesqForm {E : Type*} [CommRing E] {σ : E →+* E}
    (hσ : Function.Involutive σ) :
    (rankOneSesqForm E σ).IsSymm := ⟨fun x y ↦ by
  simp only [rankOneSesqForm_apply, map_mul, hσ x]
  ring⟩

theorem nondegenerate_rankOneSesqForm {E : Type*} [Field E] {σ : E →+* E} :
    (rankOneSesqForm E σ).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 := hx 1
    rw [rankOneSesqForm_apply, mul_one] at h1
    exact σ.injective (h1.trans (map_zero σ).symm)
  · have h1 := hy 1
    rwa [rankOneSesqForm_apply, map_one, one_mul] at h1

/-- Canonical group isomorphism $U(E, \sigma(x) y) \simeq^* U_1(E, \sigma)$ sending an isometry
$f \in \mathrm{GL}_E(E)$ to $f(1) \in U_1(E, \sigma)$. -/
@[expose]
def rankOneIsometryGroupEquivNormOne (E : Type*) [CommRing E] (σ : E →+* E) :
    LinearMap.sesqIsometryGroup (rankOneSesqForm E σ) ≃* normOneUnitaryGroup E σ where
  toFun f :=
    let u : Eˣ :=
      { val := f.1 1
        inv := f.1.symm 1
        val_inv := by
          have h2 := map_smul f.1 (f.1.symm 1) (1 : E)
          rw [smul_eq_mul, smul_eq_mul, mul_one, f.1.apply_symm_apply] at h2
          rw [mul_comm]; exact h2.symm
        inv_val := by
          have h2 := map_smul f.1.symm (f.1 1) (1 : E)
          rw [smul_eq_mul, smul_eq_mul, mul_one, f.1.symm_apply_apply] at h2
          rw [mul_comm]; exact h2.symm }
    ⟨u, by
      rw [mem_normOneUnitaryGroup_iff]
      have h := LinearMap.isSesqIsometry_iff.mp (LinearMap.mem_sesqIsometryGroup_iff.mp f.2) 1 1
      simp only [rankOneSesqForm_apply, map_one, mul_one] at h
      change f.1 1 * σ (f.1 1) = 1
      rw [mul_comm]
      exact h⟩
  invFun u :=
    let f : E ≃ₗ[E] E :=
      { toFun := fun x ↦ (u.1 : E) * x
        invFun := fun x ↦ ((u.1⁻¹ : Eˣ) : E) * x
        left_inv := fun x ↦ by
          dsimp only
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        right_inv := fun x ↦ by
          dsimp only
          rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        map_add' := fun x y ↦ mul_add _ _ _
        map_smul' := fun c x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring }
    ⟨f, by
      rw [LinearMap.mem_sesqIsometryGroup_iff, LinearMap.isSesqIsometry_iff]
      intro x y
      change σ ((u.1 : E) * x) * ((u.1 : E) * y) = σ x * y
      rw [map_mul]
      have hu : (u.1 : E) * σ (u.1 : E) = 1 := mem_normOneUnitaryGroup_iff.mp u.2
      calc (σ (u.1 : E) * σ x) * ((u.1 : E) * y)
          = ((u.1 : E) * σ (u.1 : E)) * (σ x * y) := by ring
        _ = σ x * y := by rw [hu, one_mul]⟩
  left_inv f := by
    ext x
    change f.1 1 * x = f.1 x
    have h := map_smul f.1 x (1 : E)
    simp only [smul_eq_mul, mul_one] at h
    rw [mul_comm, h]
  right_inv u := by
    dsimp only
    apply Subtype.ext; apply Units.ext
    change (u.1 : E) * 1 = (u.1 : E)
    exact mul_one _
  map_mul' f g := by
    apply Subtype.ext; apply Units.ext
    change (f.1 * g.1) 1 = f.1 1 * g.1 1
    rw [mul_apply_eq_comp]
    have h := map_smul f.1 (g.1 1) (1 : E)
    simp only [smul_eq_mul, mul_one] at h
    rw [h, mul_comm]

@[simp, grind =]
theorem rankOneIsometryGroupEquivNormOne_apply {E : Type*} [CommRing E] {σ : E →+* E}
    (f : LinearMap.sesqIsometryGroup (rankOneSesqForm E σ)) :
    ((rankOneIsometryGroupEquivNormOne E σ f).1 : E) = f.1 1 := rfl

@[simp, grind =]
theorem rankOneIsometryGroupEquivNormOne_symm_apply {E : Type*} [CommRing E] {σ : E →+* E}
    (u : normOneUnitaryGroup E σ) (x : E) :
    ((rankOneIsometryGroupEquivNormOne E σ).symm u : E ≃ₗ[E] E) x = (u.1 : E) * x := rfl

/-- Characterization of rank-one Gram matrices: $\beta(x) = (\beta)$ for `rankOneSesqForm E σ` if
and only if $x_0 \in N_\beta(E, \sigma)$. -/
theorem gramMatrixTuple_rankOne_iff {E : Type*} [Field E] {σ : E →+* E}
    (x : Fin 1 → E) (β : E) :
    gramMatrixTuple (rankOneSesqForm E σ) x = !![β] ↔ x 0 ∈ normFiber E σ β := by
  rw [mem_normFiber_iff]
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) E ↦ M 0 0) h
    simp only [gramMatrixTuple_apply, rankOneSesqForm_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one] at h00
    rwa [mul_comm]
  · intro h
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp only [gramMatrixTuple_apply, rankOneSesqForm_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    rwa [mul_comm]

end NormOneOrbit

/-! ### 2. Anisotropic Rank-One Hermitian Space and Arithmetic Norm Witnesses -/

section AnisotropicAndArithmetic

/-- The canonical anisotropic rank-one Hermitian space over $\mathbb{Q}(\sqrt{-3})$ with diagonal
form $x_0 \overline{y_0}$. -/
@[expose]
def anisoU1Space :
    UnitaryShimura.HermitianSpace quadNeg3 conjNeg3 (Fin 1 → quadNeg3) :=
  diagHermitianSpace conjNeg3 conjNeg3_involutive (![1] : Fin 1 → ℤˣ)

/-- `anisoU1Space` is anisotropic: $B(v, v) = 0 \implies v = 0$. -/
theorem isAnisotropicHermitian_anisoU1Space :
    IsAnisotropicHermitian (sesqFormOfHermitianSpace anisoU1Space) := by
  rw [isAnisotropicHermitian_iff]
  intro v hv
  rw [sesqFormOfHermitianSpace_apply, anisoU1Space, diagHermitianSpace_form,
    Fin.sum_univ_one] at hv
  simp only [Matrix.cons_val_zero, Units.val_one, Int.cast_one, one_mul] at hv
  have hv0 : v 0 = 0 := by
    rcases mul_eq_zero.mp hv with h | h
    · exact h
    · exact (conjNeg3.map_eq_zero_iff).mp h
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  exact hv0

/-- The Witt index of `anisoU1Space` is $0$. -/
theorem hermitianWittIndex_anisoU1Space :
    hermitianWittIndex (sesqFormOfHermitianSpace anisoU1Space) = 0 :=
  hermitianWittIndex_eq_zero_iff.mpr isAnisotropicHermitian_anisoU1Space

/-- Rank-one arithmetic sanity check over $\mathbb{Q}(\sqrt{-3})$: $x = 2 + \sqrt{-3}$ is a
nonzero vector in the split norm-$7$ fiber on which $U_1(\mathbb{Q}(\sqrt{-3}))$ acts simply
transitively. -/
example :
    let x : quadNeg3 := ⟨2, 1⟩
    x ∈ normFiber quadNeg3 conjNeg3 (algebraMap ℚ quadNeg3 7) ∧
    x ≠ 0 ∧
    (∀ y ∈ normFiber quadNeg3 conjNeg3 (algebraMap ℚ quadNeg3 7),
      ∃! u : normOneUnitaryGroup quadNeg3 conjNeg3, (u.1 : quadNeg3) * x = y) := by
  intro x
  obtain ⟨hω_sq, hconj_ω⟩ := quadNeg3_omega_props
  have hx_eq : x = algebraMap ℚ quadNeg3 2 + QuadraticAlgebra.omega := by
    change (⟨2, 1⟩ : quadNeg3) = _
    rw [QuadraticAlgebra.mk_eq_add_smul_omega, one_smul]
  have hconj_x : conjNeg3 x = algebraMap ℚ quadNeg3 2 - QuadraticAlgebra.omega := by
    rw [hx_eq, map_add, AlgEquiv.commutes, hconj_ω, sub_eq_add_neg]
  have hx_mem : x ∈ normFiber quadNeg3 conjNeg3 (algebraMap ℚ quadNeg3 7) := by
    rw [mem_normFiber_iff]
    change x * conjNeg3 x = algebraMap ℚ quadNeg3 7
    rw [hconj_x, hx_eq]
    calc (algebraMap ℚ quadNeg3 2 + QuadraticAlgebra.omega) *
          (algebraMap ℚ quadNeg3 2 - QuadraticAlgebra.omega)
        = algebraMap ℚ quadNeg3 2 ^ 2 - (QuadraticAlgebra.omega : quadNeg3) ^ 2 := by ring
      _ = algebraMap ℚ quadNeg3 4 - algebraMap ℚ quadNeg3 (-3) := by
          rw [hω_sq, ← map_pow]
          norm_num
      _ = algebraMap ℚ quadNeg3 7 := by
          rw [← map_sub]
          norm_num
  have hx_ne : x ≠ 0 := by
    intro h0
    have hre := congrArg QuadraticAlgebra.re h0
    norm_num [x] at hre
  have h7_ne : algebraMap ℚ quadNeg3 7 ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap ℚ quadNeg3).injective).mpr (by norm_num)
  refine ⟨hx_mem, hx_ne, fun y hy ↦ ?_⟩
  exact normOneUnitaryGroup_simplyTransitive_normFiber h7_ne hx_mem hy

/-- Exact Gaussian integer norm-form identification and finite norm-fiber cardinalities for
$\mathrm{N}_{\mathbb{Z}[i]/\mathbb{Z}}(a + b i) = a^2 + b^2$ at norms $1$ ($4$ solutions) and $5$
($8$ solutions). -/
example :
    have : Fact (¬ IsSquare (-1 : ℤ)) := ⟨not_isSquare_of_neg (by norm_num)⟩
    let e := QuadraticAlgebra.ringOfIntegersEquiv (d := (-1 : ℤ))
      isUnit_one.neg.squarefree (by decide)
    (∀ a b : ℤ, Algebra.norm ℤ (e.symm ⟨a, b⟩) = a ^ 2 + b ^ 2) ∧
    ((Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).filter
      (fun p ↦ p.1 ^ 2 + p.2 ^ 2 = 1)).card = 4 ∧
    (∀ a b : ℤ, a ^ 2 + b ^ 2 = 1 →
      (a, b) ∈ (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1).filter
        (fun p ↦ p.1 ^ 2 + p.2 ^ 2 = 1)) ∧
    ((Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter
      (fun p ↦ p.1 ^ 2 + p.2 ^ 2 = 5)).card = 8 ∧
    (∀ a b : ℤ, a ^ 2 + b ^ 2 = 5 →
      (a, b) ∈ (Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2).filter
        (fun p ↦ p.1 ^ 2 + p.2 ^ 2 = 5)) := by
  intro inst e
  refine ⟨fun a b ↦ ?_, by decide, fun a b hab ↦ ?_, by decide, fun a b hab ↦ ?_⟩
  · dsimp only [e]
    rw [QuadraticAlgebra.norm_ringOfIntegersEquiv_symm]
    simp only
    ring
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hab⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, hab⟩

end AnisotropicAndArithmetic

/-! ### 3. Simple-Pole Residue Calculus and Meromorphic Order Bounds -/

section SimplePoleResidue

/-- Predicate that a complex function $f : \mathbb{C} \to \mathbb{C}$ has at worst a simple pole
at $s_0$ with residue $R = \lim_{s \to s_0} (s - s_0) f(s)$. -/
@[expose]
def HasSimplePoleResidue (f : ℂ → ℂ) (s₀ R : ℂ) : Prop :=
  Tendsto (fun s ↦ (s - s₀) * f s) (𝓝[≠] s₀) (𝓝 R)

/-- Definitional unfolding of `HasSimplePoleResidue`. -/
theorem hasSimplePoleResidue_def (f : ℂ → ℂ) (s₀ R : ℂ) :
    HasSimplePoleResidue f s₀ R =
      Tendsto (fun s ↦ (s - s₀) * f s) (𝓝[≠] s₀) (𝓝 R) := rfl

/-- Pointwise characterization of `HasSimplePoleResidue`. -/
@[grind =]
theorem hasSimplePoleResidue_iff {f : ℂ → ℂ} {s₀ R : ℂ} :
    HasSimplePoleResidue f s₀ R ↔
      Tendsto (fun s ↦ (s - s₀) * f s) (𝓝[≠] s₀) (𝓝 R) := Iff.rfl

/-- Additivity of simple-pole residues. -/
theorem hasSimplePoleResidue_add {f g : ℂ → ℂ} {s₀ R₁ R₂ : ℂ}
    (hf : HasSimplePoleResidue f s₀ R₁) (hg : HasSimplePoleResidue g s₀ R₂) :
    HasSimplePoleResidue (fun s ↦ f s + g s) s₀ (R₁ + R₂) := by
  rw [hasSimplePoleResidue_iff] at hf hg ⊢
  exact (hf.add hg).congr fun s ↦ (mul_add (s - s₀) (f s) (g s)).symm

/-- Subtractivity of simple-pole residues. -/
theorem hasSimplePoleResidue_sub {f g : ℂ → ℂ} {s₀ R₁ R₂ : ℂ}
    (hf : HasSimplePoleResidue f s₀ R₁) (hg : HasSimplePoleResidue g s₀ R₂) :
    HasSimplePoleResidue (fun s ↦ f s - g s) s₀ (R₁ - R₂) := by
  rw [hasSimplePoleResidue_iff] at hf hg ⊢
  exact (hf.sub hg).congr fun s ↦ (mul_sub (s - s₀) (f s) (g s)).symm

/-- Scalar homogeneity of simple-pole residues. -/
theorem hasSimplePoleResidue_smul {f : ℂ → ℂ} {s₀ R : ℂ} (c : ℂ)
    (hf : HasSimplePoleResidue f s₀ R) :
    HasSimplePoleResidue (fun s ↦ c * f s) s₀ (c * R) := by
  rw [hasSimplePoleResidue_iff] at hf ⊢
  exact (hf.const_mul c).congr fun s ↦ mul_left_comm c (s - s₀) (f s)

/-- Uniqueness of the simple-pole residue at $s_0$. -/
theorem hasSimplePoleResidue_unique {f : ℂ → ℂ} {s₀ R₁ R₂ : ℂ}
    (h₁ : HasSimplePoleResidue f s₀ R₁) (h₂ : HasSimplePoleResidue f s₀ R₂) :
    R₁ = R₂ :=
  tendsto_nhds_unique h₁ h₂

/-- A continuous numerator divided by $(s - s_0)$ has simple-pole residue $g(s_0)$ at $s_0$. -/
theorem hasSimplePoleResidue_of_continuousAt_div {g : ℂ → ℂ} {s₀ : ℂ}
    (hg : ContinuousAt g s₀) :
    HasSimplePoleResidue (fun s ↦ g s / (s - s₀)) s₀ (g s₀) := by
  rw [hasSimplePoleResidue_iff]
  refine hg.continuousWithinAt.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (mul_div_cancel₀ (g s) (sub_ne_zero.mpr hs)).symm

/-- Any function continuous at $s_0$ has zero simple-pole residue at $s_0$. -/
theorem hasSimplePoleResidue_of_continuousAt_zero {f : ℂ → ℂ} {s₀ : ℂ}
    (hf : ContinuousAt f s₀) :
    HasSimplePoleResidue f s₀ 0 := by
  rw [hasSimplePoleResidue_iff]
  have hsub : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝 s₀) (𝓝 0) := by
    rw [← sub_self s₀]
    exact (tendsto_id : Tendsto id (𝓝 s₀) (𝓝 s₀)).sub tendsto_const_nhds
  have hmul := hsub.mul hf.tendsto
  rw [zero_mul] at hmul
  exact hmul.mono_left nhdsWithin_le_nhds

/-- If $f$ is meromorphic at $s_0$ and satisfies `HasSimplePoleResidue f s₀ R`, then its
meromorphic order at $s_0$ is at least $-1$. -/
theorem hasSimplePoleResidue_meromorphicOrderAt_ge_neg_one {f : ℂ → ℂ} {s₀ R : ℂ}
    (hf : MeromorphicAt f s₀) (hres : HasSimplePoleResidue f s₀ R) :
    (-1 : WithTop ℤ) ≤ meromorphicOrderAt f s₀ := by
  have hlin : MeromorphicAt (fun s : ℂ ↦ s - s₀) s₀ :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hmul_mero : MeromorphicAt (fun s : ℂ ↦ (s - s₀) * f s) s₀ := hlin.mul hf
  have hnonneg : 0 ≤ meromorphicOrderAt (fun s : ℂ ↦ (s - s₀) * f s) s₀ :=
    (tendsto_nhds_iff_meromorphicOrderAt_nonneg hmul_mero).mp ⟨R, hres⟩
  have hord_mul :
      meromorphicOrderAt (fun s : ℂ ↦ (s - s₀) * f s) s₀ =
        meromorphicOrderAt (fun s : ℂ ↦ s - s₀) s₀ + meromorphicOrderAt f s₀ :=
    meromorphicOrderAt_mul hlin hf
  rw [hord_mul, meromorphicOrderAt_id_sub_const] at hnonneg
  cases h : meromorphicOrderAt f s₀ with
  | top => exact le_top
  | coe n =>
    rw [h] at hnonneg
    have hn : (-1 : ℤ) ≤ n := by
      have h0 : (0 : ℤ) ≤ 1 + n := by exact_mod_cast hnonneg
      omega
    exact WithTop.coe_le_coe.mpr hn

/-- **First-Term Residue Transfer**: multiplying a function $E$ with simple-pole residue $R$ at
$s_0$ by a function $c$ continuous at $s_0$ yields simple-pole residue $c(s_0) R$ at $s_0$. -/
theorem firstTermResidueTransfer {c E : ℂ → ℂ} {s₀ R : ℂ}
    (hc : ContinuousAt c s₀) (hE : HasSimplePoleResidue E s₀ R) :
    HasSimplePoleResidue (fun s ↦ c s * E s) s₀ (c s₀ * R) := by
  rw [hasSimplePoleResidue_iff] at hE ⊢
  exact (hc.continuousWithinAt.tendsto.mul hE).congr fun s ↦ mul_left_comm (c s) (s - s₀) (E s)

/-- Boundary $n = 1$ constant-term residue sanity check: `siegelWeilRegimeKappa 1 1 / s = 2 / s`
has simple-pole residue $2$ and meromorphic order $-1$ at $s = 0$. -/
example :
    HasSimplePoleResidue (fun s : ℂ ↦ (siegelWeilRegimeKappa 1 1 : ℂ) / s) 0 2 ∧
    meromorphicOrderAt (fun s : ℂ ↦ (siegelWeilRegimeKappa 1 1 : ℂ) / s) 0 =
      (-1 : WithTop ℤ) := by
  have hkap : (siegelWeilRegimeKappa 1 1 : ℂ) = 2 := by
    rw [siegelWeilRegimeKappa_self 1]
    norm_num
  have hfun : (fun s : ℂ ↦ (siegelWeilRegimeKappa 1 1 : ℂ) / s) =
      fun s : ℂ ↦ (2 : ℂ) / s := by
    ext s
    rw [hkap]
  rw [hfun]
  refine ⟨?_, ?_⟩
  · have hdiv : (fun s : ℂ ↦ (2 : ℂ) / s) = fun s : ℂ ↦ (2 : ℂ) / (s - 0) := by
      ext s
      rw [sub_zero]
    rw [hdiv]
    exact hasSimplePoleResidue_of_continuousAt_div (s₀ := (0 : ℂ))
      (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (2 : ℂ)) 0)
  · have hdiv : (fun s : ℂ ↦ (2 : ℂ) / s) = (fun _ : ℂ ↦ (2 : ℂ)) / (id : ℂ → ℂ) := rfl
    rw [hdiv, meromorphicOrderAt_div (MeromorphicAt.const (2 : ℂ) 0)
      analyticAt_id.meromorphicAt, meromorphicOrderAt_const, meromorphicOrderAt_id]
    norm_num

end SimplePoleResidue

end PaperLib.UnitarySiegelWeil

end
