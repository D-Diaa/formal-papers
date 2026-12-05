module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import PaperLib.NumberTheory.UnitaryShimura.HermitianSpace
public import PaperLib.NumberTheory.UnitaryShimura.ZeroLocusLattice

/-!
# Doubled Hermitian Spaces, Diagonal Polarizations, and the Siegel Parabolic

Formalizes the algebraic geometry of Rallis doubling for nondegenerate Hermitian spaces over a
characteristic-zero field $K$ equipped with a $\mathbb{Q}$-automorphism $\sigma$ (without assuming
finite-dimensionality of the underlying $K$-vector space $V$), following J.-S. Li (1992),
*J. Reine Angew. Math.* **428**, 177–217, §2, and E. Lapid & S. Rallis (2005), *Ann. of Math.*
**161**, 895–947, §2.

## Main declarations

* `UnitaryShimura.DoublingPullback.DoubledSpace.negHermitian`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.doubledHermitian`: the negated Hermitian space $-H$
  and split doubled Hermitian space $H^{\square} = (V \times V, h \oplus (-h))$, together with
  involutive negation, orthogonal-complement invariance, and induced rational forms
  `symmQForm_doubledHermitian`, `quadForm_doubledHermitian`, and `altQForm_doubledHermitian`.
* `UnitaryShimura.DoublingPullback.DoubledSpace.UnitaryAut`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.negUnitaryEquiv`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.doublingEmbed`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.doublingEmbed_injective`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.swapEquiv`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.doubledForm_swapEquiv`: the unitary automorphism
  group $\mathrm{U}(H)$, the injective doubling homomorphism
  $\mathrm{U}(H) \times \mathrm{U}(H) \hookrightarrow \mathrm{U}(H^{\square})$, and the swap
  anti-isometry on $V \times V$.
* `UnitaryShimura.DoublingPullback.DoubledSpace.diagSubspace`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.antiDiagSubspace`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.orthoCompl_diagSubspace`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.orthoCompl_antiDiagSubspace`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.isCompl_diagSubspace_antiDiagSubspace`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.polarizationEquiv`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.doubledForm_diag_antiDiag`: exact Lagrangian
  self-orthogonality $(\Delta^\pm)^\perp = \Delta^\pm$ in arbitrary dimension, direct-sum
  polarization $V \times V = \Delta^+ \oplus \Delta^-$, and nondegenerate cross-pairing.
* `UnitaryShimura.DoublingPullback.DoubledSpace.siegelParabolic`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.doublingEmbed_mem_siegelParabolic_iff`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.IsSkewHermitianEnd`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.preserves_doubledForm_siegelUnipotent_iff`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.siegelUnipotent`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.siegelLevi`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.levi_conj_siegelUnipotent`: the Siegel parabolic
  subgroup $P(\Delta^+)$, diagonal intersection $(\mathrm{U}(H) \times \mathrm{U}(H)) \cap
  P(\Delta^+) = \mathrm{U}(H)^\Delta$, skew-Hermitian parametrization of the Siegel unipotent
  radical, and normalization by Siegel Levi elements.
* `UnitaryShimura.DoublingPullback.DoubledSpace.sig11SkewOp`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.sig11SiegelUnipotent_ne_one`,
  `UnitaryShimura.DoublingPullback.DoubledSpace.not_preserves_doubledForm_siegelUnipotent_id`:
  concrete signature-$(1, 1)$ witnesses and hypothesis-sharpness counterexample over
  $\mathbb{Q}(\sqrt{-3})$.
-/

@[expose] public section

namespace UnitaryShimura.DoublingPullback.DoubledSpace

/-! ### Characteristic-Zero Scalar Helpers -/

section ScalarHelpers

private lemma two_ne_zero_in_field (K : Type*) [Field K] [Algebra ℚ K] : (2 : K) ≠ 0 := by
  have hinj : Function.Injective (algebraMap ℚ K) := (algebraMap ℚ K).injective
  have h2q : (2 : ℚ) ≠ 0 := by norm_num
  have hmap : algebraMap ℚ K (2 : ℚ) ≠ 0 := (map_ne_zero_iff _ hinj).mpr h2q
  simpa using hmap

private lemma inv_two_ne_zero_in_field (K : Type*) [Field K] [Algebra ℚ K] : (2 : K)⁻¹ ≠ 0 :=
  inv_ne_zero (two_ne_zero_in_field K)

private lemma half_add_half_smul (K : Type*) [Field K] [Algebra ℚ K]
    {V : Type*} [AddCommGroup V] [Module K V] (v : V) :
    (2 : K)⁻¹ • v + (2 : K)⁻¹ • v = v := by
  rw [← add_smul]
  have hsum : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero_in_field K
    field_simp [h2]
    ring
  rw [hsum]
  exact one_smul K v

end ScalarHelpers

/-! ### Negated and Doubled Hermitian Spaces -/

section NegatedAndDoubled
variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The negated Hermitian space $-H = (V, -h)$ associated to a Hermitian space $H = (V, h)$
(`\label{def:us-ds-doubled-hermitian}`). -/
def negHermitian (H : HermitianSpace K σ V) : HermitianSpace K σ V where
  form := -H.form
  symm x y := by
    change -H.form y x = σ (-H.form x y)
    rw [map_neg, H.symm x y]
  nondegenerate x hx :=
    H.nondegenerate x fun y ↦ neg_eq_zero.mp (hx y)

/-- Evaluation of the sesquilinear form of `negHermitian`
(`\label{prop:us-ds-doubled-forms}`). -/
@[scoped simp] theorem negHermitian_form (H : HermitianSpace K σ V) (x y : V) :
    (negHermitian H).form x y = -H.form x y := rfl

/-- Negating a Hermitian space twice recovers the original space: $-(-H) = H$
(`\label{prop:us-ds-doubled-forms}`). -/
@[scoped simp] theorem negHermitian_negHermitian (H : HermitianSpace K σ V) :
    negHermitian (negHermitian H) = H := by
  ext x y
  simp

/-- Negating the Hermitian form leaves orthogonal complements unchanged
(`\label{prop:us-ds-doubled-forms}`). -/
@[scoped simp] theorem orthoCompl_negHermitian (H : HermitianSpace K σ V) (W : Submodule K V) :
    (negHermitian H).orthoCompl W = H.orthoCompl W := by
  ext v
  simp only [HermitianSpace.mem_orthoCompl_iff, negHermitian_form, neg_eq_zero]

/-- The split doubled Hermitian space $H^{\square} = (V \times V, h \oplus (-h))$ with sesquilinear
form $h^{\square}((v_1, v_2), (w_1, w_2)) = h(v_1, w_1) - h(v_2, w_2)$
(`\label{def:us-ds-doubled-hermitian}`). -/
def doubledHermitian (H : HermitianSpace K σ V) : HermitianSpace K σ (V × V) where
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦ H.form x.1 y.1 - H.form x.2 y.2
          map_add' := fun y₁ y₂ ↦ by
            change H.form x.1 (y₁.1 + y₂.1) - H.form x.2 (y₁.2 + y₂.2) =
              (H.form x.1 y₁.1 - H.form x.2 y₁.2) + (H.form x.1 y₂.1 - H.form x.2 y₂.2)
            rw [map_add (H.form x.1), map_add (H.form x.2)]
            ring
          map_smul' := fun a y ↦ by
            change H.form x.1 (a • y.1) - H.form x.2 (a • y.2) =
              σ a * (H.form x.1 y.1 - H.form x.2 y.2)
            rw [H.form_smul_right, H.form_smul_right]
            ring }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        change H.form (x₁.1 + x₂.1) y.1 - H.form (x₁.2 + x₂.2) y.2 =
          (H.form x₁.1 y.1 - H.form x₁.2 y.2) + (H.form x₂.1 y.1 - H.form x₂.2 y.2)
        rw [map_add H.form, LinearMap.add_apply, map_add H.form, LinearMap.add_apply]
        ring
      map_smul' := fun a x ↦ by
        ext y
        change H.form (a • x.1) y.1 - H.form (a • x.2) y.2 =
          a * (H.form x.1 y.1 - H.form x.2 y.2)
        rw [H.form_smul_left, H.form_smul_left]
        ring }
  symm x y := by
    change H.form y.1 x.1 - H.form y.2 x.2 = σ (H.form x.1 y.1 - H.form x.2 y.2)
    rw [map_sub, H.symm x.1 y.1, H.symm x.2 y.2]
  nondegenerate x hx := by
    have hx1 : x.1 = 0 := H.nondegenerate x.1 fun y ↦ by
      have h0 : H.form x.1 y - H.form x.2 0 = 0 := hx (y, 0)
      rwa [H.form_zero_right, sub_zero] at h0
    have hx2 : x.2 = 0 := H.nondegenerate x.2 fun y ↦ by
      have h0 : H.form x.1 0 - H.form x.2 y = 0 := hx (0, y)
      rwa [H.form_zero_right, zero_sub, neg_eq_zero] at h0
    exact Prod.ext hx1 hx2

/-- Evaluation of the sesquilinear form on the doubled Hermitian space $H^{\square}$
(`\label{prop:us-ds-doubled-forms}`). -/
@[scoped simp] theorem doubledHermitian_form (H : HermitianSpace K σ V) (x y : V × V) :
    (doubledHermitian H).form x y = H.form x.1 y.1 - H.form x.2 y.2 := rfl

/-- Induced symmetric $\mathbb{Q}$-bilinear form on the doubled Hermitian space $H^{\square}$
(`\label{prop:us-ds-doubled-forms}`). -/
theorem symmQForm_doubledHermitian [Module ℚ V] [IsScalarTower ℚ K V]
    (H : HermitianSpace K σ V) (x y : V × V) :
    (doubledHermitian H).symmQForm x y = H.symmQForm x.1 y.1 - H.symmQForm x.2 y.2 := by
  rw [HermitianSpace.symmQForm_apply, HermitianSpace.symmQForm_apply]
  rw [HermitianSpace.symmQForm_apply, doubledHermitian_form]
  exact map_sub (Algebra.trace ℚ K) (H.form x.1 y.1) (H.form x.2 y.2)

/-- Induced $\mathbb{Q}$-quadratic form on the doubled Hermitian space $H^{\square}$
(`\label{prop:us-ds-doubled-forms}`). -/
theorem quadForm_doubledHermitian [Module ℚ V] [IsScalarTower ℚ K V]
    (H : HermitianSpace K σ V) (x : V × V) :
    (doubledHermitian H).quadForm x = H.quadForm x.1 - H.quadForm x.2 := by
  rw [HermitianSpace.quadForm_apply, HermitianSpace.quadForm_apply]
  rw [HermitianSpace.quadForm_apply, doubledHermitian_form, map_sub]
  ring

/-- Induced alternating $\mathbb{Q}$-bilinear form $e_\delta$ on the doubled Hermitian space
$H^{\square}$ (`\label{prop:us-ds-doubled-forms}`). -/
theorem altQForm_doubledHermitian [Module ℚ V] [IsScalarTower ℚ K V]
    (H : HermitianSpace K σ V) (δ : K) (x y : V × V) :
    (doubledHermitian H).altQForm δ x y = H.altQForm δ x.1 y.1 - H.altQForm δ x.2 y.2 := by
  rw [HermitianSpace.altQForm_apply, HermitianSpace.altQForm_apply]
  rw [HermitianSpace.altQForm_apply, doubledHermitian_form, sub_div]
  exact map_sub (Algebra.trace ℚ K) (H.form x.1 y.1 / δ) (H.form x.2 y.2 / δ)

end NegatedAndDoubled

/-! ### Unitary Automorphism Group and Doubling Product Embedding -/

section UnitaryAutSection
variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The unitary automorphism group $\mathrm{U}(H)$ of a Hermitian space $H = (V, h)$, consisting of
$K$-linear equivalences $g : V \simeq_K V$ preserving $h$ (`\label{def:us-ds-unitary-aut}`). -/
structure UnitaryAut (H : HermitianSpace K σ V) where
  /-- The underlying $K$-linear automorphism of $V$. -/
  equiv : V ≃ₗ[K] V
  /-- Preservation of the Hermitian sesquilinear form. -/
  map_form' : ∀ x y : V, H.form (equiv x) (equiv y) = H.form x y

namespace UnitaryAut

instance instFunLike (H : HermitianSpace K σ V) : FunLike (UnitaryAut H) V V where
  coe g := g.equiv
  coe_injective g₁ g₂ h := by
    cases g₁
    cases g₂
    congr
    exact LinearEquiv.ext (congrFun h)

/-- Extensionality for unitary automorphisms via pointwise evaluation on $V$. -/
@[ext] theorem ext {H : HermitianSpace K σ V} {g₁ g₂ : UnitaryAut H} (h : ∀ v : V, g₁ v = g₂ v) :
    g₁ = g₂ :=
  DFunLike.ext g₁ g₂ h

@[scoped simp] theorem coe_equiv {H : HermitianSpace K σ V} (g : UnitaryAut H) (v : V) :
    g.equiv v = g v := rfl

@[scoped simp] theorem mk_apply {H : HermitianSpace K σ V} (e : V ≃ₗ[K] V)
    (he : ∀ x y : V, H.form (e x) (e y) = H.form x y) (v : V) : (UnitaryAut.mk e he) v = e v := rfl

/-- Every $g \in \mathrm{U}(H)$ preserves the Hermitian form $H.\mathrm{form}$. -/
@[scoped simp] theorem map_form {H : HermitianSpace K σ V} (g : UnitaryAut H) (x y : V) :
    H.form (g x) (g y) = H.form x y := g.map_form' x y

instance instOne (H : HermitianSpace K σ V) : One (UnitaryAut H) where
  one := { equiv := LinearEquiv.refl K V, map_form' := fun _ _ ↦ rfl }

instance instInhabited (H : HermitianSpace K σ V) : Inhabited (UnitaryAut H) where default := 1

instance instMul (H : HermitianSpace K σ V) : Mul (UnitaryAut H) where
  mul g₁ g₂ :=
    { equiv := g₂.equiv.trans g₁.equiv
      map_form' := fun x y ↦ by
        change H.form (g₁ (g₂ x)) (g₁ (g₂ y)) = H.form x y
        rw [g₁.map_form, g₂.map_form] }

instance instInv (H : HermitianSpace K σ V) : Inv (UnitaryAut H) where
  inv g :=
    { equiv := g.equiv.symm
      map_form' := fun x y ↦ by
        have h := g.map_form (g.equiv.symm x) (g.equiv.symm y)
        change H.form (g.equiv (g.equiv.symm x)) (g.equiv (g.equiv.symm y)) = _ at h
        rw [g.equiv.apply_symm_apply, g.equiv.apply_symm_apply] at h
        exact h.symm }

@[scoped simp]
theorem one_apply {H : HermitianSpace K σ V} (v : V) : (1 : UnitaryAut H) v = v := rfl

@[scoped simp] theorem mul_apply {H : HermitianSpace K σ V} (g₁ g₂ : UnitaryAut H) (v : V) :
    (g₁ * g₂) v = g₁ (g₂ v) := rfl

@[scoped simp] theorem inv_apply {H : HermitianSpace K σ V} (g : UnitaryAut H) (v : V) :
    g⁻¹ v = g.equiv.symm v := rfl

@[scoped simp] theorem one_equiv (H : HermitianSpace K σ V) :
    (1 : UnitaryAut H).equiv = LinearEquiv.refl K V := rfl

@[scoped simp] theorem mul_equiv {H : HermitianSpace K σ V} (g₁ g₂ : UnitaryAut H) :
    (g₁ * g₂).equiv = g₂.equiv.trans g₁.equiv := rfl

@[scoped simp] theorem inv_equiv {H : HermitianSpace K σ V} (g : UnitaryAut H) :
    (g⁻¹).equiv = g.equiv.symm := rfl

instance instGroup (H : HermitianSpace K σ V) : Group (UnitaryAut H) where
  mul_assoc _ _ _ := UnitaryAut.ext fun _ ↦ rfl
  one_mul _ := UnitaryAut.ext fun _ ↦ rfl
  mul_one _ := UnitaryAut.ext fun _ ↦ rfl
  inv_mul_cancel g := UnitaryAut.ext fun v ↦ g.equiv.symm_apply_apply v

end UnitaryAut

/-- The identity unitary automorphism $\mathrm{id}_V \in \mathrm{U}(H)$
(`\label{def:us-ds-unitary-aut}`). -/
def idUnitaryAut (H : HermitianSpace K σ V) : UnitaryAut H := 1

@[scoped simp] theorem idUnitaryAut_eq_one (H : HermitianSpace K σ V) : idUnitaryAut H = 1 := rfl

/-- Scalar homothety $v \mapsto u \cdot v$ in $\mathrm{U}(H)$ associated to any norm-one element
$u \in K$ satisfying $u \cdot \sigma(u) = 1$ (`\label{def:us-ds-unitary-aut}`). -/
def scalarUnitaryAut (H : HermitianSpace K σ V) (u : K) (hu : u * σ u = 1) : UnitaryAut H where
  equiv :=
    { toFun := fun v ↦ u • v
      invFun := fun v ↦ σ u • v
      left_inv := fun v ↦ by
        change σ u • (u • v) = v
        rw [smul_smul, mul_comm, hu, one_smul]
      right_inv := fun v ↦ by
        change u • (σ u • v) = v
        rw [smul_smul, hu, one_smul]
      map_add' := fun x y ↦ smul_add u x y
      map_smul' := fun c x ↦ smul_comm u c x }
  map_form' x y := by
    change H.form (u • x) (u • y) = H.form x y
    rw [H.form_smul_left, H.form_smul_right, ← mul_assoc, hu, one_mul]

@[scoped simp] theorem scalarUnitaryAut_apply (H : HermitianSpace K σ V) (u : K) (hu : u * σ u = 1)
    (v : V) :
    scalarUnitaryAut H u hu v = u • v := rfl

/-- Canonical group isomorphism $\mathrm{U}(H) \simeq_* \mathrm{U}(-H)$ acting identically on $V$
(`\label{def:us-ds-unitary-aut}`). -/
def negUnitaryEquiv (H : HermitianSpace K σ V) :
    UnitaryAut H ≃* UnitaryAut (negHermitian H) where
  toFun g :=
    { equiv := g.equiv
      map_form' := fun x y ↦ by
        rw [negHermitian_form, negHermitian_form, g.coe_equiv, g.coe_equiv, g.map_form] }
  invFun g :=
    { equiv := g.equiv
      map_form' := fun x y ↦ by
        have h := g.map_form x y
        rw [negHermitian_form, negHermitian_form] at h
        exact neg_inj.mp h }
  left_inv _ := UnitaryAut.ext fun _ ↦ rfl
  right_inv _ := UnitaryAut.ext fun _ ↦ rfl
  map_mul' _ _ := UnitaryAut.ext fun _ ↦ rfl

@[scoped simp] theorem negUnitaryEquiv_apply (H : HermitianSpace K σ V) (g : UnitaryAut H) (v : V) :
    negUnitaryEquiv H g v = g v := rfl

/-- The doubling product embedding
$\iota_H : \mathrm{U}(H) \times \mathrm{U}(H) \to_* \mathrm{U}(H^{\square})$ sending
$(g_1, g_2)$ to $(v_1, v_2) \mapsto (g_1 v_1, g_2 v_2)$ (`\label{def:us-ds-unitary-aut}`). -/
def doublingEmbed (H : HermitianSpace K σ V) :
    UnitaryAut H × UnitaryAut H →* UnitaryAut (doubledHermitian H) where
  toFun g :=
    { equiv := g.1.equiv.prodCongr g.2.equiv
      map_form' := fun x y ↦ by
        rw [doubledHermitian_form, doubledHermitian_form]
        change H.form (g.1 x.1) (g.1 y.1) - H.form (g.2 x.2) (g.2 y.2) =
          H.form x.1 y.1 - H.form x.2 y.2
        rw [g.1.map_form, g.2.map_form] }
  map_one' := UnitaryAut.ext fun _ ↦ rfl
  map_mul' _ _ := UnitaryAut.ext fun _ ↦ rfl

@[scoped simp]
theorem doublingEmbed_apply (H : HermitianSpace K σ V) (g : UnitaryAut H × UnitaryAut H)
    (x : V × V) :
    doublingEmbed H g x = (g.1 x.1, g.2 x.2) := rfl

/-- The doubling product homomorphism $\iota_H : \mathrm{U}(H) \times \mathrm{U}(H) \to
\mathrm{U}(H^{\square})$ is injective (`\label{prop:us-ds-doubling-embed}`). -/
theorem doublingEmbed_injective (H : HermitianSpace K σ V) :
    Function.Injective (doublingEmbed H) := by
  rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ heq
  apply Prod.ext
  · exact UnitaryAut.ext fun v ↦ congrArg (fun f : UnitaryAut (doubledHermitian H) ↦ (f (v, 0)).1)
      heq
  · exact UnitaryAut.ext fun v ↦ congrArg (fun f : UnitaryAut (doubledHermitian H) ↦ (f (0, v)).2)
      heq

end UnitaryAutSection

section SwapSection

/-- The coordinate swap $K$-linear equivalence $\tau(v_1, v_2) = (v_2, v_1)$ on $V \times V$
(`\label{def:us-ds-unitary-aut}`). -/
def swapEquiv (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (V × V) ≃ₗ[K] (V × V) where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv _ := Prod.ext rfl rfl
  right_inv _ := Prod.ext rfl rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp] theorem swapEquiv_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (x : V × V) :
    swapEquiv K V x = (x.2, x.1) := rfl

/-- The coordinate swap equivalence is self-inverse (`\label{prop:us-ds-doubling-embed}`). -/
@[scoped simp] theorem swapEquiv_symm (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (swapEquiv K V).symm = swapEquiv K V := rfl

/-- The coordinate swap is an anti-isometry of the doubled Hermitian space:
$h^{\square}(\tau(x), \tau(y)) = -h^{\square}(x, y)$ (`\label{prop:us-ds-doubling-embed}`). -/
theorem doubledForm_swapEquiv {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
    {V : Type*} [AddCommGroup V] [Module K V] (H : HermitianSpace K σ V) (x y : V × V) :
    (doubledHermitian H).form (swapEquiv K V x) (swapEquiv K V y) =
      -(doubledHermitian H).form x y := by
  rw [doubledHermitian_form, doubledHermitian_form, swapEquiv_apply, swapEquiv_apply]
  ring

end SwapSection

/-! ### Diagonal and Anti-Diagonal Maximal Isotropic Polarizations -/

section Polarizations

/-- The diagonal subspace $\Delta^+ = \{(v, v) \mid v \in V\} \le V \times V$
(`\label{def:us-ds-polarizations}`). -/
def diagSubspace (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Submodule K (V × V) where
  carrier := {x : V × V | x.1 = x.2}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change x.1 + y.1 = x.2 + y.2
    rw [hx, hy]
  smul_mem' c {x} hx := by
    change c • x.1 = c • x.2
    rw [hx]

@[scoped simp] theorem mem_diagSubspace_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x : V × V} :
    x ∈ diagSubspace K V ↔ x.1 = x.2 := Iff.rfl

/-- The anti-diagonal subspace $\Delta^- = \{(v, -v) \mid v \in V\} \le V \times V$
(`\label{def:us-ds-polarizations}`). -/
def antiDiagSubspace (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Submodule K (V × V) where
  carrier := {x : V × V | x.2 = -x.1}
  zero_mem' := neg_zero.symm
  add_mem' {x y} hx hy := by
    change x.2 + y.2 = -(x.1 + y.1)
    rw [hx, hy]
    abel
  smul_mem' c {x} hx := by
    change c • x.2 = -(c • x.1)
    rw [hx, smul_neg]

@[scoped simp]
theorem mem_antiDiagSubspace_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x : V × V} :
    x ∈ antiDiagSubspace K V ↔ x.2 = -x.1 := Iff.rfl

/-- Explicit polarization coordinate equivalence $\Phi(u, w) = (u + w, u - w)$ with inverse
$(x_1, x_2) \mapsto (\frac{1}{2}(x_1 + x_2), \frac{1}{2}(x_1 - x_2))$
(`\label{def:us-ds-polarizations}`). -/
def polarizationEquiv (K V : Type*) [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V] :
    (V × V) ≃ₗ[K] (V × V) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  invFun x := ((2 : K)⁻¹ • (x.1 + x.2), (2 : K)⁻¹ • (x.1 - x.2))
  left_inv p := by
    apply Prod.ext
    · change (2 : K)⁻¹ • ((p.1 + p.2) + (p.1 - p.2)) = p.1
      rw [show (p.1 + p.2) + (p.1 - p.2) = p.1 + p.1 by abel, smul_add]
      exact half_add_half_smul K p.1
    · change (2 : K)⁻¹ • ((p.1 + p.2) - (p.1 - p.2)) = p.2
      rw [show (p.1 + p.2) - (p.1 - p.2) = p.2 + p.2 by abel, smul_add]
      exact half_add_half_smul K p.2
  right_inv x := by
    apply Prod.ext
    · change (2 : K)⁻¹ • (x.1 + x.2) + (2 : K)⁻¹ • (x.1 - x.2) = x.1
      rw [← smul_add, show (x.1 + x.2) + (x.1 - x.2) = x.1 + x.1 by abel, smul_add]
      exact half_add_half_smul K x.1
    · change (2 : K)⁻¹ • (x.1 + x.2) - (2 : K)⁻¹ • (x.1 - x.2) = x.2
      rw [← smul_sub, show (x.1 + x.2) - (x.1 - x.2) = x.2 + x.2 by abel, smul_add]
      exact half_add_half_smul K x.2
  map_add' p q := by
    apply Prod.ext
    · change (p.1 + q.1) + (p.2 + q.2) = (p.1 + p.2) + (q.1 + q.2)
      abel
    · change (p.1 + q.1) - (p.2 + q.2) = (p.1 - p.2) + (q.1 - q.2)
      abel
  map_smul' c p := Prod.ext (smul_add c p.1 p.2).symm (smul_sub c p.1 p.2).symm

@[scoped simp] theorem polarizationEquiv_apply {K V : Type*} [Field K] [Algebra ℚ K]
    [AddCommGroup V] [Module K V] (p : V × V) :
    polarizationEquiv K V p = (p.1 + p.2, p.1 - p.2) := rfl

@[scoped simp] theorem polarizationEquiv_symm_apply {K V : Type*} [Field K] [Algebra ℚ K]
    [AddCommGroup V] [Module K V] (x : V × V) :
    (polarizationEquiv K V).symm x = ((2 : K)⁻¹ • (x.1 + x.2), (2 : K)⁻¹ • (x.1 - x.2)) := rfl

private lemma eq_of_sum_and_sub_eq (K : Type*) [Field K] [Algebra ℚ K]
    {V : Type*} [AddCommGroup V] [Module K V] {x y : V × V}
    (hsum : x.1 + x.2 = y.1 + y.2) (hsub : x.1 - x.2 = y.1 - y.2) :
    x = y := by
  apply (polarizationEquiv K V).symm.injective
  rw [polarizationEquiv_symm_apply, polarizationEquiv_symm_apply, hsum, hsub]

end Polarizations

section LagrangianTheorems
variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Total isotropy of the diagonal subspace $\Delta^+$ for $H^{\square}$
(`\label{thm:us-ds-lagrangian-polarization}`). -/
theorem doubledForm_eq_zero_of_mem_diagSubspace (H : HermitianSpace K σ V)
    {x y : V × V} (hx : x ∈ diagSubspace K V) (hy : y ∈ diagSubspace K V) :
    (doubledHermitian H).form x y = 0 := by
  rw [mem_diagSubspace_iff] at hx hy
  rw [doubledHermitian_form, hx, hy, sub_self]

/-- Total isotropy of the anti-diagonal subspace $\Delta^-$ for $H^{\square}$
(`\label{thm:us-ds-lagrangian-polarization}`). -/
theorem doubledForm_eq_zero_of_mem_antiDiagSubspace (H : HermitianSpace K σ V)
    {x y : V × V} (hx : x ∈ antiDiagSubspace K V) (hy : y ∈ antiDiagSubspace K V) :
    (doubledHermitian H).form x y = 0 := by
  rw [mem_antiDiagSubspace_iff] at hx hy
  rw [doubledHermitian_form, hx, hy]
  rw [map_neg H.form, LinearMap.neg_apply, map_neg (H.form x.1), neg_neg, sub_self]

/-- Exact Lagrangian self-orthogonality $(\Delta^+)^\perp = \Delta^+$ in arbitrary dimension
(`\label{thm:us-ds-lagrangian-polarization}`). -/
@[scoped simp] theorem orthoCompl_diagSubspace (H : HermitianSpace K σ V) :
    (doubledHermitian H).orthoCompl (diagSubspace K V) = diagSubspace K V := by
  ext x
  rw [HermitianSpace.mem_orthoCompl_iff, mem_diagSubspace_iff]
  constructor
  · intro hx
    have hdiff : x.1 - x.2 = 0 := H.nondegenerate_right fun v ↦ by
      have h0 : H.form v x.1 - H.form v x.2 = 0 := hx (v, v) rfl
      rw [map_sub (H.form v)]
      exact h0
    exact sub_eq_zero.mp hdiff
  · intro hx w hw
    exact doubledForm_eq_zero_of_mem_diagSubspace H hw hx

/-- Exact Lagrangian self-orthogonality $(\Delta^-)^\perp = \Delta^-$ in arbitrary dimension
(`\label{thm:us-ds-lagrangian-polarization}`). -/
@[scoped simp] theorem orthoCompl_antiDiagSubspace (H : HermitianSpace K σ V) :
    (doubledHermitian H).orthoCompl (antiDiagSubspace K V) = antiDiagSubspace K V := by
  ext x
  rw [HermitianSpace.mem_orthoCompl_iff, mem_antiDiagSubspace_iff]
  constructor
  · intro hx
    have hsum : x.1 + x.2 = 0 := H.nondegenerate_right fun v ↦ by
      have h0 : H.form v x.1 - H.form (-v) x.2 = 0 := hx (v, -v) rfl
      rw [map_neg H.form, LinearMap.neg_apply, sub_neg_eq_add] at h0
      rw [map_add (H.form v)]
      exact h0
    exact eq_neg_of_add_eq_zero_right hsum
  · intro hx w hw
    exact doubledForm_eq_zero_of_mem_antiDiagSubspace H hw hx

/-- Direct-sum polarization splitting $V \times V = \Delta^+ \oplus \Delta^-$
(`\label{thm:us-ds-lagrangian-polarization}`). -/
theorem isCompl_diagSubspace_antiDiagSubspace :
    IsCompl (diagSubspace K V) (antiDiagSubspace K V) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hx₁, hx₂⟩
    rw [mem_diagSubspace_iff] at hx₁
    rw [mem_antiDiagSubspace_iff] at hx₂
    have h2x : (2 : K) • x.1 = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (hx₁.trans hx₂)
    have hx₁0 : x.1 = 0 := (smul_eq_zero.mp h2x).resolve_left (two_ne_zero_in_field K)
    have hx₂0 : x.2 = 0 := hx₁.symm.trans hx₁0
    rw [Submodule.mem_bot]
    exact Prod.ext hx₁0 hx₂0
  · rw [eq_top_iff]
    rintro x -
    let u : V := (2 : K)⁻¹ • (x.1 + x.2)
    let w : V := (2 : K)⁻¹ • (x.1 - x.2)
    have hu : (u, u) ∈ diagSubspace K V := rfl
    have hw : (w, -w) ∈ antiDiagSubspace K V := rfl
    have hx_eq : x = (u, u) + (w, -w) := by
      have hpol := (polarizationEquiv K V).apply_symm_apply x
      rw [polarizationEquiv_symm_apply, polarizationEquiv_apply] at hpol
      rw [Prod.mk_add_mk, ← sub_eq_add_neg]
      exact hpol.symm
    rw [hx_eq]
    exact Submodule.add_mem_sup hu hw

/-- Cross-pairing formula $h^{\square}((v, v), (w, -w)) = 2 h(v, w)$ between $\Delta^+$ and
$\Delta^-$ (`\label{thm:us-ds-lagrangian-polarization}`). -/
theorem doubledForm_diag_antiDiag (H : HermitianSpace K σ V) (v w : V) :
    (doubledHermitian H).form (v, v) (w, -w) = 2 * H.form v w := by
  rw [doubledHermitian_form, map_neg (H.form v), sub_neg_eq_add, two_mul]

/-- Nondegeneracy of the cross-pairing between $\Delta^+$ and $\Delta^-$
(`\label{thm:us-ds-lagrangian-polarization}`). -/
theorem eq_zero_of_forall_doubledForm_antiDiag_eq_zero (H : HermitianSpace K σ V) {v : V}
    (hv : ∀ w : V, (doubledHermitian H).form (v, v) (w, -w) = 0) :
    v = 0 :=
  H.nondegenerate v fun w ↦ by
    have h0 : 2 * H.form v w = 0 := by
      rw [← doubledForm_diag_antiDiag H v w]
      exact hv w
    exact (mul_eq_zero.mp h0).resolve_left (two_ne_zero_in_field K)

/-- Polarization expansion of $h^{\square}(x, y)$ in sum-and-difference coordinates
(`\label{thm:us-ds-lagrangian-polarization}`). -/
theorem doubledForm_polarization (H : HermitianSpace K σ V) (x y : V × V) :
    (doubledHermitian H).form x y =
      (2 : K)⁻¹ * H.form (x.1 + x.2) (y.1 - y.2) +
        (2 : K)⁻¹ * H.form (x.1 - x.2) (y.1 + y.2) := by
  rw [doubledHermitian_form]
  rw [map_add H.form, LinearMap.add_apply, map_sub (H.form x.1), map_sub (H.form x.2)]
  rw [map_sub H.form, LinearMap.sub_apply, map_add (H.form x.1), map_add (H.form x.2)]
  have h2 : (2 : K) ≠ 0 := two_ne_zero_in_field K
  field_simp [h2]
  ring

end LagrangianTheorems

/-! ### Siegel Parabolic Subgroup, Skew-Hermitian Operators, and Unipotent Radical -/

section SiegelParabolicSection
variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The Siegel parabolic subgroup $P(\Delta^+) \le \mathrm{U}(H^{\square})$ stabilizing the
diagonal Lagrangian subspace $\Delta^+$ (`\label{def:us-ds-siegel-parabolic}`). -/
def siegelParabolic (H : HermitianSpace K σ V) : Subgroup (UnitaryAut (doubledHermitian H)) where
  carrier := {g | Submodule.map g.equiv.toLinearMap (diagSubspace K V) = diagSubspace K V}
  one_mem' := Submodule.map_id (diagSubspace K V)
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change Submodule.map (g₁.equiv.toLinearMap.comp g₂.equiv.toLinearMap) (diagSubspace K V) =
      diagSubspace K V
    rw [Submodule.map_comp, hg₂, hg₁]
  inv_mem' {g} hg := by
    change Submodule.map g.equiv.symm.toLinearMap (diagSubspace K V) = diagSubspace K V
    have hmap := congrArg (Submodule.map g.equiv.symm.toLinearMap) hg
    rw [← Submodule.map_comp] at hmap
    have hcomp : g.equiv.symm.toLinearMap.comp g.equiv.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact g.equiv.symm_apply_apply x
    rw [hcomp, Submodule.map_id] at hmap
    exact hmap.symm

@[scoped simp] theorem mem_siegelParabolic_iff (H : HermitianSpace K σ V)
    {g : UnitaryAut (doubledHermitian H)} :
    g ∈ siegelParabolic H ↔
      Submodule.map g.equiv.toLinearMap (diagSubspace K V) = diagSubspace K V := Iff.rfl

/-- **Diagonal intersection identity**: $(\mathrm{U}(H) \times \mathrm{U}(H)) \cap P(\Delta^+) =
\mathrm{U}(H)^\Delta$ (`\label{thm:us-ds-diag-intersection}`). -/
theorem doublingEmbed_mem_siegelParabolic_iff (H : HermitianSpace K σ V)
    (g₁ g₂ : UnitaryAut H) :
    doublingEmbed H (g₁, g₂) ∈ siegelParabolic H ↔ g₁ = g₂ := by
  rw [mem_siegelParabolic_iff]
  constructor
  · intro hmap
    apply UnitaryAut.ext
    intro v
    have hv_mem : (g₁ v, g₂ v) ∈
        Submodule.map (doublingEmbed H (g₁, g₂)).equiv.toLinearMap (diagSubspace K V) :=
      ⟨(v, v), rfl, rfl⟩
    rw [hmap, mem_diagSubspace_iff] at hv_mem
    exact hv_mem
  · rintro rfl
    ext x
    rw [Submodule.mem_map, mem_diagSubspace_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change g₁ y.1 = g₁ y.2
      rw [mem_diagSubspace_iff.mp hy]
    · intro hx
      refine ⟨(g₁.equiv.symm x.1, g₁.equiv.symm x.1), rfl, ?_⟩
      apply Prod.ext
      · exact g₁.equiv.apply_symm_apply x.1
      · rw [← hx]
        exact g₁.equiv.apply_symm_apply x.1

/-- Predicate that a $K$-linear endomorphism $S \in \mathrm{End}_K(V)$ is skew-Hermitian with
respect to $H$: $h(S x, y) + h(x, S y) = 0$ for all $x, y \in V$
(`\label{def:us-ds-siegel-parabolic}`). -/
def IsSkewHermitianEnd (H : HermitianSpace K σ V) (S : V →ₗ[K] V) : Prop :=
  ∀ x y : V, H.form (S x) y + H.form x (S y) = 0

/-- The zero endomorphism is skew-Hermitian (`\label{lem:us-ds-skew-hermitian}`). -/
theorem isSkewHermitianEnd_zero (H : HermitianSpace K σ V) :
    IsSkewHermitianEnd H 0 := fun _ _ ↦ by simp

/-- Skew-Hermitian endomorphisms are closed under addition (`\label{lem:us-ds-skew-hermitian}`). -/
theorem IsSkewHermitianEnd.add {H : HermitianSpace K σ V} {S₁ S₂ : V →ₗ[K] V}
    (h₁ : IsSkewHermitianEnd H S₁) (h₂ : IsSkewHermitianEnd H S₂) :
    IsSkewHermitianEnd H (S₁ + S₂) := fun x y ↦ by
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add H.form, LinearMap.add_apply]
  rw [map_add (H.form x)]
  linear_combination h₁ x y + h₂ x y

/-- Skew-Hermitian endomorphisms are closed under negation (`\label{lem:us-ds-skew-hermitian}`). -/
theorem IsSkewHermitianEnd.neg {H : HermitianSpace K σ V} {S : V →ₗ[K] V}
    (hS : IsSkewHermitianEnd H S) :
    IsSkewHermitianEnd H (-S) := fun x y ↦ by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg H.form, LinearMap.neg_apply]
  rw [map_neg (H.form x)]
  linear_combination -hS x y

/-- Any trace-zero scalar multiple $\delta \cdot \mathrm{id}_V$ with $\sigma(\delta) = -\delta$ is
skew-Hermitian (`\label{lem:us-ds-skew-hermitian}`). -/
theorem isSkewHermitianEnd_smul_id (H : HermitianSpace K σ V) {δ : K} (hδ : σ δ = -δ) :
    IsSkewHermitianEnd H (δ • LinearMap.id) := fun x y ↦ by
  rw [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [H.form_smul_left, H.form_smul_right, hδ]
  ring

private lemma form_right_adjoint {H : HermitianSpace K σ V} {a aStar : V →ₗ[K] V}
    (hadj : ∀ x y : V, H.form (a x) y = H.form x (aStar y)) (x y : V) :
    H.form x (a y) = H.form (aStar x) y := by
  rw [H.symm (a y) x, hadj y x, ← H.symm y (aStar x)]

/-- For any pair of endomorphisms $(a, a^*)$ satisfying $h(a x, y) = h(x, a^* y)$, the difference
$a - a^*$ is skew-Hermitian (`\label{lem:us-ds-skew-hermitian}`). -/
theorem isSkewHermitianEnd_sub_adjoint (H : HermitianSpace K σ V) (a aStar : V →ₗ[K] V)
    (hadj : ∀ x y : V, H.form (a x) y = H.form x (aStar y)) :
    IsSkewHermitianEnd H (a - aStar) := fun x y ↦ by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub H.form, LinearMap.sub_apply]
  rw [map_sub (H.form x), hadj x y, form_right_adjoint hadj x y]
  ring

/-- Congruence $a \circ S \circ a^*$ preserves skew-Hermiticity whenever $a^*$ is the Hermitian
adjoint of $a$ (`\label{lem:us-ds-skew-hermitian}`). -/
theorem isSkewHermitianEnd_conj_adjoint (H : HermitianSpace K σ V) (a aStar : V →ₗ[K] V)
    (hadj : ∀ x y : V, H.form (a x) y = H.form x (aStar y)) {S : V →ₗ[K] V}
    (hS : IsSkewHermitianEnd H S) :
    IsSkewHermitianEnd H ((a.comp S).comp aStar) := fun x y ↦ by
  simp only [LinearMap.comp_apply]
  rw [hadj (S (aStar x)) y, form_right_adjoint hadj x (S (aStar y))]
  exact hS (aStar x) (aStar y)

/-- The underlying $K$-linear Siegel shear endomorphism
$n_S(x_1, x_2) = (x_1 + \frac{1}{2} S(x_1 - x_2), x_2 + \frac{1}{2} S(x_1 - x_2))$
(`\label{def:us-ds-siegel-parabolic}`). -/
def siegelUnipotentLinear (H : HermitianSpace K σ V) (S : V →ₗ[K] V) :
    (V × V) →ₗ[K] (V × V) where
  toFun x := (x.1 + (2 : K)⁻¹ • S (x.1 - x.2), x.2 + (2 : K)⁻¹ • S (x.1 - x.2))
  map_add' x y := by
    let _ := H
    have hdiff : (x.1 + y.1) - (x.2 + y.2) = (x.1 - x.2) + (y.1 - y.2) := by abel
    apply Prod.ext
    · change (x.1 + y.1) + (2 : K)⁻¹ • S ((x.1 + y.1) - (x.2 + y.2)) =
        (x.1 + (2 : K)⁻¹ • S (x.1 - x.2)) + (y.1 + (2 : K)⁻¹ • S (y.1 - y.2))
      rw [hdiff, map_add S, smul_add]
      abel
    · change (x.2 + y.2) + (2 : K)⁻¹ • S ((x.1 + y.1) - (x.2 + y.2)) =
        (x.2 + (2 : K)⁻¹ • S (x.1 - x.2)) + (y.2 + (2 : K)⁻¹ • S (y.1 - y.2))
      rw [hdiff, map_add S, smul_add]
      abel
  map_smul' c x := by
    have hdiff : c • x.1 - c • x.2 = c • (x.1 - x.2) := (smul_sub c x.1 x.2).symm
    apply Prod.ext
    · change c • x.1 + (2 : K)⁻¹ • S (c • x.1 - c • x.2) =
        c • (x.1 + (2 : K)⁻¹ • S (x.1 - x.2))
      rw [hdiff, map_smul S, smul_comm (2 : K)⁻¹ c, smul_add]
    · change c • x.2 + (2 : K)⁻¹ • S (c • x.1 - c • x.2) =
        c • (x.2 + (2 : K)⁻¹ • S (x.1 - x.2))
      rw [hdiff, map_smul S, smul_comm (2 : K)⁻¹ c, smul_add]

@[scoped simp] theorem siegelUnipotentLinear_apply (H : HermitianSpace K σ V) (S : V →ₗ[K] V)
    (x : V × V) :
    siegelUnipotentLinear H S x =
      (x.1 + (2 : K)⁻¹ • S (x.1 - x.2), x.2 + (2 : K)⁻¹ • S (x.1 - x.2)) := rfl

private lemma siegelUnipotentLinear_sub_coords (H : HermitianSpace K σ V) (S : V →ₗ[K] V)
    (x : V × V) :
    (siegelUnipotentLinear H S x).1 - (siegelUnipotentLinear H S x).2 = x.1 - x.2 := by
  rw [siegelUnipotentLinear_apply]
  dsimp only
  abel

private lemma siegelUnipotentLinear_add_coords (H : HermitianSpace K σ V) (S : V →ₗ[K] V)
    (x : V × V) :
    (siegelUnipotentLinear H S x).1 + (siegelUnipotentLinear H S x).2 =
      (x.1 + x.2) + S (x.1 - x.2) := by
  rw [siegelUnipotentLinear_apply]
  dsimp only
  rw [show (x.1 + (2 : K)⁻¹ • S (x.1 - x.2)) + (x.2 + (2 : K)⁻¹ • S (x.1 - x.2)) =
    (x.1 + x.2) + ((2 : K)⁻¹ • S (x.1 - x.2) + (2 : K)⁻¹ • S (x.1 - x.2)) by abel]
  rw [half_add_half_smul K]

private lemma siegelUnipotentLinear_comp (H : HermitianSpace K σ V) (S₁ S₂ : V →ₗ[K] V)
    (x : V × V) :
    siegelUnipotentLinear H S₁ (siegelUnipotentLinear H S₂ x) =
      siegelUnipotentLinear H (S₁ + S₂) x := by
  have hsub := siegelUnipotentLinear_sub_coords H S₂ x
  apply Prod.ext
  · change (siegelUnipotentLinear H S₂ x).1 +
        (2 : K)⁻¹ • S₁ ((siegelUnipotentLinear H S₂ x).1 - (siegelUnipotentLinear H S₂ x).2) =
      x.1 + (2 : K)⁻¹ • (S₁ (x.1 - x.2) + S₂ (x.1 - x.2))
    rw [hsub, siegelUnipotentLinear_apply, smul_add]
    dsimp only
    abel
  · change (siegelUnipotentLinear H S₂ x).2 +
        (2 : K)⁻¹ • S₁ ((siegelUnipotentLinear H S₂ x).1 - (siegelUnipotentLinear H S₂ x).2) =
      x.2 + (2 : K)⁻¹ • (S₁ (x.1 - x.2) + S₂ (x.1 - x.2))
    rw [hsub, siegelUnipotentLinear_apply, smul_add]
    dsimp only
    abel

private lemma siegelUnipotentLinear_zero_apply (H : HermitianSpace K σ V) (x : V × V) :
    siegelUnipotentLinear H 0 x = x := by
  rw [siegelUnipotentLinear_apply]
  simp

/-- Exact sesquilinear defect formula for `siegelUnipotentLinear` on $H^{\square}$
(`\label{thm:us-ds-siegel-unipotent}`). -/
theorem doubledForm_siegelUnipotentLinear (H : HermitianSpace K σ V) (S : V →ₗ[K] V)
    (x y : V × V) :
    (doubledHermitian H).form (siegelUnipotentLinear H S x) (siegelUnipotentLinear H S y) =
      (doubledHermitian H).form x y +
        (2 : K)⁻¹ * (H.form (S (x.1 - x.2)) (y.1 - y.2) +
          H.form (x.1 - x.2) (S (y.1 - y.2))) := by
  rw [doubledForm_polarization H (siegelUnipotentLinear H S x) (siegelUnipotentLinear H S y)]
  rw [siegelUnipotentLinear_add_coords, siegelUnipotentLinear_sub_coords]
  rw [siegelUnipotentLinear_add_coords, siegelUnipotentLinear_sub_coords]
  rw [map_add H.form, LinearMap.add_apply, map_add (H.form (x.1 - x.2))]
  rw [doubledForm_polarization H x y]
  ring

/-- The Siegel shear `siegelUnipotentLinear H S` preserves $h^{\square}$ if and only if $S$ is
skew-Hermitian (`\label{thm:us-ds-siegel-unipotent}`). -/
theorem preserves_doubledForm_siegelUnipotent_iff (H : HermitianSpace K σ V) (S : V →ₗ[K] V) :
    (∀ x y : V × V,
        (doubledHermitian H).form (siegelUnipotentLinear H S x)
          (siegelUnipotentLinear H S y) = (doubledHermitian H).form x y) ↔
      IsSkewHermitianEnd H S := by
  constructor
  · intro hpres u v
    have huv := hpres (u, 0) (v, 0)
    rw [doubledForm_siegelUnipotentLinear] at huv
    simp only [sub_zero] at huv
    have hmul : (2 : K)⁻¹ * (H.form (S u) v + H.form u (S v)) = 0 := by
      linear_combination huv
    exact (mul_eq_zero.mp hmul).resolve_left (inv_two_ne_zero_in_field K)
  · intro hS x y
    rw [doubledForm_siegelUnipotentLinear, hS (x.1 - x.2) (y.1 - y.2), mul_zero, add_zero]

/-- The Siegel unipotent element $n_S \in \mathrm{U}(H^{\square})$ associated to a skew-Hermitian
operator $S \in \mathrm{End}_K(V)$ (`\label{thm:us-ds-siegel-unipotent}`). -/
def siegelUnipotent (H : HermitianSpace K σ V) (S : V →ₗ[K] V) (hS : IsSkewHermitianEnd H S) :
    UnitaryAut (doubledHermitian H) where
  equiv :=
    { toLinearMap := siegelUnipotentLinear H S
      invFun := siegelUnipotentLinear H (-S)
      left_inv := fun x ↦ by
        change siegelUnipotentLinear H (-S) (siegelUnipotentLinear H S x) = x
        rw [siegelUnipotentLinear_comp, neg_add_cancel]
        exact siegelUnipotentLinear_zero_apply H x
      right_inv := fun x ↦ by
        change siegelUnipotentLinear H S (siegelUnipotentLinear H (-S) x) = x
        rw [siegelUnipotentLinear_comp, add_neg_cancel]
        exact siegelUnipotentLinear_zero_apply H x }
  map_form' := (preserves_doubledForm_siegelUnipotent_iff H S).mpr hS

@[scoped simp] theorem siegelUnipotent_apply (H : HermitianSpace K σ V) (S : V →ₗ[K] V)
    (hS : IsSkewHermitianEnd H S) (x : V × V) :
    siegelUnipotent H S hS x =
      (x.1 + (2 : K)⁻¹ • S (x.1 - x.2), x.2 + (2 : K)⁻¹ • S (x.1 - x.2)) := rfl

/-- Every Siegel unipotent element fixes $\Delta^+$ pointwise
(`\label{thm:us-ds-siegel-unipotent}`). -/
theorem siegelUnipotent_apply_diag (H : HermitianSpace K σ V) (S : V →ₗ[K] V)
    (hS : IsSkewHermitianEnd H S) (v : V) :
    siegelUnipotent H S hS (v, v) = (v, v) := by
  rw [siegelUnipotent_apply]
  simp

/-- Every Siegel unipotent element lies in the Siegel parabolic subgroup $P(\Delta^+)$
(`\label{thm:us-ds-siegel-unipotent}`). -/
theorem siegelUnipotent_mem_siegelParabolic (H : HermitianSpace K σ V) (S : V →ₗ[K] V)
    (hS : IsSkewHermitianEnd H S) :
    siegelUnipotent H S hS ∈ siegelParabolic H := by
  rw [mem_siegelParabolic_iff]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hx_eq : x.1 = x.2 := hx
    have hfix : siegelUnipotent H S hS x = x := by
      have hx_pair : x = (x.1, x.1) := Prod.ext rfl hx_eq.symm
      rw [hx_pair]
      exact siegelUnipotent_apply_diag H S hS x.1
    change (siegelUnipotent H S hS x).1 = (siegelUnipotent H S hS x).2
    rw [hfix]
    exact hx_eq
  · intro x hx
    have hx_eq : x.1 = x.2 := hx
    refine ⟨x, hx, ?_⟩
    have hx_pair : x = (x.1, x.1) := Prod.ext rfl hx_eq.symm
    change siegelUnipotent H S hS x = x
    rw [hx_pair]
    exact siegelUnipotent_apply_diag H S hS x.1

/-- At $S = 0$, the Siegel unipotent element is the identity in $\mathrm{U}(H^{\square})$
(`\label{thm:us-ds-siegel-unipotent}`). -/
@[scoped simp] theorem siegelUnipotent_zero (H : HermitianSpace K σ V) :
    siegelUnipotent H 0 (isSkewHermitianEnd_zero H) = 1 :=
  UnitaryAut.ext fun x ↦ siegelUnipotentLinear_zero_apply H x

/-- Additivity of the Siegel unipotent radical parametrization:
$n_{S_1 + S_2} = n_{S_1} \cdot n_{S_2}$ (`\label{thm:us-ds-siegel-unipotent}`). -/
theorem siegelUnipotent_add (H : HermitianSpace K σ V) {S₁ S₂ : V →ₗ[K] V}
    (hS₁ : IsSkewHermitianEnd H S₁) (hS₂ : IsSkewHermitianEnd H S₂) :
    siegelUnipotent H (S₁ + S₂) (hS₁.add hS₂) =
      siegelUnipotent H S₁ hS₁ * siegelUnipotent H S₂ hS₂ :=
  UnitaryAut.ext fun x ↦ (siegelUnipotentLinear_comp H S₁ S₂ x).symm

/-- Injectivity of the Siegel unipotent radical parametrization $S \mapsto n_S$
(`\label{thm:us-ds-siegel-unipotent}`). -/
theorem siegelUnipotent_injective (H : HermitianSpace K σ V) {S₁ S₂ : V →ₗ[K] V}
    (hS₁ : IsSkewHermitianEnd H S₁) (hS₂ : IsSkewHermitianEnd H S₂)
    (h : siegelUnipotent H S₁ hS₁ = siegelUnipotent H S₂ hS₂) :
    S₁ = S₂ := by
  ext v
  have hv := congrArg (fun g : UnitaryAut (doubledHermitian H) ↦ (g ((2 : K) • v, 0)).1) h
  simp only [siegelUnipotent_apply, sub_zero, map_smul] at hv
  have h1 : (2 : K)⁻¹ • (2 : K) • S₁ v = S₁ v := by
    rw [smul_smul, inv_mul_cancel₀ (two_ne_zero_in_field K), one_smul]
  have h2 : (2 : K)⁻¹ • (2 : K) • S₂ v = S₂ v := by
    rw [smul_smul, inv_mul_cancel₀ (two_ne_zero_in_field K), one_smul]
  rw [h1, h2] at hv
  exact add_left_cancel hv

end SiegelParabolicSection

/-! ### Siegel Levi Subgroup Elements and Conjugation on the Unipotent Radical -/

section SiegelLeviSection
variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]

omit [Algebra ℚ K] in
/-- Underlying $K$-linear endomorphism on $V \times V$ acting by $a$ on $\Delta^+$ and $b$ on
$\Delta^-$ (`\label{thm:us-ds-siegel-levi}`). -/
def siegelLeviLinear (a b : V →ₗ[K] V) : (V × V) →ₗ[K] (V × V) where
  toFun x :=
    ((2 : K)⁻¹ • a (x.1 + x.2) + (2 : K)⁻¹ • b (x.1 - x.2),
     (2 : K)⁻¹ • a (x.1 + x.2) - (2 : K)⁻¹ • b (x.1 - x.2))
  map_add' x y := by
    have hsum : (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2) := by abel
    have hdiff : (x.1 + y.1) - (x.2 + y.2) = (x.1 - x.2) + (y.1 - y.2) := by abel
    apply Prod.ext
    · change (2 : K)⁻¹ • a ((x.1 + y.1) + (x.2 + y.2)) +
          (2 : K)⁻¹ • b ((x.1 + y.1) - (x.2 + y.2)) =
        ((2 : K)⁻¹ • a (x.1 + x.2) + (2 : K)⁻¹ • b (x.1 - x.2)) +
          ((2 : K)⁻¹ • a (y.1 + y.2) + (2 : K)⁻¹ • b (y.1 - y.2))
      rw [hsum, hdiff, map_add a, map_add b, smul_add, smul_add]
      abel
    · change (2 : K)⁻¹ • a ((x.1 + y.1) + (x.2 + y.2)) -
          (2 : K)⁻¹ • b ((x.1 + y.1) - (x.2 + y.2)) =
        ((2 : K)⁻¹ • a (x.1 + x.2) - (2 : K)⁻¹ • b (x.1 - x.2)) +
          ((2 : K)⁻¹ • a (y.1 + y.2) - (2 : K)⁻¹ • b (y.1 - y.2))
      rw [hsum, hdiff, map_add a, map_add b, smul_add, smul_add]
      abel
  map_smul' c x := by
    have hsum : c • x.1 + c • x.2 = c • (x.1 + x.2) := (smul_add c x.1 x.2).symm
    have hdiff : c • x.1 - c • x.2 = c • (x.1 - x.2) := (smul_sub c x.1 x.2).symm
    apply Prod.ext
    · change (2 : K)⁻¹ • a (c • x.1 + c • x.2) + (2 : K)⁻¹ • b (c • x.1 - c • x.2) =
        c • ((2 : K)⁻¹ • a (x.1 + x.2) + (2 : K)⁻¹ • b (x.1 - x.2))
      rw [hsum, hdiff, map_smul a, map_smul b, smul_comm (2 : K)⁻¹ c, smul_comm (2 : K)⁻¹ c]
      rw [smul_add]
    · change (2 : K)⁻¹ • a (c • x.1 + c • x.2) - (2 : K)⁻¹ • b (c • x.1 - c • x.2) =
        c • ((2 : K)⁻¹ • a (x.1 + x.2) - (2 : K)⁻¹ • b (x.1 - x.2))
      rw [hsum, hdiff, map_smul a, map_smul b, smul_comm (2 : K)⁻¹ c, smul_comm (2 : K)⁻¹ c]
      rw [smul_sub]

omit [Algebra ℚ K] in
@[scoped simp] theorem siegelLeviLinear_apply (a b : V →ₗ[K] V) (x : V × V) :
    siegelLeviLinear a b x =
      ((2 : K)⁻¹ • a (x.1 + x.2) + (2 : K)⁻¹ • b (x.1 - x.2),
       (2 : K)⁻¹ • a (x.1 + x.2) - (2 : K)⁻¹ • b (x.1 - x.2)) := rfl

private lemma siegelLeviLinear_add_coords (a b : V →ₗ[K] V) (x : V × V) :
    (siegelLeviLinear a b x).1 + (siegelLeviLinear a b x).2 = a (x.1 + x.2) := by
  rw [siegelLeviLinear_apply]
  dsimp only
  rw [show ((2 : K)⁻¹ • a (x.1 + x.2) + (2 : K)⁻¹ • b (x.1 - x.2)) +
      ((2 : K)⁻¹ • a (x.1 + x.2) - (2 : K)⁻¹ • b (x.1 - x.2)) =
    (2 : K)⁻¹ • a (x.1 + x.2) + (2 : K)⁻¹ • a (x.1 + x.2) by abel]
  exact half_add_half_smul K (a (x.1 + x.2))

private lemma siegelLeviLinear_sub_coords (a b : V →ₗ[K] V) (x : V × V) :
    (siegelLeviLinear a b x).1 - (siegelLeviLinear a b x).2 = b (x.1 - x.2) := by
  rw [siegelLeviLinear_apply]
  dsimp only
  rw [show ((2 : K)⁻¹ • a (x.1 + x.2) + (2 : K)⁻¹ • b (x.1 - x.2)) -
      ((2 : K)⁻¹ • a (x.1 + x.2) - (2 : K)⁻¹ • b (x.1 - x.2)) =
    (2 : K)⁻¹ • b (x.1 - x.2) + (2 : K)⁻¹ • b (x.1 - x.2) by abel]
  exact half_add_half_smul K (b (x.1 - x.2))

/-- The Siegel Levi unitary automorphism $m(a, a^*) \in \mathrm{U}(H^{\square})$ acting by $a$ on
$\Delta^+$ and by $(a^*)^{-1}$ on $\Delta^-$ (`\label{thm:us-ds-siegel-levi}`). -/
def siegelLevi (H : HermitianSpace K σ V) (a aStar : V ≃ₗ[K] V)
    (hadj : ∀ x y : V, H.form (a x) y = H.form x (aStar y)) :
    UnitaryAut (doubledHermitian H) where
  equiv :=
    { toLinearMap := siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap
      invFun := siegelLeviLinear a.symm.toLinearMap aStar.toLinearMap
      left_inv := fun x ↦ by
        change siegelLeviLinear a.symm.toLinearMap aStar.toLinearMap
          (siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap x) = x
        apply eq_of_sum_and_sub_eq K
        · rw [siegelLeviLinear_add_coords, siegelLeviLinear_add_coords]
          exact a.symm_apply_apply (x.1 + x.2)
        · rw [siegelLeviLinear_sub_coords, siegelLeviLinear_sub_coords]
          exact aStar.apply_symm_apply (x.1 - x.2)
      right_inv := fun x ↦ by
        change siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap
          (siegelLeviLinear a.symm.toLinearMap aStar.toLinearMap x) = x
        apply eq_of_sum_and_sub_eq K
        · rw [siegelLeviLinear_add_coords, siegelLeviLinear_add_coords]
          exact a.apply_symm_apply (x.1 + x.2)
        · rw [siegelLeviLinear_sub_coords, siegelLeviLinear_sub_coords]
          exact aStar.symm_apply_apply (x.1 - x.2) }
  map_form' x y := by
    change (doubledHermitian H).form
        (siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap x)
        (siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap y) =
      (doubledHermitian H).form x y
    rw [doubledForm_polarization H _ _, doubledForm_polarization H x y]
    rw [siegelLeviLinear_add_coords, siegelLeviLinear_sub_coords]
    rw [siegelLeviLinear_add_coords, siegelLeviLinear_sub_coords]
    have h1 : H.form (a.toLinearMap (x.1 + x.2)) (aStar.symm.toLinearMap (y.1 - y.2)) =
        H.form (x.1 + x.2) (y.1 - y.2) := by
      change H.form (a (x.1 + x.2)) (aStar.symm (y.1 - y.2)) = _
      rw [hadj, aStar.apply_symm_apply]
    have h2 : H.form (aStar.symm.toLinearMap (x.1 - x.2)) (a.toLinearMap (y.1 + y.2)) =
        H.form (x.1 - x.2) (y.1 + y.2) := by
      change H.form (aStar.symm (x.1 - x.2)) (a (y.1 + y.2)) = _
      rw [H.symm (a (y.1 + y.2)) (aStar.symm (x.1 - x.2))]
      rw [hadj (y.1 + y.2) (aStar.symm (x.1 - x.2))]
      rw [aStar.apply_symm_apply, ← H.symm (y.1 + y.2) (x.1 - x.2)]
    rw [h1, h2]

/-- Action of `siegelLevi` on the diagonal subspace $\Delta^+$: $m(a, a^*)(v, v) = (a v, a v)$
(`\label{thm:us-ds-siegel-levi}`). -/
@[scoped simp] theorem siegelLevi_apply_diag (H : HermitianSpace K σ V) (a aStar : V ≃ₗ[K] V)
    (hadj : ∀ x y : V, H.form (a x) y = H.form x (aStar y)) (v : V) :
    siegelLevi H a aStar hadj (v, v) = (a v, a v) := by
  apply eq_of_sum_and_sub_eq K
  · change (siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap (v, v)).1 +
        (siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap (v, v)).2 = a v + a v
    rw [siegelLeviLinear_add_coords]
    exact map_add a v v
  · change (siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap (v, v)).1 -
        (siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap (v, v)).2 = a v - a v
    rw [siegelLeviLinear_sub_coords, sub_self, sub_self, map_zero]

/-- Action of `siegelLevi` on the anti-diagonal subspace $\Delta^-$:
$m(a, a^*)(w, -w) = ((a^*)^{-1} w, -(a^*)^{-1} w)$ (`\label{thm:us-ds-siegel-levi}`). -/
@[scoped simp] theorem siegelLevi_apply_antiDiag (H : HermitianSpace K σ V) (a aStar : V ≃ₗ[K] V)
    (hadj : ∀ x y : V, H.form (a x) y = H.form x (aStar y)) (w : V) :
    siegelLevi H a aStar hadj (w, -w) = (aStar.symm w, -aStar.symm w) := by
  apply eq_of_sum_and_sub_eq K
  · change (siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap (w, -w)).1 +
        (siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap (w, -w)).2 =
      aStar.symm w + -aStar.symm w
    rw [siegelLeviLinear_add_coords, add_neg_cancel, add_neg_cancel, map_zero]
  · change (siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap (w, -w)).1 -
        (siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap (w, -w)).2 =
      aStar.symm w - -aStar.symm w
    rw [siegelLeviLinear_sub_coords, sub_neg_eq_add, sub_neg_eq_add]
    exact map_add aStar.symm w w

/-- Every Siegel Levi element lies in the Siegel parabolic subgroup $P(\Delta^+)$
(`\label{thm:us-ds-siegel-levi}`). -/
theorem siegelLevi_mem_siegelParabolic (H : HermitianSpace K σ V) (a aStar : V ≃ₗ[K] V)
    (hadj : ∀ x y : V, H.form (a x) y = H.form x (aStar y)) :
    siegelLevi H a aStar hadj ∈ siegelParabolic H := by
  rw [mem_siegelParabolic_iff]
  ext x
  rw [Submodule.mem_map, mem_diagSubspace_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy_eq : y.1 = y.2 := hy
    have hy_pair : y = (y.1, y.1) := Prod.ext rfl hy_eq.symm
    change (siegelLevi H a aStar hadj y).1 = (siegelLevi H a aStar hadj y).2
    rw [hy_pair, siegelLevi_apply_diag]
  · intro hx
    refine ⟨(a.symm x.1, a.symm x.1), rfl, ?_⟩
    change siegelLevi H a aStar hadj (a.symm x.1, a.symm x.1) = x
    rw [siegelLevi_apply_diag, a.apply_symm_apply]
    exact Prod.ext rfl hx

/-- **Levi normalization of the Siegel unipotent radical**:
$m(a, a^*) \cdot n_S \cdot m(a, a^*)^{-1} = n_{a \circ S \circ a^*}$
(`\label{thm:us-ds-siegel-levi}`). -/
theorem levi_conj_siegelUnipotent (H : HermitianSpace K σ V) (a aStar : V ≃ₗ[K] V)
    (hadj : ∀ x y : V, H.form (a x) y = H.form x (aStar y)) {S : V →ₗ[K] V}
    (hS : IsSkewHermitianEnd H S) :
    siegelLevi H a aStar hadj * siegelUnipotent H S hS * (siegelLevi H a aStar hadj)⁻¹ =
      siegelUnipotent H ((a.toLinearMap.comp S).comp aStar.toLinearMap)
        (isSkewHermitianEnd_conj_adjoint H a.toLinearMap aStar.toLinearMap hadj hS) := by
  apply UnitaryAut.ext
  intro x
  let m₁ := siegelLeviLinear a.toLinearMap aStar.symm.toLinearMap
  let m₂ := siegelLeviLinear a.symm.toLinearMap aStar.toLinearMap
  let S' := (a.toLinearMap.comp S).comp aStar.toLinearMap
  apply eq_of_sum_and_sub_eq K
  · change (m₁ (siegelUnipotentLinear H S (m₂ x))).1 +
        (m₁ (siegelUnipotentLinear H S (m₂ x))).2 =
      (siegelUnipotentLinear H S' x).1 + (siegelUnipotentLinear H S' x).2
    rw [siegelLeviLinear_add_coords, siegelUnipotentLinear_add_coords]
    rw [siegelLeviLinear_add_coords, siegelLeviLinear_sub_coords, siegelUnipotentLinear_add_coords]
    change a (a.symm (x.1 + x.2) + S (aStar (x.1 - x.2))) = (x.1 + x.2) + a (S (aStar (x.1 - x.2)))
    rw [map_add a, a.apply_symm_apply]
  · change (m₁ (siegelUnipotentLinear H S (m₂ x))).1 -
        (m₁ (siegelUnipotentLinear H S (m₂ x))).2 =
      (siegelUnipotentLinear H S' x).1 - (siegelUnipotentLinear H S' x).2
    rw [siegelLeviLinear_sub_coords, siegelUnipotentLinear_sub_coords]
    rw [siegelLeviLinear_sub_coords, siegelUnipotentLinear_sub_coords]
    exact aStar.symm_apply_apply (x.1 - x.2)

end SiegelLeviSection

/-! ### Concrete Non-Vacuity Witnesses and Sharpness Counterexample over $\mathbb{Q}(\sqrt{-3})$ -/

section ConcreteQuadNeg3Witnesses

private lemma omega_quadNeg3_sq :
    (QuadraticAlgebra.omega : QuadNeg3) ^ 2 = -3 := by
  have h := QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -3)
  rw [eq_intCast] at h
  norm_num at h
  exact h

private lemma omega_quadNeg3_ne_zero : (QuadraticAlgebra.omega : QuadNeg3) ≠ 0 := by
  intro h0
  have hsq := omega_quadNeg3_sq
  rw [h0] at hsq
  norm_num at hsq

/-- Conjugation action $\sigma(\sqrt{-3}) = -\sqrt{-3}$ on `QuadNeg3`
(`\label{ex:us-ds-sig11-witness}`). -/
theorem conjNeg3_omega :
    conjNeg3 (QuadraticAlgebra.omega : QuadNeg3) = -(QuadraticAlgebra.omega : QuadNeg3) := by
  let ω : QuadNeg3 := QuadraticAlgebra.omega
  have hsq : (conjNeg3 ω) ^ 2 = ω ^ 2 := by
    rw [← map_pow, omega_quadNeg3_sq, map_neg, map_ofNat]
  have hfac : (conjNeg3 ω - ω) * (conjNeg3 ω + ω) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with hsub | hadd
  · exfalso
    have hfix : conjNeg3 ω = ω := sub_eq_zero.mp hsub
    let θ := NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -3))
    have hθ : (θ : QuadNeg3) = ω := NumberField.algebraMap_integralSqrt _
    have hadj : Algebra.adjoin ℚ {ω} = ⊤ := by
      rw [← hθ]
      exact QuadraticAlgebra.adjoin_integralSqrt_omega (d := -3)
    apply conjNeg3_ne_one
    apply AlgEquiv.ext
    intro z
    have hz : z ∈ Algebra.adjoin ℚ {ω} := hadj.symm ▸ Algebra.mem_top
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact hfix
    | algebraMap r =>
      exact conjNeg3.commutes r
    | add x y _ _ hx hy =>
      rw [map_add, hx, hy]
      rfl
    | mul x y _ _ hx hy =>
      rw [map_mul, hx, hy]
      rfl
  · exact eq_neg_of_add_eq_zero_left hadd

/-- Concrete skew-Hermitian endomorphism $\sqrt{-3} \cdot \mathrm{id}$ on `sig11Space` over
$\mathbb{Q}(\sqrt{-3})$ (`\label{ex:us-ds-sig11-witness}`). -/
noncomputable def sig11SkewOp : (Fin 2 → QuadNeg3) →ₗ[QuadNeg3] (Fin 2 → QuadNeg3) :=
  (QuadraticAlgebra.omega : QuadNeg3) • LinearMap.id

/-- `sig11SkewOp` is skew-Hermitian on `sig11Space` (`\label{ex:us-ds-sig11-witness}`). -/
theorem isSkewHermitianEnd_sig11SkewOp :
    IsSkewHermitianEnd sig11Space sig11SkewOp :=
  isSkewHermitianEnd_smul_id sig11Space conjNeg3_omega

/-- `sig11SkewOp` is nonzero (`\label{ex:us-ds-sig11-witness}`). -/
theorem sig11SkewOp_ne_zero : sig11SkewOp ≠ 0 := by
  intro h0
  have hv := congrArg (fun f : (Fin 2 → QuadNeg3) →ₗ[QuadNeg3] (Fin 2 → QuadNeg3) ↦
    f ![1, 0] 0) h0
  change ((QuadraticAlgebra.omega : QuadNeg3) * (![1, 0] : Fin 2 → QuadNeg3) 0) = 0 at hv
  simp only [Matrix.cons_val_zero, mul_one] at hv
  exact omega_quadNeg3_ne_zero hv

/-- Concrete nontrivial Siegel unipotent element in $\mathrm{U}(H_{1,1}^{\square})$ over
$\mathbb{Q}(\sqrt{-3})$ (`\label{ex:us-ds-sig11-witness}`). -/
noncomputable def sig11SiegelUnipotent : UnitaryAut (doubledHermitian sig11Space) :=
  siegelUnipotent sig11Space sig11SkewOp isSkewHermitianEnd_sig11SkewOp

/-- `sig11SiegelUnipotent` belongs to the Siegel parabolic subgroup of `sig11Space`
(`\label{ex:us-ds-sig11-witness}`). -/
theorem sig11SiegelUnipotent_mem_siegelParabolic :
    sig11SiegelUnipotent ∈ siegelParabolic sig11Space :=
  siegelUnipotent_mem_siegelParabolic sig11Space sig11SkewOp isSkewHermitianEnd_sig11SkewOp

/-- `sig11SiegelUnipotent` is a non-identity element of the Siegel parabolic subgroup
(`\label{ex:us-ds-sig11-witness}`). -/
theorem sig11SiegelUnipotent_ne_one : sig11SiegelUnipotent ≠ 1 := by
  intro h1
  rw [sig11SiegelUnipotent, ← siegelUnipotent_zero sig11Space] at h1
  have hS0 : sig11SkewOp = 0 :=
    siegelUnipotent_injective sig11Space isSkewHermitianEnd_sig11SkewOp
      (isSkewHermitianEnd_zero sig11Space) h1
  exact sig11SkewOp_ne_zero hS0

/-- Off-diagonal coordinate-swap operator $(x_0, x_1) \mapsto (x_1, x_0)$ on `sig11Space`, providing
a second concrete non-scalar skew-Hermitian endomorphism over $\mathbb{Q}(\sqrt{-3})$
(`\label{ex:us-ds-sig11-witness}`). -/
def sig11SwapSkewOp : (Fin 2 → QuadNeg3) →ₗ[QuadNeg3] (Fin 2 → QuadNeg3) where
  toFun v := ![v 1, v 0]
  map_add' u v := by
    funext i
    fin_cases i
    · rfl
    · rfl
  map_smul' c v := by
    funext i
    fin_cases i
    · rfl
    · rfl

/-- `sig11SwapSkewOp` is skew-Hermitian on the indefinite space `sig11Space` since
$(x_1 \bar{y}_0 - x_0 \bar{y}_1) + (x_0 \bar{y}_1 - x_1 \bar{y}_0) = 0$
(`\label{ex:us-ds-sig11-witness}`). -/
theorem isSkewHermitianEnd_sig11SwapSkewOp :
    IsSkewHermitianEnd sig11Space sig11SwapSkewOp := by
  intro x y
  rw [sig11Space_def, diagHermitianSpace_form, diagHermitianSpace_form,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [sig11SwapSkewOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
  ring

/-- `sig11SwapSkewOp` is distinct from `sig11SkewOp` (`\label{ex:us-ds-sig11-witness}`). -/
theorem sig11SwapSkewOp_ne_sig11SkewOp : sig11SwapSkewOp ≠ sig11SkewOp := by
  intro heq
  have hv := congrArg (fun f : (Fin 2 → QuadNeg3) →ₗ[QuadNeg3] (Fin 2 → QuadNeg3) ↦
    f ![1, 0] 0) heq
  change (0 : QuadNeg3) = (QuadraticAlgebra.omega : QuadNeg3) * 1 at hv
  rw [mul_one] at hv
  exact omega_quadNeg3_ne_zero hv.symm

/-- Concrete non-identity scalar unitary automorphism $-I_2 \in \mathrm{U}(H_{1,1})$ on
`sig11Space` (`\label{ex:us-ds-sig11-witness}`). -/
noncomputable def sig11NegUnitaryAut : UnitaryAut sig11Space :=
  scalarUnitaryAut sig11Space (-1) (by simp)

/-- `sig11NegUnitaryAut` is distinct from `1 : UnitaryAut sig11Space`
(`\label{ex:us-ds-sig11-witness}`). -/
theorem sig11NegUnitaryAut_ne_one : sig11NegUnitaryAut ≠ 1 := by
  intro h1
  have hv := congrArg (fun g : UnitaryAut sig11Space ↦ g (![1, 0] : Fin 2 → QuadNeg3) 0) h1
  change ((-1 : QuadNeg3) * 1) = 1 at hv
  have h2 : (2 : QuadNeg3) = 0 := by linear_combination -hv
  exact two_ne_zero_in_field QuadNeg3 h2

private lemma sig11Space_form_e0 :
    sig11Space.form (![1, 0] : Fin 2 → QuadNeg3) (![1, 0] : Fin 2 → QuadNeg3) = 1 := by
  rw [sig11Space_def, diagHermitianSpace_form, Fin.sum_univ_two]
  simp

/-- The self-adjoint identity map $\mathrm{id}$ is *not* skew-Hermitian on `sig11Space`
(`\label{ex:us-ds-sig11-witness}`). -/
theorem not_isSkewHermitianEnd_sig11_id :
    ¬ IsSkewHermitianEnd sig11Space LinearMap.id := by
  intro hid
  have he0 := hid (![1, 0] : Fin 2 → QuadNeg3) (![1, 0] : Fin 2 → QuadNeg3)
  simp only [LinearMap.id_apply, sig11Space_form_e0] at he0
  exact two_ne_zero_in_field QuadNeg3 (by linear_combination he0)

/-- **Sharpness counterexample**: for the self-adjoint operator $S = \mathrm{id}$ on `sig11Space`,
the Siegel shear `siegelUnipotentLinear sig11Space LinearMap.id` fails to preserve
`doubledHermitian sig11Space` (`\label{ex:us-ds-sig11-witness}`). -/
theorem not_preserves_doubledForm_siegelUnipotent_id :
    ¬ ∀ x y : (Fin 2 → QuadNeg3) × (Fin 2 → QuadNeg3),
        (doubledHermitian sig11Space).form
          (siegelUnipotentLinear sig11Space LinearMap.id x)
          (siegelUnipotentLinear sig11Space LinearMap.id y) =
        (doubledHermitian sig11Space).form x y := by
  intro hpres
  have hid : IsSkewHermitianEnd sig11Space LinearMap.id :=
    (preserves_doubledForm_siegelUnipotent_iff sig11Space LinearMap.id).mp hpres
  exact not_isSkewHermitianEnd_sig11_id hid

end ConcreteQuadNeg3Witnesses

end UnitaryShimura.DoublingPullback.DoubledSpace
