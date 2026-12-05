module

public import PaperLib.NumberTheory.Automorphic.WaldspurgerToric.BorelTorusCoset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Tunnell Principal Series Multiplicity One and Saito-Tunnell Dichotomy

Toric linear functionals on principal series representations of $\mathrm{GL}_2(F)$, central
character obstruction, Tunnell's unconditional multiplicity-one isomorphism over arbitrary fields,
the Steinberg augmentation kernel versus trivial quaternion representation dichotomy, the
complementary Saito-Tunnell dimension-sum formula, and concrete witnesses and sharpness
counterexamples over $\mathbb{Q}(\sqrt{-1})$, $\mathbb{F}_9 / \mathbb{F}_3$, and the split
quadratic torus $d = 1$.

## Main declarations

- `Automorphic.PrincipalToric.ToricHomSpace`, `Automorphic.PrincipalToric.ToricCovariantHomSpace`,
  `Automorphic.PrincipalToric.toricHomInvEquiv`
- `Automorphic.PrincipalToric.toricHomSpace_subsingleton_of_central_ne_one`,
  `Automorphic.PrincipalToric.finrank_toricHomSpace_eq_zero_of_central_ne_one`
- `Automorphic.PrincipalToric.toricPeriodFunctional`,
  `Automorphic.PrincipalToric.toricHomEquivField`,
  `Automorphic.PrincipalToric.finrank_toricHomSpace_eq_one`,
  `Automorphic.PrincipalToric.finrank_toricHomSpace_dichotomy`
- `Automorphic.PrincipalToric.borelAugmentation`, `Automorphic.PrincipalToric.SteinbergSpace`,
  `Automorphic.PrincipalToric.SteinbergToricHomSpace`,
  `Automorphic.PrincipalToric.steinbergToricHomEquivOfNeOne`,
  `Automorphic.PrincipalToric.finrank_steinbergToricHomSpace_one_eq_zero`
- `Automorphic.PrincipalToric.quatToricAlgHom`, `Automorphic.PrincipalToric.quatToricUnitHom`,
  `Automorphic.PrincipalToric.TrivialQuatSpace`, `Automorphic.PrincipalToric.QuatToricHomSpace`,
  `Automorphic.PrincipalToric.saito_tunnell_steinberg_quat_sum`
- `Automorphic.PrincipalToric.gaussian_rat_toric_witness`,
  `Automorphic.PrincipalToric.f9_saito_tunnell_witness`,
  `Automorphic.PrincipalToric.central_mismatch_counterexample`,
  `Automorphic.PrincipalToric.not_exists_borel_mul_split_torus`,
  `Automorphic.PrincipalToric.splitToricHomEquivFin3`,
  `Automorphic.PrincipalToric.finrank_split_toricHomSpace_eq_three`
-/

@[expose] public noncomputable section

open Matrix Finset

namespace Automorphic.PrincipalToric

section ToricMultiplicityOne

variable {F C : Type*} [Field F] [Field C]

variable (F C) in
/-- Space $\mathrm{Hom}_{E^\times}(\pi(\mu_1, \mu_2) \otimes \chi, C)$ as the $C$-submodule of
linear forms $\ell : \mathrm{PrincipalSeriesSpace}\;F\;C\;\mu_1\;\mu_2 \to_C C$ satisfying
$\ell(T_d(z) \cdot f) = \chi(z^{-1}) \ell(f)$. -/
def ToricHomSpace (d : F)
    (μ₁ μ₂ : Fˣ →* Cˣ) (χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ) :
    Submodule C (PrincipalSeriesSpace F C μ₁ μ₂ →ₗ[C] C) where
  carrier := {ℓ | ∀ (z : (QuadraticAlgebra F d 0)ˣ) (f : PrincipalSeriesSpace F C μ₁ μ₂),
    ℓ (toricUnitHom d z • f) = (χ z⁻¹ : C) * ℓ f}
  add_mem' h₁ h₂ z f := by simp only [LinearMap.add_apply, h₁ z f, h₂ z f, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' r _ h z f := by
    simp only [LinearMap.smul_apply, smul_eq_mul, h z f]
    ring

variable (F C) in
/-- Covariant Hom space $\mathrm{Hom}_{E^\times}(\pi(\mu_1, \mu_2), \chi)$ of $C$-linear
functionals $L$ satisfying $L(T_d(z) \cdot f) = \chi(z) L(f)$. -/
def ToricCovariantHomSpace (d : F)
    (μ₁ μ₂ : Fˣ →* Cˣ) (χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ) :
    Submodule C (PrincipalSeriesSpace F C μ₁ μ₂ →ₗ[C] C) where
  carrier := {L | ∀ (z : (QuadraticAlgebra F d 0)ˣ) (f : PrincipalSeriesSpace F C μ₁ μ₂),
    L (toricUnitHom d z • f) = (χ z : C) * L f}
  add_mem' h₁ h₂ z f := by simp only [LinearMap.add_apply, h₁ z f, h₂ z f, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' r _ h z f := by
    simp only [LinearMap.smul_apply, smul_eq_mul, h z f]
    ring

/-- Canonical $\chi \leftrightarrow \chi^{-1}$ equivalence
$\mathrm{Hom}_{E^\times}(\pi \otimes \chi, C) \simeq_C \mathrm{Hom}_{E^\times}(\pi, \chi^{-1})$. -/
def toricHomInvEquiv (d : F) (μ₁ μ₂ : Fˣ →* Cˣ) (χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ) :
    ToricHomSpace F C d μ₁ μ₂ χ ≃ₗ[C] ToricCovariantHomSpace F C d μ₁ μ₂ χ⁻¹ where
  toFun ℓ := ⟨ℓ.1, fun z f ↦ by simpa using ℓ.2 z f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun L := ⟨L.1, fun z f ↦ by simpa using L.2 z f⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- **Central-Character Obstruction**: if $\mu_1(c)\mu_2(c)\chi(c) \ne 1$ for some $c \in F^\times$,
then `ToricHomSpace F C d μ₁ μ₂ χ` is trivial. -/
theorem toricHomSpace_subsingleton_of_central_ne_one (d : F)
    (μ₁ μ₂ : Fˣ →* Cˣ) (χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ)
    (hcent : ∃ c : Fˣ, μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) ≠ 1) :
    Subsingleton (ToricHomSpace F C d μ₁ μ₂ χ) := by
  rcases hcent with ⟨c, hc⟩
  refine Subsingleton.intro fun ℓ₁ ℓ₂ ↦ ?_
  have hzero : ∀ ℓ : ToricHomSpace F C d μ₁ μ₂ χ,
      ∀ f : PrincipalSeriesSpace F C μ₁ μ₂, ℓ.1 f = 0 := by
    intro ℓ f
    have h1 : ℓ.1 (toricUnitHom d (baseFieldUnitHom d c) • f) =
        (χ (baseFieldUnitHom d c)⁻¹ : C) * ℓ.1 f :=
      ℓ.2 (baseFieldUnitHom d c) f
    have h2 : ℓ.1 (toricUnitHom d (baseFieldUnitHom d c) • f) =
        ((μ₁ c * μ₂ c : Cˣ) : C) * ℓ.1 f := by
      rw [toricUnitHom_baseFieldUnitHom, scalar_smul_principalSeries, map_smul, smul_eq_mul]
    have hdiff : (((μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) : Cˣ) : C) - 1) * ℓ.1 f = 0 := by
      have hmul : (χ (baseFieldUnitHom d c) : C) * (((μ₁ c * μ₂ c : Cˣ) : C) * ℓ.1 f) =
          (χ (baseFieldUnitHom d c) : C) * ((χ (baseFieldUnitHom d c)⁻¹ : C) * ℓ.1 f) := by
        rw [← h2, h1]
      have hinv : (χ (baseFieldUnitHom d c) : C) * (χ (baseFieldUnitHom d c)⁻¹ : C) = 1 := by
        rw [map_inv]
        exact Units.mul_inv (χ (baseFieldUnitHom d c))
      calc
        (((μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) : Cˣ) : C) - 1) * ℓ.1 f
            = (χ (baseFieldUnitHom d c) : C) * (((μ₁ c * μ₂ c : Cˣ) : C) * ℓ.1 f) -
                1 * ℓ.1 f := by
          simp only [Units.val_mul]
          ring
        _ = ((χ (baseFieldUnitHom d c) : C) * (χ (baseFieldUnitHom d c)⁻¹ : C)) *
              ℓ.1 f - 1 * ℓ.1 f := by rw [hmul, mul_assoc]
        _ = 0 := by rw [hinv, sub_self]
    have hne : ((μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) : Cˣ) : C) - 1 ≠ 0 := fun h0 ↦
      hc (Units.ext (sub_eq_zero.mp h0))
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  exact Subtype.ext (LinearMap.ext fun f ↦ (hzero ℓ₁ f).trans (hzero ℓ₂ f).symm)

/-- Dimension-zero formulation of the central-character obstruction for `ToricHomSpace`. -/
theorem finrank_toricHomSpace_eq_zero_of_central_ne_one (d : F)
    (μ₁ μ₂ : Fˣ →* Cˣ) (χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ)
    (hcent : ∃ c : Fˣ, μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) ≠ 1) :
    Module.finrank C (ToricHomSpace F C d μ₁ μ₂ χ) = 0 := by
  have _ : Subsingleton (ToricHomSpace F C d μ₁ μ₂ χ) :=
    toricHomSpace_subsingleton_of_central_ne_one d μ₁ μ₂ χ hcent
  exact Module.finrank_zero_of_subsingleton

/-- Well-defined $F^\times$-invariant toric integrand $q = [z] \mapsto \chi(z)\,f(T_d(z))$ on
$E^\times / F^\times$ when $\mu_1\mu_2 \cdot (\chi|_{F^\times}) = 1$. -/
def toricIntegrand {d : F} {μ₁ μ₂ : Fˣ →* Cˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (hcent : ∀ c : Fˣ, μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) = 1)
    (f : PrincipalSeriesSpace F C μ₁ μ₂) : ToricQuotient F d → C :=
  Quotient.lift (fun z ↦ (χ z : C) * f.toFun (toricUnitHom d z)) (by
    rintro z₁ z₂ ⟨c, rfl⟩
    rw [map_mul, map_mul, toricUnitHom_baseFieldUnitHom, ← upperTriGL2_scalar, f.borel_covariant']
    have hc1 : ((μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) : Cˣ) : C) = 1 :=
      congr_arg Units.val (hcent c)
    calc
      (χ (baseFieldUnitHom d c) * χ z₂ : Cˣ) *
          ((μ₁ c : C) * (μ₂ c : C) * f.toFun (toricUnitHom d z₂))
          = ((μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) : Cˣ) : C) *
              ((χ z₂ : C) * f.toFun (toricUnitHom d z₂)) := by
        simp only [Units.val_mul]
        ring
      _ = (χ z₂ : C) * f.toFun (toricUnitHom d z₂) := by rw [hc1, one_mul])

/-- Evaluation of `toricIntegrand` on `toricQuotMk z`. -/
@[simp]
lemma toricIntegrand_mk {d : F} {μ₁ μ₂ : Fˣ →* Cˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (hcent : ∀ c : Fˣ, μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) = 1)
    (f : PrincipalSeriesSpace F C μ₁ μ₂) (z : (QuadraticAlgebra F d 0)ˣ) :
    toricIntegrand hcent f (toricQuotMk z) = (χ z : C) * f.toFun (toricUnitHom d z) := rfl

private lemma hasFiniteSupport_toricIntegrand {d : F} (hd : ¬ IsSquare d)
    {μ₁ μ₂ : Fˣ →* Cˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (hcent : ∀ c : Fˣ, μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) = 1)
    (f : PrincipalSeriesSpace F C μ₁ μ₂) :
    Function.HasFiniteSupport (toricIntegrand hcent f) := by
  refine (finite_toricSupport hd f).subset ?_
  intro q hq
  have hq_out : toricQuotMk (Quotient.out q) = q := Quotient.out_eq q
  rw [Function.mem_support, ← hq_out, toricIntegrand_mk] at hq
  exact right_ne_zero_of_mul hq

/-- Canonical Waldspurger-Tunnell toric period functional
$\ell_0(f) = \sum_{[z] \in E^\times / F^\times} \chi(z)\,f(T_d(z))$ in
`ToricHomSpace F C d μ₁ μ₂ χ` when $d$ is nonsquare in $F$ and
$\mu_1\mu_2 \cdot (\chi|_{F^\times}) = 1$. -/
def toricPeriodFunctional {d : F} (hd : ¬ IsSquare d)
    {μ₁ μ₂ : Fˣ →* Cˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (hcent : ∀ c : Fˣ, μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) = 1) :
    ToricHomSpace F C d μ₁ μ₂ χ :=
  ⟨{
    toFun := fun f ↦ ∑ᶠ q : ToricQuotient F d, toricIntegrand hcent f q
    map_add' := fun f₁ f₂ ↦ by
      have hcongr : toricIntegrand hcent (f₁ + f₂) =
          fun q ↦ toricIntegrand hcent f₁ q + toricIntegrand hcent f₂ q := by
        funext q
        refine Quotient.inductionOn q fun z ↦ ?_
        change toricIntegrand hcent (f₁ + f₂) (toricQuotMk z) =
          toricIntegrand hcent f₁ (toricQuotMk z) + toricIntegrand hcent f₂ (toricQuotMk z)
        rw [toricIntegrand_mk, toricIntegrand_mk, toricIntegrand_mk,
          PrincipalSeriesSpace.toFun_add, mul_add]
      rw [hcongr, finsum_add_distrib (hasFiniteSupport_toricIntegrand hd hcent f₁)
        (hasFiniteSupport_toricIntegrand hd hcent f₂)]
    map_smul' := fun r f ↦ by
      have hcongr : toricIntegrand hcent (r • f) =
          fun q ↦ r * toricIntegrand hcent f q := by
        funext q
        refine Quotient.inductionOn q fun z ↦ ?_
        change toricIntegrand hcent (r • f) (toricQuotMk z) =
          r * toricIntegrand hcent f (toricQuotMk z)
        rw [toricIntegrand_mk, toricIntegrand_mk, PrincipalSeriesSpace.toFun_smul_field]
        ring
      rw [hcongr, RingHom.id_apply, smul_eq_mul, ← mul_finsum]
  }, fun z₀ f ↦ by
    change (∑ᶠ q : ToricQuotient F d, toricIntegrand hcent (toricUnitHom d z₀ • f) q) =
      (χ z₀⁻¹ : C) * ∑ᶠ q : ToricQuotient F d, toricIntegrand hcent f q
    have hshift : ∀ q : ToricQuotient F d,
        toricIntegrand hcent (toricUnitHom d z₀ • f) q =
          (χ z₀⁻¹ : C) * toricIntegrand hcent f (toricQuotMulRight z₀ q) := by
      intro q
      refine Quotient.inductionOn q fun z ↦ ?_
      change toricIntegrand hcent (toricUnitHom d z₀ • f) (toricQuotMk z) =
        (χ z₀⁻¹ : C) * toricIntegrand hcent f (toricQuotMulRight z₀ (toricQuotMk z))
      rw [toricQuotMulRight_mk, toricIntegrand_mk, toricIntegrand_mk,
        PrincipalSeriesSpace.toFun_smul_gl, ← map_mul]
      have hz : z = z * z₀ * z₀⁻¹ := by group
      have hχ : (χ z : C) = (χ z₀⁻¹ : C) * (χ (z * z₀) : C) := by
        conv_lhs => rw [hz]
        rw [map_mul, Units.val_mul, mul_comm]
      rw [hχ, mul_assoc]
    simp_rw [hshift]
    rw [← mul_finsum, finsum_comp_equiv (toricQuotMulRight z₀)]⟩

/-- Normalization identity $\ell_0(\mathbf{1}_{B(F)}) = 1$ for `toricPeriodFunctional` on
`unitBorelSection`. -/
lemma toricPeriodFunctional_unitBorelSection {d : F} (hd : ¬ IsSquare d)
    {μ₁ μ₂ : Fˣ →* Cˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (hcent : ∀ c : Fˣ, μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) = 1) :
    (toricPeriodFunctional hd hcent).1 (unitBorelSection μ₁ μ₂) = 1 := by
  change (∑ᶠ q : ToricQuotient F d, toricIntegrand hcent (unitBorelSection μ₁ μ₂) q) = 1
  rw [finsum_eq_single _ (toricQuotMk 1)]
  · rw [toricIntegrand_mk, map_one, map_one, Units.val_one, one_mul, unitBorelSection_one]
  · intro q hne
    refine Quotient.inductionOn q (fun z hz ↦ ?_) hne
    change toricIntegrand hcent (unitBorelSection μ₁ μ₂) (toricQuotMk z) = 0
    rw [toricIntegrand_mk]
    have hnotmem : toricUnitHom d z ∉ upperBorelSubgroup F := by
      intro hmem
      have hinf : toricUnitHom d z ∈ upperBorelSubgroup F ⊓ (toricUnitHom d).range :=
        ⟨hmem, z, rfl⟩
      rw [upperBorelSubgroup_inf_toricUnitHom_range] at hinf
      rcases hinf with ⟨c, hc⟩
      rw [← toricUnitHom_baseFieldUnitHom d c] at hc
      have hzeq := toricUnitHom_injective d hc.symm
      exact hz ((toricQuotMk_eq_iff z 1).mpr ⟨c, by rw [hzeq, mul_one]⟩)
    rw [unitBorelSection_eq_zero_of_not_mem μ₁ μ₂ hnotmem, mul_zero]

/-- **Tunnell's Principal Series Multiplicity-One Isomorphism**: over *any* field $F$ and any
coefficient field $C$, when $d \in F$ is not a square and
$\mu_1(c)\mu_2(c)\chi(c) = 1$ for all $c \in F^\times$, evaluation at `unitBorelSection` defines an
explicit $C$-linear isomorphism $\mathrm{Hom}_{E^\times}(\pi(\mu_1, \mu_2) \otimes \chi, C)
\simeq_C C$. -/
def toricHomEquivField {d : F} (hd : ¬ IsSquare d)
    {μ₁ μ₂ : Fˣ →* Cˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (hcent : ∀ c : Fˣ, μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) = 1) :
    ToricHomSpace F C d μ₁ μ₂ χ ≃ₗ[C] C where
  toFun ℓ := ℓ.1 (unitBorelSection μ₁ μ₂)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := r • toricPeriodFunctional hd hcent
  left_inv ℓ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    have hexp := principalSeries_eq_sum_toric_translates hd f
    have hval : ∀ ℓ' : ToricHomSpace F C d μ₁ μ₂ χ,
        ℓ'.1 f =
          (∑ q ∈ (finite_toricSupport hd f).toFinset,
            f.toFun (toricUnitHom d (Quotient.out q)) * (χ (Quotient.out q) : C)) *
          ℓ'.1 (unitBorelSection μ₁ μ₂) := by
      intro ℓ'
      conv_lhs => rw [hexp]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← map_inv (toricUnitHom d) (Quotient.out q),
        ℓ'.2 (Quotient.out q)⁻¹ (unitBorelSection μ₁ μ₂), inv_inv]
      ring
    change (ℓ.1 (unitBorelSection μ₁ μ₂)) * (toricPeriodFunctional hd hcent).1 f = ℓ.1 f
    rw [hval ℓ, hval (toricPeriodFunctional hd hcent),
      toricPeriodFunctional_unitBorelSection hd hcent, mul_one, mul_comm]
  right_inv r := by
    change r * (toricPeriodFunctional hd hcent).1 (unitBorelSection μ₁ μ₂) = r
    rw [toricPeriodFunctional_unitBorelSection hd hcent, mul_one]

/-- **Tunnell's Principal Series Multiplicity-One Dimension Formula**: when $d \in F$ is nonsquare
and $\mu_1\mu_2 \cdot (\chi|_{F^\times}) = 1$,
$\dim_C \mathrm{Hom}_{E^\times}(\pi(\mu_1, \mu_2) \otimes \chi, C) = 1$. -/
theorem finrank_toricHomSpace_eq_one {d : F} (hd : ¬ IsSquare d)
    {μ₁ μ₂ : Fˣ →* Cˣ} {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (hcent : ∀ c : Fˣ, μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) = 1) :
    Module.finrank C (ToricHomSpace F C d μ₁ μ₂ χ) = 1 := by
  rw [LinearEquiv.finrank_eq (toricHomEquivField hd hcent), Module.finrank_self]

/-- **Complete Principal Series Toric Multiplicity Dichotomy**: for any nonsquare $d \in F$,
$\dim_C \mathrm{Hom}_{E^\times}(\pi(\mu_1, \mu_2) \otimes \chi, C) \in \{0, 1\}$, and the dimension
equals $1$ if and only if $\mu_1(c)\mu_2(c)\chi(c) = 1$ for every $c \in F^\times$. -/
theorem finrank_toricHomSpace_dichotomy {d : F} (hd : ¬ IsSquare d)
    (μ₁ μ₂ : Fˣ →* Cˣ) (χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ) :
    (Module.finrank C (ToricHomSpace F C d μ₁ μ₂ χ) = 0 ∨
      Module.finrank C (ToricHomSpace F C d μ₁ μ₂ χ) = 1) ∧
    (Module.finrank C (ToricHomSpace F C d μ₁ μ₂ χ) = 1 ↔
      ∀ c : Fˣ, μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) = 1) := by
  by_cases hcent : ∀ c : Fˣ, μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) = 1
  · have h1 := finrank_toricHomSpace_eq_one hd hcent
    exact ⟨Or.inr h1, ⟨fun _ ↦ hcent, fun _ ↦ h1⟩⟩
  · have hex : ∃ c : Fˣ, μ₁ c * μ₂ c * χ (baseFieldUnitHom d c) ≠ 1 := not_forall.mp hcent
    have h0 := finrank_toricHomSpace_eq_zero_of_central_ne_one d μ₁ μ₂ χ hex
    refine ⟨Or.inl h0, ⟨fun h1 ↦ False.elim (zero_ne_one (h0.symm.trans h1)),
      fun hall ↦ False.elim (hcent hall)⟩⟩

end ToricMultiplicityOne

section SteinbergQuaternionDichotomy

variable {F C : Type*} [Field F] [Field C]

/-- Descent of an unramified principal series function $f \in \mathrm{Ind}_{B(F)}^{\mathrm{GL}_2(F)}
(1, 1)$ to the right-coset space $B(F) \backslash \mathrm{GL}_2(F)$. -/
def borelDescent (f : PrincipalSeriesSpace F C 1 1) : BorelCoset F → C :=
  Quotient.lift f.toFun (by
    rintro g₁ g₂ ⟨b, hb, rfl⟩
    rcases eq_upperTriGL2_of_mem_upperBorelSubgroup hb with ⟨a, b', u, _, _, _, rfl⟩
    simpa using f.borel_covariant' a b' u g₂)

/-- Evaluation of `borelDescent` on `borelCosetMk g`. -/
@[simp]
lemma borelDescent_mk (f : PrincipalSeriesSpace F C 1 1) (g : GL (Fin 2) F) :
    borelDescent f (borelCosetMk g) = f.toFun g := rfl

private lemma hasFiniteSupport_borelDescent (f : PrincipalSeriesSpace F C 1 1) :
    Function.HasFiniteSupport (borelDescent f) := by
  refine f.finite_cosetSupport'.subset ?_
  intro x hx
  refine Quotient.inductionOn x (fun g hg ↦ ?_) hx
  exact ⟨g, rfl, hg⟩

variable (F C) in
/-- Canonical $\mathrm{GL}_2(F)$-invariant augmentation linear form
$\mathrm{aug}(f) = \sum_{x \in B(F) \backslash \mathrm{GL}_2(F)} f(x)$ on
`PrincipalSeriesSpace F C 1 1`. -/
def borelAugmentation : PrincipalSeriesSpace F C 1 1 →ₗ[C] C where
  toFun f := ∑ᶠ x : BorelCoset F, borelDescent f x
  map_add' f₁ f₂ := by
    have hcongr : borelDescent (f₁ + f₂) = fun x ↦ borelDescent f₁ x + borelDescent f₂ x := by
      funext x
      exact Quotient.inductionOn x fun _ ↦ rfl
    rw [hcongr, finsum_add_distrib (hasFiniteSupport_borelDescent f₁)
      (hasFiniteSupport_borelDescent f₂)]
  map_smul' r f := by
    have hcongr : borelDescent (r • f) = fun x ↦ r * borelDescent f x := by
      funext x
      exact Quotient.inductionOn x fun _ ↦ rfl
    rw [hcongr, RingHom.id_apply, smul_eq_mul, ← mul_finsum]

/-- Invariance of `borelAugmentation` under right $\mathrm{GL}_2(F)$-translation. -/
lemma borelAugmentation_smul (g₀ : GL (Fin 2) F) (f : PrincipalSeriesSpace F C 1 1) :
    borelAugmentation F C (g₀ • f) = borelAugmentation F C f := by
  change (∑ᶠ x : BorelCoset F, borelDescent (g₀ • f) x) =
    ∑ᶠ x : BorelCoset F, borelDescent f x
  have hshift : ∀ x : BorelCoset F,
      borelDescent (g₀ • f) x = borelDescent f (borelCosetEquiv g₀ x) := fun x ↦
    Quotient.inductionOn x fun _ ↦ rfl
  simp_rw [hshift]
  exact finsum_comp_equiv (borelCosetEquiv g₀)

/-- Normalization of `borelAugmentation` on `unitBorelSection 1 1`. -/
lemma borelAugmentation_unitBorelSection :
    borelAugmentation F C (unitBorelSection 1 1) = 1 := by
  change (∑ᶠ x : BorelCoset F, borelDescent (unitBorelSection 1 1) x) = 1
  rw [finsum_eq_single _ (borelCosetMk 1)]
  · exact unitBorelSection_one 1 1
  · intro x hx
    refine Quotient.inductionOn x (fun g hg ↦ ?_) hx
    apply unitBorelSection_eq_zero_of_not_mem 1 1
    intro hmem
    exact hg ((borelCosetMk_eq_iff g 1).mpr ⟨g, hmem, (mul_one g).symm⟩)

variable (F C) in
/-- Algebraic Steinberg representation $\mathrm{St}(F, C) = \ker(\mathrm{aug})$ of
$\mathrm{GL}_2(F)$ as a $C$-submodule of `PrincipalSeriesSpace F C 1 1`. -/
abbrev SteinbergSpace : Submodule C (PrincipalSeriesSpace F C 1 1) :=
  LinearMap.ker (borelAugmentation F C)

/-- Restricted $\mathrm{GL}_2(F)$-action on `SteinbergSpace F C`. -/
def steinbergAct (g : GL (Fin 2) F) (v : SteinbergSpace F C) : SteinbergSpace F C :=
  ⟨g • v.1, by rw [LinearMap.mem_ker, borelAugmentation_smul, v.2]⟩

/-- Zero-sum coset-difference element $\delta_d(z) = T_d(z)^{-1}\mathbf{1}_B - \mathbf{1}_B \in
\mathrm{St}(F, C)$. -/
def steinbergDiff (d : F) (z : (QuadraticAlgebra F d 0)ˣ) : SteinbergSpace F C :=
  ⟨(toricUnitHom d z)⁻¹ • unitBorelSection 1 1 - unitBorelSection 1 1, by
    rw [LinearMap.mem_ker, map_sub, borelAugmentation_smul, sub_self]⟩

private lemma steinbergDiff_baseField (d : F) (c : Fˣ) :
    (steinbergDiff d (baseFieldUnitHom d c) : SteinbergSpace F C) = 0 := by
  apply Subtype.ext
  change (toricUnitHom d (baseFieldUnitHom d c))⁻¹ • unitBorelSection (F := F) (C := C) 1 1 -
    unitBorelSection 1 1 = 0
  rw [← map_inv, ← map_inv, toricUnitHom_baseFieldUnitHom, scalar_smul_principalSeries]
  simp

private lemma steinbergAct_steinbergDiff (d : F) (z₁ z₂ : (QuadraticAlgebra F d 0)ˣ) :
    (steinbergAct (toricUnitHom d z₁⁻¹) (steinbergDiff d z₂) : SteinbergSpace F C) =
      steinbergDiff d (z₁ * z₂) - steinbergDiff d z₁ := by
  apply Subtype.ext
  change toricUnitHom d z₁⁻¹ • ((toricUnitHom d z₂)⁻¹ • unitBorelSection (F := F) (C := C) 1 1 -
      unitBorelSection 1 1) =
    ((toricUnitHom d (z₁ * z₂))⁻¹ • unitBorelSection 1 1 - unitBorelSection 1 1) -
      ((toricUnitHom d z₁)⁻¹ • unitBorelSection 1 1 - unitBorelSection 1 1)
  have hgrp : toricUnitHom d z₁⁻¹ * (toricUnitHom d z₂)⁻¹ = (toricUnitHom d (z₁ * z₂))⁻¹ := by
    rw [mul_comm z₁ z₂, map_mul, map_inv]
    group
  rw [smul_sub, smul_smul, hgrp, map_inv]
  abel

private lemma steinberg_eq_sum_diff {d : F} (hd : ¬ IsSquare d) (v : SteinbergSpace F C) :
    v = ∑ q ∈ (finite_toricSupport hd v.1).toFinset,
      v.1.toFun (toricUnitHom d (Quotient.out q)) • steinbergDiff d (Quotient.out q) := by
  classical
  apply Subtype.ext
  rw [Submodule.coe_sum]
  have hexp := principalSeries_eq_sum_toric_translates hd v.1
  have haug : (∑ q ∈ (finite_toricSupport hd v.1).toFinset,
      v.1.toFun (toricUnitHom d (Quotient.out q))) = 0 := by
    have hv0 : borelAugmentation F C v.1 = 0 := v.2
    conv_lhs at hv0 => rw [hexp]
    rw [map_sum] at hv0
    simpa [borelAugmentation_smul, borelAugmentation_unitBorelSection] using hv0
  have hcongr : (∑ q ∈ (finite_toricSupport hd v.1).toFinset,
      ((v.1.toFun (toricUnitHom d (Quotient.out q)) • steinbergDiff d (Quotient.out q) :
        SteinbergSpace F C) : PrincipalSeriesSpace F C 1 1)) =
      ∑ q ∈ (finite_toricSupport hd v.1).toFinset,
        v.1.toFun (toricUnitHom d (Quotient.out q)) •
          ((toricUnitHom d (Quotient.out q))⁻¹ • unitBorelSection 1 1 - unitBorelSection 1 1) :=
    rfl
  rw [hcongr]
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, haug, zero_smul, sub_zero]
  exact hexp

variable (F C) in
/-- Space $\mathrm{Hom}_{E^\times}(\mathrm{St}(F, C) \otimes \chi, C)$ of $E^\times$-equivariant
linear functionals on `SteinbergSpace F C`. -/
def SteinbergToricHomSpace (d : F) (χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ) :
    Submodule C (SteinbergSpace F C →ₗ[C] C) where
  carrier := {ℓ | ∀ (z : (QuadraticAlgebra F d 0)ˣ) (v : SteinbergSpace F C),
    ℓ (steinbergAct (toricUnitHom d z) v) = (χ z⁻¹ : C) * ℓ v}
  add_mem' h₁ h₂ z v := by simp only [LinearMap.add_apply, h₁ z v, h₂ z v, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' r _ h z v := by
    simp only [LinearMap.smul_apply, smul_eq_mul, h z v]
    ring

private lemma steinbergToric_cocycle {d : F} {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (ℓ : SteinbergToricHomSpace F C d χ) (z₁ z₂ : (QuadraticAlgebra F d 0)ˣ) :
    ℓ.1 (steinbergDiff d (z₁ * z₂)) =
      ℓ.1 (steinbergDiff d z₁) + (χ z₁ : C) * ℓ.1 (steinbergDiff d z₂) := by
  have h := ℓ.2 z₁⁻¹ (steinbergDiff d z₂)
  rw [steinbergAct_steinbergDiff, map_sub, inv_inv] at h
  calc
    ℓ.1 (steinbergDiff d (z₁ * z₂)) =
        (ℓ.1 (steinbergDiff d (z₁ * z₂)) - ℓ.1 (steinbergDiff d z₁)) +
          ℓ.1 (steinbergDiff d z₁) := by ring
    _ = ℓ.1 (steinbergDiff d z₁) + (χ z₁ : C) * ℓ.1 (steinbergDiff d z₂) := by
      rw [h, add_comm]

/-- **Steinberg Toric Multiplicity One for Nontrivial Characters**: over *any* field $F$ and any
coefficient field $C$, when $d \in F$ is nonsquare, $\chi|_{F^\times} = 1$, and $\chi \ne 1$, one
has an explicit $C$-linear isomorphism
$\mathrm{Hom}_{E^\times}(\mathrm{St}(F, C) \otimes \chi, C) \simeq_C C$. -/
def steinbergToricHomEquivOfNeOne {d : F} (hd : ¬ IsSquare d)
    {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (hcent : ∀ c : Fˣ, χ (baseFieldUnitHom d c) = 1) (hχ : χ ≠ 1) :
    SteinbergToricHomSpace F C d χ ≃ₗ[C] C := by
  have hz₀_ex : ∃ z₀ : (QuadraticAlgebra F d 0)ˣ, χ z₀ ≠ 1 := by
    by_contra hall
    exact hχ (MonoidHom.ext fun z ↦ by_contra fun hne ↦ hall ⟨z, hne⟩)
  let z₀ : (QuadraticAlgebra F d 0)ˣ := Classical.choose hz₀_ex
  have hz₀ : χ z₀ ≠ 1 := Classical.choose_spec hz₀_ex
  have hden : (χ z₀ : C) - 1 ≠ 0 := fun h0 ↦ hz₀ (Units.ext (sub_eq_zero.mp h0))
  have hcent1 : ∀ c : Fˣ, (1 : Fˣ →* Cˣ) c * (1 : Fˣ →* Cˣ) c * χ (baseFieldUnitHom d c) = 1 :=
    fun c ↦ by simp [hcent c]
  let ℓ₀ : SteinbergToricHomSpace F C d χ :=
    ⟨(toricPeriodFunctional hd hcent1).1.comp (SteinbergSpace F C).subtype, fun z v ↦
      (toricPeriodFunctional hd hcent1).2 z v.1⟩
  have hℓ₀_diff : ∀ z : (QuadraticAlgebra F d 0)ˣ,
      ℓ₀.1 (steinbergDiff d z) = (χ z : C) - 1 := fun z ↦ by
    change (toricPeriodFunctional hd hcent1).1
      ((toricUnitHom d z)⁻¹ • unitBorelSection 1 1 - unitBorelSection 1 1) = (χ z : C) - 1
    rw [map_sub, ← map_inv (toricUnitHom d) z,
      (toricPeriodFunctional hd hcent1).2 z⁻¹ (unitBorelSection 1 1), inv_inv,
      toricPeriodFunctional_unitBorelSection hd hcent1, mul_one]
  exact {
    toFun := fun ℓ ↦ ℓ.1 (steinbergDiff d z₀) / ((χ z₀ : C) - 1)
    map_add' := fun ℓ₁ ℓ₂ ↦ add_div _ _ _
    map_smul' := fun r ℓ ↦ by
      simp only [LinearMap.smul_apply, Submodule.coe_smul_of_tower, smul_eq_mul,
        RingHom.id_apply, mul_div_assoc]
    invFun := fun r ↦ r • ℓ₀
    left_inv := fun ℓ ↦ by
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      have hdiff_eq : ∀ z : (QuadraticAlgebra F d 0)ˣ,
          (ℓ.1 (steinbergDiff d z₀) / ((χ z₀ : C) - 1)) * ℓ₀.1 (steinbergDiff d z) =
            ℓ.1 (steinbergDiff d z) := by
        intro z
        have h1 := steinbergToric_cocycle ℓ z z₀
        have h2 := steinbergToric_cocycle ℓ z₀ z
        rw [mul_comm z₀ z] at h2
        have hcomm : ((χ z₀ : C) - 1) * ℓ.1 (steinbergDiff d z) =
            ((χ z : C) - 1) * ℓ.1 (steinbergDiff d z₀) := by
          calc
            ((χ z₀ : C) - 1) * ℓ.1 (steinbergDiff d z)
                = (ℓ.1 (steinbergDiff d z₀) + (χ z₀ : C) * ℓ.1 (steinbergDiff d z)) -
                    (ℓ.1 (steinbergDiff d z) + ℓ.1 (steinbergDiff d z₀)) := by ring
            _ = (ℓ.1 (steinbergDiff d z) + (χ z : C) * ℓ.1 (steinbergDiff d z₀)) -
                  (ℓ.1 (steinbergDiff d z) + ℓ.1 (steinbergDiff d z₀)) := by rw [← h2, h1]
            _ = ((χ z : C) - 1) * ℓ.1 (steinbergDiff d z₀) := by ring
        rw [hℓ₀_diff z]
        calc
          (ℓ.1 (steinbergDiff d z₀) / ((χ z₀ : C) - 1)) * ((χ z : C) - 1)
              = (((χ z : C) - 1) * ℓ.1 (steinbergDiff d z₀)) / ((χ z₀ : C) - 1) := by ring
          _ = (((χ z₀ : C) - 1) * ℓ.1 (steinbergDiff d z)) / ((χ z₀ : C) - 1) := by rw [← hcomm]
          _ = ℓ.1 (steinbergDiff d z) := mul_div_cancel_left₀ _ hden
      conv_rhs => rw [steinberg_eq_sum_diff hd v]
      change (ℓ.1 (steinbergDiff d z₀) / ((χ z₀ : C) - 1)) * ℓ₀.1 v = _
      conv_lhs => rw [steinberg_eq_sum_diff hd v]
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        mul_comm _ (v.1.toFun _), mul_assoc, hdiff_eq]
    right_inv := fun r ↦ by
      change (r * ℓ₀.1 (steinbergDiff d z₀)) / ((χ z₀ : C) - 1) = r
      rw [hℓ₀_diff z₀, mul_div_cancel_right₀ r hden]
  }

/-- Dimension $1$ of `SteinbergToricHomSpace` for nontrivial characters $\chi \ne 1$ trivial on
$F^\times$. -/
theorem finrank_steinbergToricHomSpace_eq_one_of_ne_one {d : F} (hd : ¬ IsSquare d)
    {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (hcent : ∀ c : Fˣ, χ (baseFieldUnitHom d c) = 1) (hχ : χ ≠ 1) :
    Module.finrank C (SteinbergToricHomSpace F C d χ) = 1 := by
  rw [LinearEquiv.finrank_eq (steinbergToricHomEquivOfNeOne hd hcent hχ), Module.finrank_self]

/-- **Steinberg Trivial-Character Vanishing**: over any finite field $F$ and characteristic-zero
coefficient field $C$, when $d \in F$ is nonsquare,
$\mathrm{Hom}_{E^\times}(\mathrm{St}(F, C), C) = 0$. -/
theorem finrank_steinbergToricHomSpace_one_eq_zero [Finite F] [CharZero C] {d : F}
    (hd : ¬ IsSquare d) :
    Module.finrank C (SteinbergToricHomSpace F C d 1) = 0 := by
  have hsub : Subsingleton (SteinbergToricHomSpace F C d 1) := by
    have _ : Finite (QuadraticAlgebra F d 0) := by
      let e : QuadraticAlgebra F d 0 ≃ F × F :=
        ⟨fun z ↦ (z.re, z.im), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact Finite.of_equiv (F × F) e.symm
    have _ : Finite (QuadraticAlgebra F d 0)ˣ :=
      Finite.of_injective (fun u : (QuadraticAlgebra F d 0)ˣ ↦ (u : QuadraticAlgebra F d 0))
        fun _ _ ↦ Units.ext
    refine Subsingleton.intro fun ℓ₁ ℓ₂ ↦ ?_
    have hzero : ∀ ℓ : SteinbergToricHomSpace F C d 1,
        ∀ z : (QuadraticAlgebra F d 0)ˣ, ℓ.1 (steinbergDiff d z) = 0 := by
      intro ℓ z
      have hpow : ∀ n : ℕ, ℓ.1 (steinbergDiff d (z ^ n)) = (n : C) * ℓ.1 (steinbergDiff d z) := by
        intro n
        induction n with
        | zero =>
          rw [pow_zero, Nat.cast_zero, zero_mul]
          simpa using congr_arg ℓ.1 (steinbergDiff_baseField (C := C) d 1)
        | succ k ih =>
          rw [pow_succ, steinbergToric_cocycle ℓ (z ^ k) z, ih, MonoidHom.one_apply,
            Units.val_one, one_mul, Nat.cast_add, Nat.cast_one]
          ring
      have hord_pos : 0 < orderOf z := orderOf_pos_iff.mpr (isOfFinOrder_of_finite z)
      have hzn : z ^ orderOf z = baseFieldUnitHom d 1 := by rw [pow_orderOf_eq_one, map_one]
      have h0 : (orderOf z : C) * ℓ.1 (steinbergDiff d z) = 0 := by
        rw [← hpow (orderOf z), hzn, steinbergDiff_baseField, map_zero]
      exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hord_pos.ne')
    have hall : ∀ ℓ : SteinbergToricHomSpace F C d 1, ∀ v : SteinbergSpace F C, ℓ.1 v = 0 := by
      intro ℓ v
      rw [steinberg_eq_sum_diff hd v, map_sum]
      exact Finset.sum_eq_zero fun q _ ↦ by rw [map_smul, hzero ℓ, smul_zero]
    exact Subtype.ext (LinearMap.ext fun v ↦ (hall ℓ₁ v).trans (hall ℓ₂ v).symm)
  exact Module.finrank_zero_of_subsingleton

/-- Canonical $F$-algebra embedding $F[\sqrt{d}] \hookrightarrow \mathbb{H}[F, d, b]$ into the
quaternion algebra `QuaternionAlgebra F d 0 b` sending $\langle x, y \rangle \mapsto
\langle x, y, 0, 0 \rangle$. -/
def quatToricAlgHom (d b : F) :
    QuadraticAlgebra F d 0 →ₐ[F] QuaternionAlgebra F d 0 b where
  toFun z := ⟨z.re, z.im, 0, 0⟩
  map_one' := rfl
  map_mul' z₁ z₂ := by
    ext
    all_goals simp
  map_zero' := rfl
  map_add' _ _ := by
    ext
    all_goals simp
  commutes' c := by
    ext
    · change (algebraMap F (QuadraticAlgebra F d 0) c).re = c
      simp
    · change (algebraMap F (QuadraticAlgebra F d 0) c).im = 0
      simp
    · rfl
    · rfl

/-- Injectivity of `Automorphic.PrincipalToric.quatToricAlgHom`. -/
theorem quatToricAlgHom_injective (d b : F) :
    Function.Injective (quatToricAlgHom d b) := fun _ _ h ↦
  QuadraticAlgebra.ext (congr_arg QuaternionAlgebra.re h) (congr_arg QuaternionAlgebra.imI h)

/-- Induced torus unit-group embedding $(F[\sqrt{d}])^\times \hookrightarrow
(\mathbb{H}[F, d, b])^\times$. -/
def quatToricUnitHom (d b : F) :
    (QuadraticAlgebra F d 0)ˣ →* (QuaternionAlgebra F d 0 b)ˣ :=
  Units.map (quatToricAlgHom d b).toMonoidHom

/-- Injectivity of `Automorphic.PrincipalToric.quatToricUnitHom`. -/
theorem quatToricUnitHom_injective (d b : F) :
    Function.Injective (quatToricUnitHom d b) := fun _ _ h ↦
  Units.ext (quatToricAlgHom_injective d b (congr_arg Units.val h))

variable (F C) in
/-- One-dimensional trivial representation $1_{D^\times}$ of the quaternion unit group
$(\mathbb{H}[F, d, b])^\times$ over $C$. -/
structure TrivialQuatSpace (d b : F) where
  /-- Scalar coordinate in $C$. -/
  val : C

section TrivialQuatInstances

variable (d b : F)

instance : Zero (TrivialQuatSpace F C d b) := ⟨⟨0⟩⟩

instance : Add (TrivialQuatSpace F C d b) := ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

instance : Neg (TrivialQuatSpace F C d b) := ⟨fun u ↦ ⟨-u.val⟩⟩

instance : Sub (TrivialQuatSpace F C d b) := ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

instance : SMul C (TrivialQuatSpace F C d b) := ⟨fun r u ↦ ⟨r * u.val⟩⟩

instance : AddCommGroup (TrivialQuatSpace F C d b) where
  add_assoc _ _ _ := congr_arg TrivialQuatSpace.mk (add_assoc _ _ _)
  zero_add _ := congr_arg TrivialQuatSpace.mk (zero_add _)
  add_zero _ := congr_arg TrivialQuatSpace.mk (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := congr_arg TrivialQuatSpace.mk (neg_add_cancel _)
  add_comm _ _ := congr_arg TrivialQuatSpace.mk (add_comm _ _)
  sub_eq_add_neg _ _ := congr_arg TrivialQuatSpace.mk (sub_eq_add_neg _ _)

instance : Module C (TrivialQuatSpace F C d b) where
  one_smul _ := congr_arg TrivialQuatSpace.mk (one_mul _)
  mul_smul _ _ _ := congr_arg TrivialQuatSpace.mk (mul_assoc _ _ _)
  smul_zero _ := congr_arg TrivialQuatSpace.mk (mul_zero _)
  smul_add _ _ _ := congr_arg TrivialQuatSpace.mk (mul_add _ _ _)
  add_smul _ _ _ := congr_arg TrivialQuatSpace.mk (add_mul _ _ _)
  zero_smul _ := congr_arg TrivialQuatSpace.mk (zero_mul _)

instance : DistribMulAction (QuaternionAlgebra F d 0 b)ˣ (TrivialQuatSpace F C d b) where
  smul _ v := v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

end TrivialQuatInstances

omit [Field F] in
/-- Coordinate of zero in `TrivialQuatSpace`. -/
@[simp]
lemma TrivialQuatSpace.val_zero (d b : F) :
    (0 : TrivialQuatSpace F C d b).val = 0 := rfl

omit [Field F] in
/-- Coordinate of addition in `TrivialQuatSpace`. -/
@[simp]
lemma TrivialQuatSpace.val_add {d b : F} (u v : TrivialQuatSpace F C d b) :
    (u + v).val = u.val + v.val := rfl

omit [Field F] in
/-- Coordinate of scalar multiplication in `TrivialQuatSpace`. -/
@[simp]
lemma TrivialQuatSpace.val_smul_field {d b : F} (r : C) (v : TrivialQuatSpace F C d b) :
    (r • v).val = r * v.val := rfl

variable (F C) in
/-- Space $\mathrm{Hom}_{E^\times}(1_{D^\times} \otimes \chi, C)$ of $E^\times$-equivariant linear
forms on `TrivialQuatSpace F C d b`. -/
def QuatToricHomSpace (d b : F) (χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ) :
    Submodule C (TrivialQuatSpace F C d b →ₗ[C] C) where
  carrier := {ℓ | ∀ (z : (QuadraticAlgebra F d 0)ˣ) (v : TrivialQuatSpace F C d b),
    ℓ (quatToricUnitHom d b z • v) = (χ z⁻¹ : C) * ℓ v}
  add_mem' h₁ h₂ z v := by simp only [LinearMap.add_apply, h₁ z v, h₂ z v, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' r _ h z v := by
    simp only [LinearMap.smul_apply, smul_eq_mul, h z v]
    ring

/-- Explicit $C$-linear isomorphism $\mathrm{Hom}_{E^\times}(1_{D^\times}, C) \simeq_C C$ at the
trivial character $\chi = 1$. -/
def quatToricHomOneEquivField (d b : F) :
    QuatToricHomSpace F C d b 1 ≃ₗ[C] C where
  toFun ℓ := ℓ.1 ⟨1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨{
    toFun := fun v ↦ r * v.val
    map_add' := fun v₁ v₂ ↦ mul_add r v₁.val v₂.val
    map_smul' := fun s v ↦ by
      change r * (s * v.val) = s * (r * v.val)
      ring
  }, fun _ _ ↦ by
    simp only [MonoidHom.one_apply, Units.val_one, one_mul]
    rfl⟩
  left_inv ℓ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    have hv : v = v.val • (⟨1⟩ : TrivialQuatSpace F C d b) :=
      congr_arg TrivialQuatSpace.mk (mul_one v.val).symm
    conv_rhs => rw [hv]
    rw [map_smul, smul_eq_mul]
    exact mul_comm (ℓ.1 ⟨1⟩) v.val
  right_inv r := mul_one r

/-- Dimension $1$ of `QuatToricHomSpace` at $\chi = 1$ and dimension $0$ whenever $\chi \ne 1$. -/
theorem finrank_quatToricHomSpace_dichotomy (d b : F)
    (χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ) :
    (χ = 1 → Module.finrank C (QuatToricHomSpace F C d b χ) = 1) ∧
    (χ ≠ 1 → Module.finrank C (QuatToricHomSpace F C d b χ) = 0) := by
  refine ⟨fun h1 ↦ ?_, fun hne ↦ ?_⟩
  · subst h1
    rw [LinearEquiv.finrank_eq (quatToricHomOneEquivField d b), Module.finrank_self]
  · have hsub : Subsingleton (QuatToricHomSpace F C d b χ) := by
      have hz₀_ex : ∃ z₀ : (QuadraticAlgebra F d 0)ˣ, χ z₀ ≠ 1 := by
        by_contra hall
        exact hne (MonoidHom.ext fun z ↦ by_contra fun hz ↦ hall ⟨z, hz⟩)
      rcases hz₀_ex with ⟨z₀, hz₀⟩
      have hden : 1 - (χ z₀ : C) ≠ 0 := fun h0 ↦
        hz₀ (Units.ext (sub_eq_zero.mp h0).symm)
      refine Subsingleton.intro fun ℓ₁ ℓ₂ ↦ ?_
      have hall : ∀ ℓ : QuatToricHomSpace F C d b χ, ∀ v : TrivialQuatSpace F C d b, ℓ.1 v = 0 := by
        intro ℓ v
        have h := ℓ.2 z₀⁻¹ v
        change ℓ.1 v = (χ (z₀⁻¹)⁻¹ : C) * ℓ.1 v at h
        rw [inv_inv] at h
        have hmul : (1 - (χ z₀ : C)) * ℓ.1 v = 0 := by
          calc
            (1 - (χ z₀ : C)) * ℓ.1 v = ℓ.1 v - (χ z₀ : C) * ℓ.1 v := by ring
            _ = 0 := sub_eq_zero.mpr h
        exact (mul_eq_zero.mp hmul).resolve_left hden
      exact Subtype.ext (LinearMap.ext fun v ↦ (hall ℓ₁ v).trans (hall ℓ₂ v).symm)
    exact Module.finrank_zero_of_subsingleton

/-- **Nontrivial-Character Saito-Tunnell Sum Formula over Arbitrary Fields**: for *any* fields $F$
and $C$, nonsquare $d \in F$, $b \in F$, and $\chi \ne 1$ trivial on $F^\times$,
$\dim_C \mathrm{Hom}_{E^\times}(\mathrm{St} \otimes \chi, C) +
\dim_C \mathrm{Hom}_{E^\times}(1_{D^\times} \otimes \chi, C) = 1 + 0 = 1$. -/
theorem saito_tunnell_sum_of_ne_one {d : F} (hd : ¬ IsSquare d) (b : F)
    {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (hcent : ∀ c : Fˣ, χ (baseFieldUnitHom d c) = 1) (hχ : χ ≠ 1) :
    Module.finrank C (SteinbergToricHomSpace F C d χ) +
      Module.finrank C (QuatToricHomSpace F C d b χ) = 1 := by
  rw [finrank_steinbergToricHomSpace_eq_one_of_ne_one hd hcent hχ,
    (finrank_quatToricHomSpace_dichotomy d b χ).2 hχ]

/-- **Exact Complementary Saito-Tunnell Sum Formula**: for every character
$\chi : E^\times \to C^\times$ trivial on $F^\times$ (with $F$ finite, $\mathrm{char}(C) = 0$, and
$d \in F$ nonsquare),
$\dim_C \mathrm{Hom}_{E^\times}(\mathrm{St}(F, C) \otimes \chi, C) +
\dim_C \mathrm{Hom}_{E^\times}(1_{D^\times} \otimes \chi, C) = 1$. -/
theorem saito_tunnell_steinberg_quat_sum [Finite F] [CharZero C] {d : F} (hd : ¬ IsSquare d)
    (b : F) {χ : (QuadraticAlgebra F d 0)ˣ →* Cˣ}
    (hcent : ∀ c : Fˣ, χ (baseFieldUnitHom d c) = 1) :
    Module.finrank C (SteinbergToricHomSpace F C d χ) +
      Module.finrank C (QuatToricHomSpace F C d b χ) = 1 := by
  by_cases hχ : χ = 1
  · subst hχ
    rw [finrank_steinbergToricHomSpace_one_eq_zero hd,
      (finrank_quatToricHomSpace_dichotomy d b 1).1 rfl, zero_add]
  · exact saito_tunnell_sum_of_ne_one hd b hcent hχ

end SteinbergQuaternionDichotomy

section WitnessesAndSharpness

/-- $-1$ is not a square in $\mathbb{Q}$. -/
lemma not_isSquare_neg_one_rat : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩
  exact not_le_of_gt (by norm_num : (-1 : ℚ) < 0) (hr ▸ mul_self_nonneg r)

/-- Explicit non-scalar Pythagorean Gaussian torus unit
$\frac{3}{5} + \frac{4}{5}\sqrt{-1} \in (\mathbb{Q}(\sqrt{-1}))^\times$. -/
def pythagoreanUnit : (QuadraticAlgebra ℚ (-1) 0)ˣ :=
  Units.mkOfMulEqOne ⟨3 / 5, 4 / 5⟩ ⟨3 / 5, -(4 / 5)⟩ (by
    apply QuadraticAlgebra.ext
    · change (3 / 5 : ℚ) * (3 / 5) + (-1) * (4 / 5) * -(4 / 5) = 1
      norm_num
    · change (3 / 5 : ℚ) * -(4 / 5) + (4 / 5) * (3 / 5) + 0 * (4 / 5) * -(4 / 5) = 0
      norm_num)

/-- **Gaussian-Rational & Hamilton-Quaternion Toric Witness**: `pythagoreanUnit` is a non-scalar
torus unit embedding into both $\mathrm{GL}_2(\mathbb{Q})$ and the division quaternion group
$(\mathbb{H}[\mathbb{Q}])^\times$, and the unramified toric Hom space over $\mathbb{Q}$ has
dimension $1$. -/
theorem gaussian_rat_toric_witness :
    pythagoreanUnit ∉ (baseFieldUnitHom (-1 : ℚ)).range ∧
    (toricUnitHom (-1 : ℚ) pythagoreanUnit : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 4 / 5 ∧
    (quatToricUnitHom (-1 : ℚ) (-1 : ℚ) pythagoreanUnit :
      QuaternionAlgebra ℚ (-1) 0 (-1)).imI = 4 / 5 ∧
    Module.finrank ℚ (ToricHomSpace ℚ ℚ (-1) 1 1 1) = 1 := by
  refine ⟨?_, rfl, rfl, finrank_toricHomSpace_eq_one not_isSquare_neg_one_rat fun _ ↦ by simp⟩
  rintro ⟨c, hc⟩
  have him : (0 : ℚ) = 4 / 5 := congr_arg QuadraticAlgebra.im (congr_arg Units.val hc)
  norm_num at him

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- $-1$ is not a square in $\mathbb{F}_3 = \mathrm{ZMod}\;3$. -/
lemma not_isSquare_neg_one_zmod3 : ¬ IsSquare (-1 : ZMod 3) := by decide

/-- Quadratic sign character $(\mathbb{Z}/3\mathbb{Z})^\times \to \mathbb{Q}^\times$. -/
def zmod3SignHom : (ZMod 3)ˣ →* ℚˣ where
  toFun u := if (u : ZMod 3) = 1 then 1 else -1
  map_one' := by simp
  map_mul' u v := by
    have hu : (u : ZMod 3) = 1 ∨ (u : ZMod 3) = 2 := by
      fin_cases u
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hv : (v : ZMod 3) = 1 ∨ (v : ZMod 3) = 2 := by
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h22 : ((2 : ZMod 3) * 2) = 1 := rfl
    have h2ne1 : (2 : ZMod 3) ≠ 1 := by decide
    apply Units.ext
    rcases hu with hu | hu
    all_goals rcases hv with hv | hv
    all_goals simp [Units.val_mul, hu, hv, h22, h2ne1]

/-- Explicit nontrivial character $\chi_{\mathbb{F}_9} = \mathrm{sgn} \circ N_{\mathbb{F}_9 /
\mathbb{F}_3} : \mathbb{F}_9^\times \to \mathbb{Q}^\times$ trivial on $\mathbb{F}_3^\times$. -/
def f9NormSignChar : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ →* ℚˣ :=
  zmod3SignHom.comp (Units.map QuadraticAlgebra.norm)

/-- Explicit norm-$(-1)$ generator $1 + \sqrt{-1} \in \mathbb{F}_9^\times$. -/
def f9GenUnit : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ :=
  Units.mkOfMulEqOne ⟨1, 1⟩ ⟨2, 1⟩ (by decide)

/-- **Concrete $\mathbb{F}_9 / \mathbb{F}_3$ Saito-Tunnell Dichotomy Witness**: verifies both the
$\chi = \chi_{\mathbb{F}_9} \ne 1$ Steinberg branch $(1, 0)$ and the $\chi = 1$ quaternion branch
$(0, 1)$ on $\mathbb{F}_9 = \mathrm{QuadraticAlgebra}\;(\mathrm{ZMod}\;3)\;(-1)\;0$. -/
theorem f9_saito_tunnell_witness :
    (∀ c : (ZMod 3)ˣ, f9NormSignChar (baseFieldUnitHom (-1) c) = 1) ∧
    f9NormSignChar f9GenUnit = -1 ∧
    Module.finrank ℚ (ToricHomSpace (ZMod 3) ℚ (-1) 1 1 f9NormSignChar) = 1 ∧
    Module.finrank ℚ (SteinbergToricHomSpace (ZMod 3) ℚ (-1) f9NormSignChar) = 1 ∧
    Module.finrank ℚ (QuatToricHomSpace (ZMod 3) ℚ (-1) (-1) f9NormSignChar) = 0 ∧
    Module.finrank ℚ (SteinbergToricHomSpace (ZMod 3) ℚ (-1) 1) = 0 ∧
    Module.finrank ℚ (QuatToricHomSpace (ZMod 3) ℚ (-1) (-1) 1) = 1 := by
  have hcent : ∀ c : (ZMod 3)ˣ, f9NormSignChar (baseFieldUnitHom (-1) c) = 1 := by
    intro c
    have hc2 : (QuadraticAlgebra.norm ((baseFieldUnitHom (-1 : ZMod 3) c :
        (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ) : QuadraticAlgebra (ZMod 3) (-1) 0)) = 1 := by
      fin_cases c
      all_goals decide
    change (if QuadraticAlgebra.norm ((baseFieldUnitHom (-1 : ZMod 3) c :
        (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ) : QuadraticAlgebra (ZMod 3) (-1) 0) = 1
      then (1 : ℚˣ) else -1) = 1
    simp only [hc2, ↓reduceIte]
  have hval : f9NormSignChar f9GenUnit = -1 := by
    have hnorm : QuadraticAlgebra.norm (f9GenUnit : QuadraticAlgebra (ZMod 3) (-1) 0) ≠ 1 := by
      decide
    change (if QuadraticAlgebra.norm (f9GenUnit : QuadraticAlgebra (ZMod 3) (-1) 0) = 1
      then (1 : ℚˣ) else -1) = -1
    simp only [hnorm, ↓reduceIte]
  have hne : f9NormSignChar ≠ 1 := fun h1 ↦ by
    have h1val : f9NormSignChar f9GenUnit = 1 := by rw [h1, MonoidHom.one_apply]
    have hbad : (-1 : ℚˣ) = 1 := hval.symm.trans h1val
    exact absurd (congr_arg Units.val hbad) (by norm_num)
  exact ⟨hcent, hval,
    finrank_toricHomSpace_eq_one not_isSquare_neg_one_zmod3 fun c ↦ by simp [hcent c],
    finrank_steinbergToricHomSpace_eq_one_of_ne_one not_isSquare_neg_one_zmod3 hcent hne,
    (finrank_quatToricHomSpace_dichotomy (-1 : ZMod 3) (-1 : ZMod 3) f9NormSignChar).2 hne,
    finrank_steinbergToricHomSpace_one_eq_zero not_isSquare_neg_one_zmod3,
    (finrank_quatToricHomSpace_dichotomy (-1 : ZMod 3) (-1 : ZMod 3) 1).1 rfl⟩

local instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨not_isSquare_neg_one_rat⟩

/-- **Sharpness Counterexample 1 (Central-Character Mismatch)**: for $\mu_1 = \mu_2 = 1$ and
$\chi = \mathrm{id} : (\mathbb{Q}(\sqrt{-1}))^\times \to (\mathbb{Q}(\sqrt{-1}))^\times$ satisfying
$\chi(-1) = -1 \ne 1$, *both* the principal series toric Hom space and the quaternion toric Hom
space vanish simultaneously. -/
theorem central_mismatch_counterexample :
    (MonoidHom.id (QuadraticAlgebra ℚ (-1) 0)ˣ) (baseFieldUnitHom (-1) (-1 : ℚˣ)) ≠ 1 ∧
    Module.finrank (QuadraticAlgebra ℚ (-1) 0)
      (ToricHomSpace ℚ (QuadraticAlgebra ℚ (-1) 0) (-1) 1 1
        (MonoidHom.id (QuadraticAlgebra ℚ (-1) 0)ˣ)) = 0 ∧
    Module.finrank (QuadraticAlgebra ℚ (-1) 0)
      (QuatToricHomSpace ℚ (QuadraticAlgebra ℚ (-1) 0) (-1) (-1)
        (MonoidHom.id (QuadraticAlgebra ℚ (-1) 0)ˣ)) = 0 := by
  have hne_c : (MonoidHom.id (QuadraticAlgebra ℚ (-1) 0)ˣ)
      (baseFieldUnitHom (-1) (-1 : ℚˣ)) ≠ 1 := by
    intro h
    have hre : (-1 : ℚ) = 1 := congr_arg QuadraticAlgebra.re (congr_arg Units.val h)
    norm_num at hre
  have hne_hom : MonoidHom.id (QuadraticAlgebra ℚ (-1) 0)ˣ ≠ 1 := fun h1 ↦
    hne_c (by rw [h1, MonoidHom.one_apply])
  exact ⟨hne_c,
    finrank_toricHomSpace_eq_zero_of_central_ne_one (-1) 1 1 _ ⟨-1, by simpa using hne_c⟩,
    (finrank_quatToricHomSpace_dichotomy (-1) (-1) _).2 hne_hom⟩

/-- Positive-eigenline boundary representative $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} \in
\mathrm{GL}_2(F)$ for the split quadratic torus $d = 1$. -/
def splitPlusGL2 {F : Type*} [Field F] : GL (Fin 2) F where
  val := Matrix.of ![![(1 : F), 0], ![1, 1]]
  inv := Matrix.of ![![(1 : F), 0], ![-1, 1]]
  val_inv := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Negative-eigenline boundary representative $\begin{pmatrix} 1 & 0 \\ -1 & 1 \end{pmatrix} \in
\mathrm{GL}_2(F)$ for the split quadratic torus $d = 1$. -/
def splitMinusGL2 {F : Type*} [Field F] : GL (Fin 2) F := splitPlusGL2⁻¹

/-- **Failure of Bruhat-Iwasawa Factorization in the Split Case $d = 1$**: over *every* field $F$,
$1 \in F$ is a square and `splitPlusGL2` does not lie in $B(F) \cdot T_1(F)$. -/
theorem not_exists_borel_mul_split_torus {F : Type*} [Field F] :
    IsSquare (1 : F) ∧
    ¬ ∃ b ∈ upperBorelSubgroup F, ∃ z : (QuadraticAlgebra F 1 0)ˣ,
      (splitPlusGL2 : GL (Fin 2) F) = b * toricUnitHom 1 z := by
  refine ⟨⟨1, (mul_one 1).symm⟩, ?_⟩
  rintro ⟨b, hb, z, hfac⟩
  have hb10 : b 1 0 = 0 := hb
  have h10 : (1 : F) = b 1 1 * (z : QuadraticAlgebra F 1 0).im := by
    have h : (splitPlusGL2 : GL (Fin 2) F) 1 0 = (b * toricUnitHom (1 : F) z) 1 0 := by rw [hfac]
    change (1 : F) = (b.val * (toricUnitHom (1 : F) z).val) 1 0 at h
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    change (1 : F) = b 1 0 * (z : QuadraticAlgebra F 1 0).re +
      b 1 1 * (z : QuadraticAlgebra F 1 0).im at h
    rwa [hb10, zero_mul, zero_add] at h
  have h11 : (1 : F) = b 1 1 * (z : QuadraticAlgebra F 1 0).re := by
    have h : (splitPlusGL2 : GL (Fin 2) F) 1 1 = (b * toricUnitHom (1 : F) z) 1 1 := by rw [hfac]
    change (1 : F) = (b.val * (toricUnitHom (1 : F) z).val) 1 1 at h
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    change (1 : F) = b 1 0 * (1 * (z : QuadraticAlgebra F 1 0).im) +
      b 1 1 * (z : QuadraticAlgebra F 1 0).re at h
    rwa [hb10, zero_mul, zero_add] at h
  have hb11 : b 1 1 ≠ 0 := left_ne_zero_of_mul (h10 ▸ one_ne_zero)
  have hre_eq_im : (z : QuadraticAlgebra F 1 0).re = (z : QuadraticAlgebra F 1 0).im :=
    mul_left_cancel₀ hb11 (h11.symm.trans h10)
  have hnorm : IsUnit (QuadraticAlgebra.norm (z : QuadraticAlgebra F 1 0)) :=
    (QuadraticAlgebra.isUnit_iff_norm_isUnit).mp z.isUnit
  have hzero : QuadraticAlgebra.norm (z : QuadraticAlgebra F 1 0) = 0 := by
    rw [QuadraticAlgebra.norm_def, hre_eq_im]
    ring
  exact hnorm.ne_zero hzero

private lemma unramified_coset_indicator_eq {F C : Type*} [Field F] [Field C]
    {g₁ g₂ : GL (Fin 2) F} (hcos : borelCosetMk g₁ = borelCosetMk g₂) :
    (g₁⁻¹ • unitBorelSection (F := F) (C := C) 1 1) = g₂⁻¹ • unitBorelSection 1 1 := by
  rcases (borelCosetMk_eq_iff g₁ g₂).mp hcos with ⟨b, hb, rfl⟩
  apply PrincipalSeriesSpace.ext
  intro x
  simp only [PrincipalSeriesSpace.toFun_smul_gl]
  rcases eq_upperTriGL2_of_mem_upperBorelSubgroup ((upperBorelSubgroup F).inv_mem hb) with
    ⟨a, b', u, _, _, _, hb_inv⟩
  have hmul : x * (b * g₂)⁻¹ = (x * g₂⁻¹) * upperTriGL2 a b' u := by
    rw [← hb_inv]
    group
  by_cases hmem : x * g₂⁻¹ ∈ upperBorelSubgroup F
  · have hmem1 : x * (b * g₂)⁻¹ ∈ upperBorelSubgroup F := by
      rw [hmul]
      exact (upperBorelSubgroup F).mul_mem hmem (upperTriGL2_mem_upperBorelSubgroup a b' u)
    rcases eq_upperTriGL2_of_mem_upperBorelSubgroup hmem with ⟨a₀, b₀, u₀, _, _, _, h₀⟩
    rcases eq_upperTriGL2_of_mem_upperBorelSubgroup hmem1 with ⟨a₁, b₁, u₁, _, _, _, h₁⟩
    rw [h₀, h₁, unitBorelSection_upperTriGL2, unitBorelSection_upperTriGL2]
    simp
  · have hnot1 : x * (b * g₂)⁻¹ ∉ upperBorelSubgroup F := fun hmem1 ↦ hmem (by
      have heq : x * g₂⁻¹ = x * (b * g₂)⁻¹ * b := by group
      rw [heq]
      exact (upperBorelSubgroup F).mul_mem hmem1 hb)
    rw [unitBorelSection_eq_zero_of_not_mem 1 1 hnot1,
      unitBorelSection_eq_zero_of_not_mem 1 1 hmem]

private lemma unramified_eq_sum_cosets {F C : Type*} [Field F] [Field C]
    (f : PrincipalSeriesSpace F C 1 1) :
    f = ∑ x ∈ f.finite_cosetSupport'.toFinset,
      borelDescent f x • ((Quotient.out x)⁻¹ • unitBorelSection 1 1) := by
  classical
  apply PrincipalSeriesSpace.ext
  intro g
  rw [PrincipalSeriesSpace.toFun_sum]
  let x₀ : BorelCoset F := borelCosetMk g
  have hterm_zero : ∀ x ∈ f.finite_cosetSupport'.toFinset, x ≠ x₀ →
      (borelDescent f x • ((Quotient.out x)⁻¹ • unitBorelSection (F := F) (C := C) 1 1)).toFun g =
        0 := by
    intro x _ hne
    simp only [PrincipalSeriesSpace.toFun_smul_field, PrincipalSeriesSpace.toFun_smul_gl]
    have hnot : g * (Quotient.out x)⁻¹ ∉ upperBorelSubgroup F := fun hmem ↦ hne (by
      have hmk : borelCosetMk g = borelCosetMk (Quotient.out x) :=
        (borelCosetMk_eq_iff g (Quotient.out x)).mpr ⟨g * (Quotient.out x)⁻¹, hmem, by group⟩
      exact (Quotient.out_eq x).symm.trans hmk.symm)
    rw [unitBorelSection_eq_zero_of_not_mem 1 1 hnot, mul_zero]
  by_cases hx₀ : x₀ ∈ f.finite_cosetSupport'.toFinset
  · rw [Finset.sum_eq_single x₀ (fun x hx hne ↦ hterm_zero x hx hne)
      (fun hnot ↦ False.elim (hnot hx₀))]
    have hout : borelCosetMk (Quotient.out x₀) = borelCosetMk g := Quotient.out_eq x₀
    rw [unramified_coset_indicator_eq hout]
    simp only [x₀, borelDescent_mk, PrincipalSeriesSpace.toFun_smul_field,
      PrincipalSeriesSpace.toFun_smul_gl, mul_inv_cancel, unitBorelSection_one, mul_one]
  · rw [Finset.sum_eq_zero (fun x hx ↦ hterm_zero x hx (fun h ↦ hx₀ (h ▸ hx)))]
    by_contra hfg
    exact hx₀ ((Set.Finite.mem_toFinset f.finite_cosetSupport').mpr ⟨g, rfl, hfg⟩)

private lemma splitPlus_toric_mem_borel {F : Type*} [Field F] (z : (QuadraticAlgebra F 1 0)ˣ) :
    splitPlusGL2 * toricUnitHom 1 z * splitPlusGL2⁻¹ ∈ upperBorelSubgroup F := by
  change ((splitPlusGL2 (F := F)).val * (toricUnitHom (1 : F) z).val *
    ((splitPlusGL2 (F := F))⁻¹).val) 1 0 = 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  change ((1 : F) * (z : QuadraticAlgebra F 1 0).re + 1 * (z : QuadraticAlgebra F 1 0).im) * 1 +
    (1 * (1 * (z : QuadraticAlgebra F 1 0).im) + 1 * (z : QuadraticAlgebra F 1 0).re) * (-1) = 0
  ring

private lemma splitMinus_toric_mem_borel {F : Type*} [Field F] (z : (QuadraticAlgebra F 1 0)ˣ) :
    splitMinusGL2 * toricUnitHom 1 z * splitMinusGL2⁻¹ ∈ upperBorelSubgroup F := by
  change (((splitPlusGL2 (F := F))⁻¹).val * (toricUnitHom (1 : F) z).val *
    (splitPlusGL2 (F := F)).val) 1 0 = 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  change ((-1 : F) * (z : QuadraticAlgebra F 1 0).re + 1 * (z : QuadraticAlgebra F 1 0).im) * 1 +
    ((-1) * (1 * (z : QuadraticAlgebra F 1 0).im) + 1 * (z : QuadraticAlgebra F 1 0).re) * 1 = 0
  ring

/-- Boundary evaluation functional $f \mapsto f(\mathrm{splitPlusGL2})$ in the split toric Hom
space `ToricHomSpace F C 1 1 1 1`. -/
def splitPlusHom {F C : Type*} [Field F] [Field C] : ToricHomSpace F C 1 1 1 1 :=
  ⟨{
    toFun := fun f ↦ f.toFun splitPlusGL2
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  }, fun z f ↦ by
    rcases eq_upperTriGL2_of_mem_upperBorelSubgroup (splitPlus_toric_mem_borel z) with
      ⟨a, b', u, _, _, _, hb⟩
    have hmul : splitPlusGL2 * toricUnitHom 1 z = upperTriGL2 a b' u * splitPlusGL2 := by
      rw [← hb, inv_mul_cancel_right]
    change f.toFun (splitPlusGL2 * toricUnitHom 1 z) = (1 : C) * f.toFun splitPlusGL2
    rw [hmul, f.borel_covariant']
    simp⟩

/-- Boundary evaluation functional $f \mapsto f(\mathrm{splitMinusGL2})$ in the split toric Hom
space `ToricHomSpace F C 1 1 1 1`. -/
def splitMinusHom {F C : Type*} [Field F] [Field C] : ToricHomSpace F C 1 1 1 1 :=
  ⟨{
    toFun := fun f ↦ f.toFun splitMinusGL2
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  }, fun z f ↦ by
    rcases eq_upperTriGL2_of_mem_upperBorelSubgroup (splitMinus_toric_mem_borel z) with
      ⟨a, b', u, _, _, _, hb⟩
    have hmul : splitMinusGL2 * toricUnitHom 1 z = upperTriGL2 a b' u * splitMinusGL2 := by
      rw [← hb, inv_mul_cancel_right]
    change f.toFun (splitMinusGL2 * toricUnitHom 1 z) = (1 : C) * f.toFun splitMinusGL2
    rw [hmul, f.borel_covariant']
    simp⟩

/-- **Sharpness Counterexample 2 (Split Quadratic Case $d = 1$)**: over any field $F$ with
$\mathrm{char}(F) \ne 2$, $B(F) \backslash \mathrm{GL}_2(F)$ decomposes into three $T_1(F)$-orbits
(two boundary fixed points plus the open torus orbit), yielding an explicit $C$-linear isomorphism
$\mathrm{Hom}_{T_1(F)}(\mathrm{Ind}_{B(F)}^{\mathrm{GL}_2(F)}(1), C) \simeq_C C^3$ and proving
$\dim_C \mathrm{Hom}_{T_1(F)}(\mathrm{Ind}_{B(F)}^{\mathrm{GL}_2(F)}(1), C) = 3 \ne 1$. -/
def splitToricHomEquivFin3 {F C : Type*} [Field F] [Field C] (h2 : (2 : F) ≠ 0) :
    ToricHomSpace F C 1 1 1 1 ≃ₗ[C] (Fin 3 → C) := by
  let v₀ : PrincipalSeriesSpace F C 1 1 := (splitPlusGL2 : GL (Fin 2) F)⁻¹ • unitBorelSection 1 1
  let v₁ : PrincipalSeriesSpace F C 1 1 := (splitMinusGL2 : GL (Fin 2) F)⁻¹ • unitBorelSection 1 1
  let v₂ : PrincipalSeriesSpace F C 1 1 := unitBorelSection 1 1
  let augHom : ToricHomSpace F C 1 1 1 1 :=
    ⟨borelAugmentation F C, fun z f ↦ by simp [borelAugmentation_smul]⟩
  have hpm : splitPlusGL2 * (splitMinusGL2 : GL (Fin 2) F)⁻¹ ∉ upperBorelSubgroup F := by
    change ((splitPlusGL2 (F := F)).val * (splitPlusGL2 (F := F)).val) 1 0 ≠ 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (1 : F) * 1 + 1 * 1 ≠ 0
    simpa [one_add_one_eq_two] using h2
  have hmp : splitMinusGL2 * (splitPlusGL2 : GL (Fin 2) F)⁻¹ ∉ upperBorelSubgroup F := by
    change (((splitPlusGL2 (F := F))⁻¹).val * ((splitPlusGL2 (F := F))⁻¹).val) 1 0 ≠ 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (-1 : F) * 1 + 1 * (-1) ≠ 0
    intro h0
    apply h2
    calc
      (2 : F) = -((-1 : F) * 1 + 1 * (-1)) := by ring
      _ = 0 := by rw [h0, neg_zero]
  have hp1 : (splitPlusGL2 : GL (Fin 2) F)⁻¹ ∉ upperBorelSubgroup F := by
    change (-1 : F) ≠ 0
    exact neg_ne_zero.mpr one_ne_zero
  have hm1 : (splitMinusGL2 : GL (Fin 2) F)⁻¹ ∉ upperBorelSubgroup F := one_ne_zero
  exact {
    toFun := fun ℓ ↦ ![ℓ.1 v₀, ℓ.1 v₁, ℓ.1 v₂]
    map_add' := fun ℓ₁ ℓ₂ ↦ by
      ext i
      fin_cases i
      all_goals rfl
    map_smul' := fun r ℓ ↦ by
      ext i
      fin_cases i
      all_goals rfl
    invFun := fun c ↦ (c 0 - c 2) • splitPlusHom + (c 1 - c 2) • splitMinusHom + c 2 • augHom
    right_inv := fun c ↦ by
      have hp0 : splitPlusHom.1 v₀ = 1 := by
        change v₂.toFun (splitPlusGL2 * splitPlusGL2⁻¹) = 1
        rw [mul_inv_cancel, unitBorelSection_one]
      have hp1v : splitPlusHom.1 v₁ = 0 :=
        unitBorelSection_eq_zero_of_not_mem 1 1 hpm
      have hp2 : splitPlusHom.1 v₂ = 0 :=
        unitBorelSection_eq_zero_of_not_mem 1 1
          (show splitPlusGL2 ∉ upperBorelSubgroup F from one_ne_zero)
      have hm0 : splitMinusHom.1 v₀ = 0 :=
        unitBorelSection_eq_zero_of_not_mem 1 1 hmp
      have hm1v : splitMinusHom.1 v₁ = 1 := by
        change v₂.toFun (splitMinusGL2 * splitMinusGL2⁻¹) = 1
        rw [mul_inv_cancel, unitBorelSection_one]
      have hm2 : splitMinusHom.1 v₂ = 0 :=
        unitBorelSection_eq_zero_of_not_mem 1 1 hp1
      have ha0 : augHom.1 v₀ = 1 := by
        change borelAugmentation F C (splitPlusGL2⁻¹ • v₂) = 1
        rw [borelAugmentation_smul, borelAugmentation_unitBorelSection]
      have ha1 : augHom.1 v₁ = 1 := by
        change borelAugmentation F C (splitMinusGL2⁻¹ • v₂) = 1
        rw [borelAugmentation_smul, borelAugmentation_unitBorelSection]
      have ha2 : augHom.1 v₂ = 1 := borelAugmentation_unitBorelSection
      ext i
      fin_cases i
      · change ((c 0 - c 2) * splitPlusHom.1 v₀ + (c 1 - c 2) * splitMinusHom.1 v₀) +
            c 2 * augHom.1 v₀ = c 0
        rw [hp0, hm0, ha0]
        ring
      · change ((c 0 - c 2) * splitPlusHom.1 v₁ + (c 1 - c 2) * splitMinusHom.1 v₁) +
            c 2 * augHom.1 v₁ = c 1
        rw [hp1v, hm1v, ha1]
        ring
      · change ((c 0 - c 2) * splitPlusHom.1 v₂ + (c 1 - c 2) * splitMinusHom.1 v₂) +
            c 2 * augHom.1 v₂ = c 2
        rw [hp2, hm2, ha2]
        ring
    left_inv := fun ℓ ↦ by
      let L : ToricHomSpace F C 1 1 1 1 :=
        (ℓ.1 v₀ - ℓ.1 v₂) • splitPlusHom + (ℓ.1 v₁ - ℓ.1 v₂) • splitMinusHom + ℓ.1 v₂ • augHom
      have hLv₀ : L.1 v₀ = ℓ.1 v₀ := by
        have hp0 : splitPlusHom.1 v₀ = 1 := by
          change v₂.toFun (splitPlusGL2 * splitPlusGL2⁻¹) = 1
          rw [mul_inv_cancel, unitBorelSection_one]
        have hm0 : splitMinusHom.1 v₀ = 0 := unitBorelSection_eq_zero_of_not_mem 1 1 hmp
        have ha0 : augHom.1 v₀ = 1 := by
          change borelAugmentation F C (splitPlusGL2⁻¹ • v₂) = 1
          rw [borelAugmentation_smul, borelAugmentation_unitBorelSection]
        change ((ℓ.1 v₀ - ℓ.1 v₂) * splitPlusHom.1 v₀ +
          (ℓ.1 v₁ - ℓ.1 v₂) * splitMinusHom.1 v₀) + ℓ.1 v₂ * augHom.1 v₀ = ℓ.1 v₀
        rw [hp0, hm0, ha0]
        ring
      have hLv₁ : L.1 v₁ = ℓ.1 v₁ := by
        have hp1v : splitPlusHom.1 v₁ = 0 := unitBorelSection_eq_zero_of_not_mem 1 1 hpm
        have hm1v : splitMinusHom.1 v₁ = 1 := by
          change v₂.toFun (splitMinusGL2 * splitMinusGL2⁻¹) = 1
          rw [mul_inv_cancel, unitBorelSection_one]
        have ha1 : augHom.1 v₁ = 1 := by
          change borelAugmentation F C (splitMinusGL2⁻¹ • v₂) = 1
          rw [borelAugmentation_smul, borelAugmentation_unitBorelSection]
        change ((ℓ.1 v₀ - ℓ.1 v₂) * splitPlusHom.1 v₁ +
          (ℓ.1 v₁ - ℓ.1 v₂) * splitMinusHom.1 v₁) + ℓ.1 v₂ * augHom.1 v₁ = ℓ.1 v₁
        rw [hp1v, hm1v, ha1]
        ring
      have hLv₂ : L.1 v₂ = ℓ.1 v₂ := by
        have hp2 : splitPlusHom.1 v₂ = 0 :=
          unitBorelSection_eq_zero_of_not_mem 1 1
            (show splitPlusGL2 ∉ upperBorelSubgroup F from one_ne_zero)
        have hm2 : splitMinusHom.1 v₂ = 0 := unitBorelSection_eq_zero_of_not_mem 1 1 hp1
        have ha2 : augHom.1 v₂ = 1 := borelAugmentation_unitBorelSection
        change ((ℓ.1 v₀ - ℓ.1 v₂) * splitPlusHom.1 v₂ +
          (ℓ.1 v₁ - ℓ.1 v₂) * splitMinusHom.1 v₂) + ℓ.1 v₂ * augHom.1 v₂ = ℓ.1 v₂
        rw [hp2, hm2, ha2]
        ring
      have hcos : ∀ g : GL (Fin 2) F, L.1 (g⁻¹ • v₂) = ℓ.1 (g⁻¹ • v₂) := by
        intro g
        by_cases hplus : g 1 1 = g 1 0
        · have hb : g * splitPlusGL2⁻¹ ∈ upperBorelSubgroup F := by
            change (g.val * ((splitPlusGL2 (F := F))⁻¹).val) 1 0 = 0
            rw [Matrix.mul_apply, Fin.sum_univ_two]
            change g 1 0 * 1 + g 1 1 * (-1) = 0
            rw [hplus]
            ring
          have hmk : borelCosetMk g = borelCosetMk splitPlusGL2 :=
            (borelCosetMk_eq_iff g splitPlusGL2).mpr ⟨g * splitPlusGL2⁻¹, hb, by group⟩
          rw [unramified_coset_indicator_eq hmk]
          exact hLv₀
        · by_cases hminus : g 1 1 = -g 1 0
          · have hb : g * splitMinusGL2⁻¹ ∈ upperBorelSubgroup F := by
              change (g.val * (splitPlusGL2 (F := F)).val) 1 0 = 0
              rw [Matrix.mul_apply, Fin.sum_univ_two]
              change g 1 0 * 1 + g 1 1 * 1 = 0
              rw [hminus]
              ring
            have hmk : borelCosetMk g = borelCosetMk splitMinusGL2 :=
              (borelCosetMk_eq_iff g splitMinusGL2).mpr ⟨g * splitMinusGL2⁻¹, hb, by group⟩
            rw [unramified_coset_indicator_eq hmk]
            exact hLv₁
          · have hN : g 1 1 ^ 2 - g 1 0 ^ 2 ≠ 0 := by
              have hfac : g 1 1 ^ 2 - g 1 0 ^ 2 = (g 1 1 - g 1 0) * (g 1 1 + g 1 0) := by ring
              rw [hfac]
              exact mul_ne_zero (sub_ne_zero.mpr hplus)
                (fun hsum ↦ hminus (eq_neg_of_add_eq_zero_left hsum))
            let zg : (QuadraticAlgebra F 1 0)ˣ := Units.mkOfMulEqOne ⟨g 1 1, g 1 0⟩
              ⟨g 1 1 / (g 1 1 ^ 2 - g 1 0 ^ 2), -(g 1 0 / (g 1 1 ^ 2 - g 1 0 ^ 2))⟩ (by
                apply QuadraticAlgebra.ext
                · change g 1 1 * (g 1 1 / (g 1 1 ^ 2 - g 1 0 ^ 2)) +
                    1 * g 1 0 * -(g 1 0 / (g 1 1 ^ 2 - g 1 0 ^ 2)) = 1
                  calc
                    g 1 1 * (g 1 1 / (g 1 1 ^ 2 - g 1 0 ^ 2)) +
                        1 * g 1 0 * -(g 1 0 / (g 1 1 ^ 2 - g 1 0 ^ 2))
                        = (g 1 1 ^ 2 - g 1 0 ^ 2) / (g 1 1 ^ 2 - g 1 0 ^ 2) := by ring
                    _ = 1 := div_self hN
                · change g 1 1 * -(g 1 0 / (g 1 1 ^ 2 - g 1 0 ^ 2)) +
                    g 1 0 * (g 1 1 / (g 1 1 ^ 2 - g 1 0 ^ 2)) +
                    0 * g 1 0 * -(g 1 0 / (g 1 1 ^ 2 - g 1 0 ^ 2)) = 0
                  ring)
            have hb : g * (toricUnitHom 1 zg)⁻¹ ∈ upperBorelSubgroup F := by
              change (g.val * ((toricUnitHom 1 zg)⁻¹).val) 1 0 = 0
              rw [Matrix.mul_apply, Fin.sum_univ_two, coe_inv_toricUnitHom]
              change g 1 0 * (g 1 1 / (g 1 1 ^ 2 - g 1 0 ^ 2)) +
                g 1 1 * -(g 1 0 / (g 1 1 ^ 2 - g 1 0 ^ 2)) = 0
              ring
            have hmk : borelCosetMk g = borelCosetMk (toricUnitHom 1 zg) :=
              (borelCosetMk_eq_iff g (toricUnitHom 1 zg)).mpr
                ⟨g * (toricUnitHom 1 zg)⁻¹, hb, by group⟩
            rw [unramified_coset_indicator_eq hmk, ← map_inv, L.2 zg⁻¹ v₂, ℓ.2 zg⁻¹ v₂, hLv₂]
      apply Subtype.ext
      apply LinearMap.ext
      intro f
      change L.1 f = ℓ.1 f
      conv_lhs => rw [unramified_eq_sum_cosets f]
      conv_rhs => rw [unramified_eq_sum_cosets f]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [L.1.map_smul, ℓ.1.map_smul, hcos]
  }

/-- **Split Torus Multiplicity-One Failure**: over every field $F$ with $\mathrm{char}(F) \ne 2$,
$\dim_C \mathrm{Hom}_{T_1(F)}(\mathrm{Ind}_{B(F)}^{\mathrm{GL}_2(F)}(1), C) = 3$ (hence $\ge 2$ and
$\ne 1$). -/
theorem finrank_split_toricHomSpace_eq_three {F C : Type*} [Field F] [Field C]
    (h2 : (2 : F) ≠ 0) :
    Module.finrank C (ToricHomSpace F C 1 1 1 1) = 3 ∧
    2 ≤ Module.finrank C (ToricHomSpace F C 1 1 1 1) ∧
    Module.finrank C (ToricHomSpace F C 1 1 1 1) ≠ 1 := by
  have h3 : Module.finrank C (ToricHomSpace F C 1 1 1 1) = 3 := by
    rw [LinearEquiv.finrank_eq (splitToricHomEquivFin3 (C := C) h2), Module.finrank_fin_fun]
  rw [h3]
  decide

/-- Concrete unit vector in the trivial representation of `ℍ[ℚ, -1, -1]ˣ` over `ℚ`. -/
def ratHamiltonTrivialVec : TrivialQuatSpace ℚ ℚ (-1) (-1) := ⟨1⟩

/-- Concrete unit vector in the trivial representation of `ℍ[ZMod 3, -1, -1]ˣ` over `ℚ`. -/
def f3QuatTrivialVec : TrivialQuatSpace (ZMod 3) ℚ (-1) (-1) := ⟨1⟩

end WitnessesAndSharpness

end Automorphic.PrincipalToric
