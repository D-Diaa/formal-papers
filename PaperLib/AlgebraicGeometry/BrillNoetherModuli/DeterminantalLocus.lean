module

public import PaperLib.AlgebraicGeometry.Curves.BrillNoether
public import Mathlib.Algebra.DualNumber
public import TauCeti.RingTheory.FittingIdeal.Basic

import PaperLib.RingTheory.FittingIdeal.Basic
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Content
import TauCeti.RingTheory.FittingIdeal.Determinant

/-!
# Determinantal Kernel-Dimension Ideals, Zariski Tangent Maps, and Porteous Codimension

This module develops the algebraic and scheme-theoretic determinantal theory of two-term linear
complexes $\varphi : E \to F$ over commutative rings, modeling the determinantal Brill–Noether
loci $\mathcal{W}^r(\varphi) \hookrightarrow \mathrm{Spec}(R)$, their Fitting-ideal and
base-change compatibilities, their Porteous expected codimension, and their first-order Zariski
tangent characterization via the Petri–Kodaira–Spencer map:

* **Determinantal ideals and subschemes**: `LinearMap.kerDimIdeal` defines
  $I_{\ker \ge k}(\varphi) = \mathrm{minors}_{e + 1 - k}(\mathrm{im}(\varphi))$ for $k \le e$ and
  $\top$ for $k > e$, cutting out `AlgebraicGeometry.determinantalBrillNoetherSubscheme` via the
  closed immersion `AlgebraicGeometry.determinantalBrillNoetherSubschemeι`.
* **Deformations, Petri–Kodaira–Spencer maps, and Porteous codimension**:
  `LinearMap.firstOrderDeform` forms $\Phi(\varphi_0, \delta) : R[\varepsilon] \otimes_R E \to
  R[\varepsilon] \otimes_R F$, `LinearMap.petriTangentMap` projects $\delta$ to
  $\ker(\varphi_0) \to \mathrm{coker}(\varphi_0)$, and `AlgebraicGeometry.porteousCodim` sets
  $\mathrm{codim}_{\mathrm{Port}}(e, f, k) := k(f - e + k) \in \mathbb{Z}$.
* **Fitting-ideal, base-change, fiber, and Zariski tangent theorems**:
  `LinearMap.kerDimIdeal_monotone`, `LinearMap.kerDimIdeal_eq_fittingIdeal_coker`,
  `LinearMap.kerDimIdeal_baseChange`, `LinearMap.kerDimIdeal_le_prime_iff`,
  `LinearMap.zeroLocus_kerDimIdeal`, `LinearMap.kerDimIdeal_eq_bot_iff`,
  `AlgebraicGeometry.porteousCodim_eq_sub_brillNoetherNumber`,
  `LinearMap.firstOrderDeform_tangent_tfae`, `LinearMap.petriTangentMap_surjective`,
  `LinearMap.finrank_sub_finrank_ker_petriTangentMap`, and the diagonal witness
  `AlgebraicGeometry.diagPolyLinearMap`.

## Main declarations

* `LinearMap.kerDimIdeal`, `AlgebraicGeometry.determinantalBrillNoetherSubscheme`,
  `AlgebraicGeometry.determinantalBrillNoetherSubschemeι`, `LinearMap.firstOrderDeform`,
  `LinearMap.petriTangentMap`, `AlgebraicGeometry.porteousCodim`.
* `LinearMap.kerDimIdeal_monotone`, `LinearMap.kerDimIdeal_eq_fittingIdeal_coker`,
  `LinearMap.kerDimIdeal_baseChange`, `LinearMap.kerDimIdeal_le_prime_iff`,
  `LinearMap.zeroLocus_kerDimIdeal`, `LinearMap.kerDimIdeal_eq_bot_iff`.
* `AlgebraicGeometry.porteousCodim_eq_mul_of_sub_eq`,
  `AlgebraicGeometry.porteousCodim_eq_sub_brillNoetherNumber`,
  `LinearMap.firstOrderDeform_tangent_tfae`, `LinearMap.petriTangentMap_surjective`,
  `LinearMap.finrank_sub_finrank_ker_petriTangentMap`.
* `AlgebraicGeometry.diagPolyLinearMap`, `AlgebraicGeometry.diagZeroLinearMap`,
  `AlgebraicGeometry.diagObstructedDeform`, `AlgebraicGeometry.diagTangentDeform`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory LinearMap Module Polynomial TensorProduct

/-! ### Determinantal kernel-dimension ideals and affine Brill–Noether subschemes -/

namespace LinearMap

section KerDimIdealDefs

/-- For a finite free $R$-module $E$ of rank $e = \mathrm{rk}_R(E)$ and an $R$-linear map
$\varphi : E \to F$, the **determinantal kernel-dimension ideal** $I_{\ker \ge k}(\varphi) \le R$
is the ideal of $(e + 1 - k) \times (e + 1 - k)$ minors of $\mathrm{im}(\varphi)$ when $k \le e$,
and the unit ideal $\top$ when $k > e$. -/
@[nolint unusedArguments]
def kerDimIdeal {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [Module.Free R E] [Module.Finite R E] [AddCommGroup F] [Module R F]
    (φ : E →ₗ[R] F) (k : ℕ) : Ideal R :=
  if k ≤ Module.finrank R E then
    (LinearMap.range φ).minorsIdeal (Module.finrank R E + 1 - k)
  else
    ⊤

/-- Unfolded definition of `LinearMap.kerDimIdeal`. -/
theorem kerDimIdeal_def {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [Module.Free R E] [Module.Finite R E] [AddCommGroup F] [Module R F]
    (φ : E →ₗ[R] F) (k : ℕ) :
    φ.kerDimIdeal k =
      if k ≤ Module.finrank R E then
        (LinearMap.range φ).minorsIdeal (Module.finrank R E + 1 - k)
      else
        ⊤ :=
  rfl

/-- When $k \le \mathrm{rk}_R(E)$, `LinearMap.kerDimIdeal φ k` equals the ideal of
$(\mathrm{rk}_R(E) + 1 - k) \times (\mathrm{rk}_R(E) + 1 - k)$ minors of $\mathrm{im}(\varphi)$. -/
theorem kerDimIdeal_of_le {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [Module.Free R E] [Module.Finite R E] [AddCommGroup F] [Module R F]
    (φ : E →ₗ[R] F) {k : ℕ} (hk : k ≤ Module.finrank R E) :
    φ.kerDimIdeal k = (LinearMap.range φ).minorsIdeal (Module.finrank R E + 1 - k) := by
  simp only [kerDimIdeal_def, hk, ↓reduceIte]

/-- When $\mathrm{rk}_R(E) < k$, `LinearMap.kerDimIdeal φ k` equals the unit ideal $\top$. -/
@[simp, grind =]
theorem kerDimIdeal_of_lt {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [Module.Free R E] [Module.Finite R E] [AddCommGroup F] [Module R F]
    (φ : E →ₗ[R] F) {k : ℕ} (hk : Module.finrank R E < k) :
    φ.kerDimIdeal k = ⊤ := by
  simp only [kerDimIdeal_def, not_le.mpr hk, ↓reduceIte]

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [Module.Free R E] [Module.Finite R E] [AddCommGroup F] [Module R F]

/-- Over every commutative ring $R$, the zeroth determinantal kernel-dimension ideal vanishes:
$I_{\ker \ge 0}(\varphi) = \bot$. -/
@[simp, grind =]
theorem kerDimIdeal_zero (φ : E →ₗ[R] F) : φ.kerDimIdeal 0 = ⊥ := by
  rw [kerDimIdeal_of_le φ (Nat.zero_le _), Nat.sub_zero]
  nontriviality R
  classical
  let b := Module.finBasis R E
  let s : Finset F := Finset.univ.image fun i ↦ φ (b i)
  refine Submodule.minorsIdeal_eq_bot_of_le_span_finset (s := s) ?_
    (Finset.card_image_le.trans_lt (by simp))
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
  refine (Submodule.map_span_le _ _ _).mpr ?_ (Submodule.mem_map_of_mem hx)
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- Stepwise monotonicity of determinantal kernel-dimension ideals:
$I_{\ker \ge k}(\varphi) \le I_{\ker \ge k + 1}(\varphi)$ for all $k \in \mathbb{N}$. -/
theorem kerDimIdeal_le_succ (φ : E →ₗ[R] F) (k : ℕ) :
    φ.kerDimIdeal k ≤ φ.kerDimIdeal (k + 1) := by
  rcases lt_trichotomy k (Module.finrank R E) with hk | rfl | hk
  · rw [φ.kerDimIdeal_of_le hk.le, φ.kerDimIdeal_of_le hk]
    exact (LinearMap.range φ).minorsIdeal_antitone (by omega)
  · rw [φ.kerDimIdeal_of_lt (Nat.lt_succ_self _)]
    exact le_top
  · rw [φ.kerDimIdeal_of_lt (Nat.lt_succ_of_lt hk)]
    exact le_top

/-- Monotonicity of `LinearMap.kerDimIdeal φ` on $\mathbb{N}$:
$k_1 \le k_2 \implies I_{\ker \ge k_1}(\varphi) \le I_{\ker \ge k_2}(\varphi)$. -/
theorem kerDimIdeal_monotone (φ : E →ₗ[R] F) : Monotone φ.kerDimIdeal :=
  monotone_nat_of_le_succ φ.kerDimIdeal_le_succ

end KerDimIdealDefs

end LinearMap

namespace AlgebraicGeometry

section SubschemeAndPorteousDefs

universe u

/-- For a finite free $R$-module $E$, an $R$-module $F$, an $R$-linear map $\varphi : E \to F$, and
a projective rank $r \in \mathbb{N}$ (corresponding to section dimension $k = r + 1$), the
**determinantal Brill–Noether subscheme** $\mathcal{W}^r(\varphi)$ of $\mathrm{Spec}(R)$ is
$\mathrm{Spec}(R / I_{\ker \ge r + 1}(\varphi))$. -/
def determinantalBrillNoetherSubscheme {R E F : Type u} [CommRing R] [AddCommGroup E]
    [Module R E] [Module.Free R E] [Module.Finite R E] [AddCommGroup F] [Module R F]
    (φ : E →ₗ[R] F) (r : ℕ) : Scheme.{u} :=
  Spec (.of (R ⧸ φ.kerDimIdeal (r + 1)))

/-- Unfolded definition of `AlgebraicGeometry.determinantalBrillNoetherSubscheme`. -/
theorem determinantalBrillNoetherSubscheme_def {R E F : Type u} [CommRing R] [AddCommGroup E]
    [Module R E] [Module.Free R E] [Module.Finite R E] [AddCommGroup F] [Module R F]
    (φ : E →ₗ[R] F) (r : ℕ) :
    determinantalBrillNoetherSubscheme φ r = Spec (.of (R ⧸ φ.kerDimIdeal (r + 1))) :=
  rfl

/-- The canonical affine closed immersion
$\mathcal{W}^r(\varphi) = \mathrm{Spec}(R / I_{\ker \ge r + 1}(\varphi)) \hookrightarrow
\mathrm{Spec}(R)$ induced by the quotient homomorphism $R \to R / I_{\ker \ge r + 1}(\varphi)$. -/
def determinantalBrillNoetherSubschemeι {R E F : Type u} [CommRing R] [AddCommGroup E]
    [Module R E] [Module.Free R E] [Module.Finite R E] [AddCommGroup F] [Module R F]
    (φ : E →ₗ[R] F) (r : ℕ) :
    determinantalBrillNoetherSubscheme φ r ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (φ.kerDimIdeal (r + 1))))

/-- Unfolded definition of `AlgebraicGeometry.determinantalBrillNoetherSubschemeι`. -/
theorem determinantalBrillNoetherSubschemeι_def {R E F : Type u} [CommRing R] [AddCommGroup E]
    [Module R E] [Module.Free R E] [Module.Finite R E] [AddCommGroup F] [Module R F]
    (φ : E →ₗ[R] F) (r : ℕ) :
    determinantalBrillNoetherSubschemeι φ r =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (φ.kerDimIdeal (r + 1)))) :=
  rfl

/-- The canonical morphism `determinantalBrillNoetherSubschemeι φ r` is a closed immersion of
schemes. -/
instance isClosedImmersion_determinantalBrillNoetherSubschemeι {R E F : Type u} [CommRing R]
    [AddCommGroup E] [Module R E] [Module.Free R E] [Module.Finite R E] [AddCommGroup F]
    [Module R F] (φ : E →ₗ[R] F) (r : ℕ) :
    IsClosedImmersion (determinantalBrillNoetherSubschemeι φ r) :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.mk (φ.kerDimIdeal (r + 1))))
    Ideal.Quotient.mk_surjective

end SubschemeAndPorteousDefs

/-- The **Porteous expected codimension** $\mathrm{codim}_{\mathrm{Port}}(e, f, k) := k(f - e + k)$
in $\mathbb{Z}$ of the locus $\{\dim \ker \ge k\}$ for linear maps of rank $(e \to f)$. -/
def porteousCodim (e f k : ℤ) : ℤ :=
  k * (f - e + k)

/-- Unfolded definition of `AlgebraicGeometry.porteousCodim`. -/
theorem porteousCodim_def (e f k : ℤ) : porteousCodim e f k = k * (f - e + k) :=
  rfl

/-- The Porteous expected codimension vanishes when the target kernel dimension is $k = 0$:
$\mathrm{codim}_{\mathrm{Port}}(e, f, 0) = 0$. -/
@[simp, grind =]
theorem porteousCodim_zero_right (e f : ℤ) : porteousCodim e f 0 = 0 := by
  rw [porteousCodim_def, zero_mul]

/-- **Porteous–Brill–Noether product identity**: for integers $g, r, d, e, f \in \mathbb{Z}$
satisfying the Riemann–Roch Euler-characteristic relation $e - f = d + 1 - g$,
$\mathrm{codim}_{\mathrm{Port}}(e, f, r + 1) = (r + 1)(g - d + r)$. -/
theorem porteousCodim_eq_mul_of_sub_eq {g r d e f : ℤ} (hχ : e - f = d + 1 - g) :
    porteousCodim e f (r + 1) = (r + 1) * (g - d + r) := by
  rw [porteousCodim_def, show f - e = g - d - 1 by omega]
  ring

/-- **Porteous–Brill–Noether codimension identity**: for integers $g, r, d, e, f \in \mathbb{Z}$
satisfying the Riemann–Roch Euler-characteristic relation $e - f = d + 1 - g$,
$\mathrm{codim}_{\mathrm{Port}}(e, f, r + 1) = g - \rho(g, r, d)$. -/
theorem porteousCodim_eq_sub_brillNoetherNumber {g r d e f : ℤ} (hχ : e - f = d + 1 - g) :
    porteousCodim e f (r + 1) = g - brillNoetherNumber g r d := by
  rw [porteousCodim_eq_mul_of_sub_eq hχ, brillNoetherNumber_def]
  ring

end AlgebraicGeometry

/-! ### First-order deformations and Petri–Kodaira–Spencer tangent maps -/

namespace LinearMap

section FirstOrderDeformDefs

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Coordinate-free **first-order deformed $R[\varepsilon]$-linear map**
$\Phi(\varphi_0, \delta) : R[\varepsilon] \otimes_R E \to R[\varepsilon] \otimes_R F$ associated to
a base $R$-linear map $\varphi_0 : E \to F$ and a deformation direction $\delta : E \to F$, defined
by $\mathrm{id}_{R[\varepsilon]} \otimes \varphi_0 + \varepsilon \cdot
(\mathrm{id}_{R[\varepsilon]} \otimes \delta)$. -/
def firstOrderDeform (φ₀ δ : E →ₗ[R] F) :
    (DualNumber R ⊗[R] E) →ₗ[DualNumber R] (DualNumber R ⊗[R] F) :=
  φ₀.baseChange (DualNumber R) +
    (LinearMap.lsmul (DualNumber R) _ (DualNumber.eps : DualNumber R)).comp
      (δ.baseChange (DualNumber R))

/-- Unfolded definition of `LinearMap.firstOrderDeform`. -/
theorem firstOrderDeform_def (φ₀ δ : E →ₗ[R] F) :
    φ₀.firstOrderDeform δ =
      φ₀.baseChange (DualNumber R) +
        (LinearMap.lsmul (DualNumber R) _ (DualNumber.eps : DualNumber R)).comp
          (δ.baseChange (DualNumber R)) :=
  rfl

/-- Evaluation of `LinearMap.firstOrderDeform` on $1 \otimes u$:
$\Phi(\varphi_0, \delta)(1 \otimes u) = 1 \otimes \varphi_0(u) + \varepsilon \otimes \delta(u)$. -/
@[simp, grind =]
theorem firstOrderDeform_one_tmul (φ₀ δ : E →ₗ[R] F) (u : E) :
    φ₀.firstOrderDeform δ ((1 : DualNumber R) ⊗ₜ[R] u) =
      (1 : DualNumber R) ⊗ₜ[R] φ₀ u + (DualNumber.eps : DualNumber R) ⊗ₜ[R] δ u := by
  simp [firstOrderDeform, smul_tmul']

/-- Evaluation of `LinearMap.firstOrderDeform` on $\varepsilon \otimes v$: since
$\varepsilon^2 = 0$, $\Phi(\varphi_0, \delta)(\varepsilon \otimes v) =
\varepsilon \otimes \varphi_0(v)$. -/
@[simp, grind =]
theorem firstOrderDeform_eps_tmul (φ₀ δ : E →ₗ[R] F) (v : E) :
    φ₀.firstOrderDeform δ ((DualNumber.eps : DualNumber R) ⊗ₜ[R] v) =
      (DualNumber.eps : DualNumber R) ⊗ₜ[R] φ₀ v := by
  simp [firstOrderDeform, smul_tmul']

/-- Evaluation of `LinearMap.firstOrderDeform` on $1 \otimes u + \varepsilon \otimes v$:
$\Phi(\varphi_0, \delta)(1 \otimes u + \varepsilon \otimes v) =
1 \otimes \varphi_0(u) + \varepsilon \otimes (\delta(u) + \varphi_0(v))$. -/
theorem firstOrderDeform_one_add_eps_tmul (φ₀ δ : E →ₗ[R] F) (u v : E) :
    φ₀.firstOrderDeform δ
        ((1 : DualNumber R) ⊗ₜ[R] u + (DualNumber.eps : DualNumber R) ⊗ₜ[R] v) =
      (1 : DualNumber R) ⊗ₜ[R] φ₀ u + (DualNumber.eps : DualNumber R) ⊗ₜ[R] (δ u + φ₀ v) := by
  rw [map_add, firstOrderDeform_one_tmul, firstOrderDeform_eps_tmul, tmul_add, add_assoc]

/-- The **Petri–Kodaira–Spencer tangent map**
$\overline{\pi}_{\varphi_0} : \mathrm{Hom}_R(E, F) \to \mathrm{Hom}_R(\ker \varphi_0,
F / \mathrm{im}\,\varphi_0)$ sending a deformation direction $\delta$ to
$u \mapsto [\delta(u)] \bmod \mathrm{im}(\varphi_0)$. -/
def petriTangentMap (φ₀ : E →ₗ[R] F) :
    (E →ₗ[R] F) →ₗ[R] (LinearMap.ker φ₀ →ₗ[R] (F ⧸ LinearMap.range φ₀)) where
  toFun δ := (LinearMap.range φ₀).mkQ.comp (δ.comp (LinearMap.ker φ₀).subtype)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Unfolded definition of `LinearMap.petriTangentMap` on a deformation direction $\delta$. -/
theorem petriTangentMap_def (φ₀ δ : E →ₗ[R] F) :
    φ₀.petriTangentMap δ = (LinearMap.range φ₀).mkQ.comp (δ.comp (LinearMap.ker φ₀).subtype) :=
  rfl

/-- Evaluation of `LinearMap.petriTangentMap`:
$\overline{\pi}_{\varphi_0}(\delta)(u) = [\delta(u)] \in F / \mathrm{im}(\varphi_0)$ for
$u \in \ker(\varphi_0)$. -/
@[simp, grind =]
theorem petriTangentMap_apply (φ₀ δ : E →ₗ[R] F) (u : LinearMap.ker φ₀) :
    φ₀.petriTangentMap δ u = Submodule.Quotient.mk (δ u) :=
  rfl

/-- The Petri–Kodaira–Spencer tangent map vanishes at $\delta$ if and only if
$\delta(\ker \varphi_0) \subseteq \mathrm{im}(\varphi_0)$. -/
theorem petriTangentMap_eq_zero_iff (φ₀ δ : E →ₗ[R] F) :
    φ₀.petriTangentMap δ = 0 ↔ ∀ u ∈ LinearMap.ker φ₀, δ u ∈ LinearMap.range φ₀ := by
  rw [LinearMap.ext_iff]
  simp only [petriTangentMap_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero,
    Subtype.forall]

end FirstOrderDeformDefs

private def dualNumberSndLinear (R : Type*) [CommRing R] : DualNumber R →ₗ[R] R where
  toFun z := z.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def dualNumberTensorSnd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    (DualNumber R ⊗[R] M) →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap ∘ₗ (dualNumberSndLinear R).rTensor M

private lemma dualNumberTensorSnd_eps_tmul {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (m : M) :
    dualNumberTensorSnd ((DualNumber.eps : DualNumber R) ⊗ₜ[R] m) = m := by
  change (DualNumber.eps : DualNumber R).snd • m = m
  simp

/-- Over any commutative ring $R$, every kernel vector $u \in \ker(\varphi_0)$ lifts to a
first-order kernel element $1 \otimes u + \varepsilon \otimes v \in
\ker(\Phi(\varphi_0, \delta))$ if and only if $\overline{\pi}_{\varphi_0}(\delta) = 0$. -/
theorem forall_mem_ker_exists_firstOrderDeform_iff {R E F : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] (φ₀ δ : E →ₗ[R] F) :
    (∀ u ∈ LinearMap.ker φ₀, ∃ v : E,
      (1 : DualNumber R) ⊗ₜ[R] u + (DualNumber.eps : DualNumber R) ⊗ₜ[R] v ∈
        LinearMap.ker (φ₀.firstOrderDeform δ)) ↔
      φ₀.petriTangentMap δ = 0 := by
  rw [petriTangentMap_eq_zero_iff]
  refine forall₂_congr fun u hu ↦ ?_
  have hu0 : φ₀ u = 0 := hu
  constructor
  · rintro ⟨v, hv⟩
    rw [LinearMap.mem_ker, firstOrderDeform_one_add_eps_tmul, hu0, tmul_zero, zero_add] at hv
    have hsum : δ u + φ₀ v = 0 := by
      simpa only [dualNumberTensorSnd_eps_tmul, map_zero] using
        congrArg (dualNumberTensorSnd (R := R) (M := F)) hv
    exact ⟨-v, by rw [map_neg, eq_neg_of_add_eq_zero_left hsum]⟩
  · rintro ⟨w, hw⟩
    refine ⟨-w, ?_⟩
    rw [LinearMap.mem_ker, firstOrderDeform_one_add_eps_tmul, hu0, tmul_zero, zero_add,
      map_neg, hw, add_neg_cancel, tmul_zero]

/-! ### Fitting-ideal identification, base change, and prime zero-locus criteria -/

section FittingAndBaseChange

/-- **Fitting-ideal identification**: when $E$ and $F$ are finite free $R$-modules of ranks
$e = \mathrm{rk}_R(E)$ and $f = \mathrm{rk}_R(F)$ and $k \ge 1$ satisfies $e + 1 \le f + k$, the
determinantal kernel-dimension ideal depends only on
$\mathrm{coker}(\varphi) = F / \mathrm{im}(\varphi)$ via
$I_{\ker \ge k}(\varphi) = \mathrm{Fitt}_{f + k - 1 - e}(\mathrm{coker}(\varphi))$. -/
theorem kerDimIdeal_eq_fittingIdeal_coker {R E F : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [Module.Free R E] [Module.Finite R E]
    [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F]
    (φ : E →ₗ[R] F) {k : ℕ} (hk : 1 ≤ k)
    (hfe : Module.finrank R E + 1 ≤ Module.finrank R F + k) :
    φ.kerDimIdeal k =
      TauCeti.fittingIdeal R (F ⧸ LinearMap.range φ)
        (Module.finrank R F + k - 1 - Module.finrank R E) := by
  have hk_pos : 0 < k := hk
  by_cases hR : Nontrivial R
  · rcases le_or_gt k (Module.finrank R E) with hke | hek
    · rw [φ.kerDimIdeal_of_le hke,
        TauCeti.fittingIdeal_eq_minorsIdeal_ker (Submodule.mkQ_surjective (LinearMap.range φ)),
        Submodule.ker_mkQ]
      congr 1
      omega
    · rw [φ.kerDimIdeal_of_lt hek, eq_comm]
      exact TauCeti.fittingIdeal_eq_top_of_surjective
        (Submodule.mkQ_surjective (LinearMap.range φ)) (by omega)
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact Subsingleton.elim _ _

/-- **Arbitrary base change of determinantal kernel-dimension ideals**: for every $R$-algebra $S$
and every $R$-linear map $\varphi : E \to F$ from a finite free $R$-module $E$ into a projective
$R$-module $F$, formation of $I_{\ker \ge k}$ commutes with scalar extension:
$I_{\ker \ge k}(\varphi_S) = I_{\ker \ge k}(\varphi) S$. -/
@[simp]
theorem kerDimIdeal_baseChange {R S E F : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup E] [Module R E] [Module.Free R E] [Module.Finite R E]
    [AddCommGroup F] [Module R F] [Module.Projective R F]
    (φ : E →ₗ[R] F) (k : ℕ) :
    (φ.baseChange S).kerDimIdeal k = (φ.kerDimIdeal k).map (algebraMap R S) := by
  by_cases hS : Nontrivial S
  · have : Nontrivial R := (algebraMap R S).domain_nontrivial
    have hrank : Module.finrank S (S ⊗[R] E) = Module.finrank R E := Module.finrank_baseChange
    have hrange : LinearMap.range (φ.baseChange S) = (LinearMap.range φ).baseChange S := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        refine TensorProduct.inductionOn z ?_ fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy
        intro s x
        simpa using Submodule.tmul_mem_baseChange_of_mem s (LinearMap.mem_range_self φ x)
      · rw [Submodule.baseChange_eq_span, Submodule.span_le]
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨1 ⊗ₜ x, by simp⟩
    rcases le_or_gt k (Module.finrank R E) with hk | hk
    · rw [kerDimIdeal_of_le _ (hrank ▸ hk), kerDimIdeal_of_le _ hk, hrank, hrange,
        Submodule.minorsIdeal_baseChange]
    · rw [kerDimIdeal_of_lt _ (hrank ▸ hk), kerDimIdeal_of_lt _ hk, Ideal.map_top]
  · have : Subsingleton S := not_nontrivial_iff_subsingleton.mp hS
    exact Subsingleton.elim _ _

/-- **Field kernel-dimension criterion**: over a field $K$, for a $K$-linear map $\varphi : E \to F$
from a finite-dimensional $K$-vector space $E$ into an arbitrary $K$-vector space $F$,
$I_{\ker \ge k}(\varphi) = \bot$ if and only if $k \le \dim_K \ker(\varphi)$. -/
@[simp]
theorem kerDimIdeal_eq_bot_iff {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup F] [Module K F] (φ : E →ₗ[K] F) {k : ℕ} :
    φ.kerDimIdeal k = ⊥ ↔ k ≤ Module.finrank K (LinearMap.ker φ) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rcases le_or_gt k (Module.finrank K E) with hk | hk
  · have : FiniteDimensional K (LinearMap.range φ) := LinearMap.finiteDimensional_range φ
    rw [φ.kerDimIdeal_of_le hk, Submodule.minorsIdeal_eq_bot_iff_finrank_lt]
    omega
  · rw [φ.kerDimIdeal_of_lt hk]
    exact iff_of_false top_ne_bot (by omega)

/-- **Prime fiber kernel criterion**: for a finite free $R$-module $E$, a projective $R$-module
$F$, an $R$-linear map $\varphi : E \to F$, and a prime ideal $\mathfrak{p}$ of $R$,
$I_{\ker \ge k}(\varphi) \le \mathfrak{p}$ if and only if
$\dim_{\kappa(\mathfrak{p})} \ker(\varphi(\mathfrak{p})) \ge k$. -/
theorem kerDimIdeal_le_prime_iff {R E F : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [Module.Free R E] [Module.Finite R E]
    [AddCommGroup F] [Module R F] [Module.Projective R F]
    (φ : E →ₗ[R] F) (p : Ideal R) [p.IsPrime] (k : ℕ) :
    φ.kerDimIdeal k ≤ p ↔
      k ≤ Module.finrank p.ResidueField (LinearMap.ker (φ.baseChange p.ResidueField)) := by
  rw [← kerDimIdeal_eq_bot_iff (φ := φ.baseChange p.ResidueField),
    φ.kerDimIdeal_baseChange (S := p.ResidueField), Ideal.map_eq_bot_iff_le_ker,
    Ideal.ker_algebraMap_residueField]

/-- Pointwise membership criterion for the Zariski zero locus
$\mathcal{V}(I_{\ker \ge k}(\varphi)) \subseteq \mathrm{Spec}(R)$. -/
theorem mem_zeroLocus_kerDimIdeal_iff {R E F : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [Module.Free R E] [Module.Finite R E]
    [AddCommGroup F] [Module R F] [Module.Projective R F]
    (φ : E →ₗ[R] F) {k : ℕ} {p : PrimeSpectrum R} :
    p ∈ PrimeSpectrum.zeroLocus (φ.kerDimIdeal k : Set R) ↔
      k ≤ Module.finrank p.asIdeal.ResidueField
        (LinearMap.ker (φ.baseChange p.asIdeal.ResidueField)) := by
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, φ.kerDimIdeal_le_prime_iff]

/-- Global Zariski zero-locus description of `LinearMap.kerDimIdeal`:
$\mathcal{V}(I_{\ker \ge k}(\varphi))$ is the set of primes $\mathfrak{p} \in \mathrm{Spec}(R)$ at
which the residue-field fiber map $\varphi(\mathfrak{p})$ has kernel dimension at least $k$. -/
@[grind =]
theorem zeroLocus_kerDimIdeal {R E F : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [Module.Free R E] [Module.Finite R E]
    [AddCommGroup F] [Module R F] [Module.Projective R F]
    (φ : E →ₗ[R] F) (k : ℕ) :
    PrimeSpectrum.zeroLocus (φ.kerDimIdeal k : Set R) =
      {p : PrimeSpectrum R |
        k ≤ Module.finrank p.asIdeal.ResidueField
          (LinearMap.ker (φ.baseChange p.asIdeal.ResidueField))} := by
  ext p
  exact φ.mem_zeroLocus_kerDimIdeal_iff

end FittingAndBaseChange

/-! ### First-order Zariski tangent characterization and Porteous tangent codimension -/

section ZariskiTangent

variable {k₀ E₀ F₀ : Type*} [Field k₀] [AddCommGroup E₀] [Module k₀ E₀] [AddCommGroup F₀]
  [Module k₀ F₀]

private lemma dualNumber_eps_tmul_mem_of_basis {U : Submodule k₀ E₀} {m : ℕ}
    (bU : Module.Basis (Fin m) k₀ U)
    {S : Submodule (DualNumber k₀) (DualNumber k₀ ⊗[k₀] E₀)}
    (hb : ∀ i : Fin m, (DualNumber.eps : DualNumber k₀) ⊗ₜ[k₀] (bU i : E₀) ∈ S)
    (y : U) :
    (DualNumber.eps : DualNumber k₀) ⊗ₜ[k₀] (y : E₀) ∈ S := by
  have hy : y ∈ Submodule.span k₀ (Set.range bU) := by rw [bU.span_eq]; trivial
  induction hy using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact hb i
  | zero => simp
  | add _ _ _ _ ha hb => simpa [tmul_add] using add_mem ha hb
  | smul c x₀ _ hy =>
    have hmul := S.smul_mem (algebraMap k₀ (DualNumber k₀) c) hy
    have hsc :
        algebraMap k₀ (DualNumber k₀) c •
          ((DualNumber.eps : DualNumber k₀) ⊗ₜ[k₀] (x₀ : E₀)) =
        (DualNumber.eps : DualNumber k₀) ⊗ₜ[k₀] (c • (x₀ : E₀)) := by
      rw [TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, smul_eq_mul,
        TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.inl_mul_eq_smul]
    rwa [hsc] at hmul

private lemma dualNumber_one_tmul_mem_of_basis {U : Submodule k₀ E₀} {m : ℕ}
    (bU : Module.Basis (Fin m) k₀ U)
    {S : Submodule (DualNumber k₀) (DualNumber k₀ ⊗[k₀] E₀)}
    (hb : ∀ i : Fin m, (1 : DualNumber k₀) ⊗ₜ[k₀] (bU i : E₀) ∈ S)
    (y : U) :
    (1 : DualNumber k₀) ⊗ₜ[k₀] (y : E₀) ∈ S := by
  have hy : y ∈ Submodule.span k₀ (Set.range bU) := by rw [bU.span_eq]; trivial
  induction hy using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact hb i
  | zero => simp
  | add _ _ _ _ ha hb => simpa [tmul_add] using add_mem ha hb
  | smul c _ _ hy =>
    simpa [Algebra.smul_def, smul_tmul'] using S.smul_mem (algebraMap k₀ (DualNumber k₀) c) hy

private lemma kerDimIdeal_firstOrderDeform_eq_bot_of_lifts [FiniteDimensional k₀ E₀]
    (φ₀ δ : E₀ →ₗ[k₀] F₀) {k : ℕ} (hk : Module.finrank k₀ (LinearMap.ker φ₀) = k)
    (hlift : ∀ u ∈ LinearMap.ker φ₀, ∃ v : E₀,
      (1 : DualNumber k₀) ⊗ₜ[k₀] u + (DualNumber.eps : DualNumber k₀) ⊗ₜ[k₀] v ∈
        LinearMap.ker (φ₀.firstOrderDeform δ)) :
    (φ₀.firstOrderDeform δ).kerDimIdeal k = ⊥ := by
  classical
  have hrn : Module.finrank k₀ (LinearMap.range φ₀) + k = Module.finrank k₀ E₀ := by
    rw [← hk]; exact LinearMap.finrank_range_add_finrank_ker φ₀
  have hrank : Module.finrank (DualNumber k₀) (DualNumber k₀ ⊗[k₀] E₀) = Module.finrank k₀ E₀ :=
    Module.finrank_baseChange
  set r₀ := Module.finrank k₀ (LinearMap.range φ₀)
  rw [(φ₀.firstOrderDeform δ).kerDimIdeal_of_le (by omega),
    show Module.finrank (DualNumber k₀) (DualNumber k₀ ⊗[k₀] E₀) + 1 - k = r₀ + 1 by omega]
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker φ₀)
  have hW_dim : Module.finrank k₀ W = r₀ := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker φ₀) W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hk] at hsup
    omega
  let bW : Module.Basis (Fin r₀) k₀ W := (Module.finBasis k₀ W).reindex (finCongr hW_dim)
  let bK : Module.Basis (Fin k) k₀ (LinearMap.ker φ₀) :=
    (Module.finBasis k₀ (LinearMap.ker φ₀)).reindex (finCongr hk)
  choose v hv using fun j : Fin k ↦ hlift (bK j).1 (bK j).2
  set Φ := φ₀.firstOrderDeform δ
  let s : Finset (DualNumber k₀ ⊗[k₀] F₀) :=
    Finset.univ.image fun i : Fin r₀ ↦ Φ ((1 : DualNumber k₀) ⊗ₜ[k₀] (bW i : E₀))
  refine Submodule.minorsIdeal_eq_bot_of_le_span_finset (s := s) ?_
    (Finset.card_image_le.trans_lt (by simp))
  let S : Submodule (DualNumber k₀) (DualNumber k₀ ⊗[k₀] E₀) :=
    Submodule.span (DualNumber k₀)
      ((Set.range fun i : Fin r₀ ↦ (1 : DualNumber k₀) ⊗ₜ[k₀] (bW i : E₀)) ∪
       (Set.range fun j : Fin k ↦
         (1 : DualNumber k₀) ⊗ₜ[k₀] (bK j : E₀) + (DualNumber.eps : DualNumber k₀) ⊗ₜ[k₀] v j))
  have hEspan : ∀ x : E₀, x ∈ (LinearMap.ker φ₀) ⊔ W := by
    rw [hW.sup_eq_top]; exact fun _ ↦ Submodule.mem_top
  have heps_mem : ∀ x : E₀, (DualNumber.eps : DualNumber k₀) ⊗ₜ[k₀] x ∈ S := fun x ↦ by
    obtain ⟨uk, huk, uw, huw, rfl⟩ := Submodule.mem_sup.mp (hEspan x)
    rw [tmul_add]
    refine add_mem (dualNumber_eps_tmul_mem_of_basis bK (fun j ↦ ?_) ⟨uk, huk⟩)
      (dualNumber_eps_tmul_mem_of_basis bW (fun i ↦ ?_) ⟨uw, huw⟩)
    · simpa [smul_add, smul_tmul'] using
        S.smul_mem (DualNumber.eps : DualNumber k₀) (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
    · simpa [smul_tmul'] using
        S.smul_mem (DualNumber.eps : DualNumber k₀) (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
  have hone_mem : ∀ x : E₀, (1 : DualNumber k₀) ⊗ₜ[k₀] x ∈ S := fun x ↦ by
    obtain ⟨uk, huk, uw, huw, rfl⟩ := Submodule.mem_sup.mp (hEspan x)
    rw [tmul_add]
    refine add_mem (dualNumber_one_tmul_mem_of_basis bK (fun j ↦ ?_) ⟨uk, huk⟩)
      (dualNumber_one_tmul_mem_of_basis bW (fun i ↦ Submodule.subset_span (Or.inl ⟨i, rfl⟩))
        ⟨uw, huw⟩)
    have hz : (1 : DualNumber k₀) ⊗ₜ[k₀] (bK j : E₀) +
        (DualNumber.eps : DualNumber k₀) ⊗ₜ[k₀] v j ∈ S := Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    simpa using sub_mem hz (heps_mem (v j))
  have hStop : S = ⊤ := top_unique fun z _ ↦ by
    refine TensorProduct.inductionOn z (fun d x ↦ ?_) (fun _ _ ha hb ↦ add_mem ha hb)
    simpa [smul_tmul'] using S.smul_mem d (hone_mem x)
  rintro _ ⟨z, rfl⟩
  refine (Submodule.map_span_le _ _ _).mpr ?_ (Submodule.mem_map_of_mem (hStop ▸ Submodule.mem_top))
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · exact Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · dsimp only; rw [LinearMap.mem_ker.mp (hv j)]; exact zero_mem _

private lemma exists_dual_eq_one_of_ne_zero {V : Type*} [AddCommGroup V] [Module k₀ V]
    {q : V} (hq : q ≠ 0) : ∃ f : V →ₗ[k₀] k₀, f q = 1 := by
  classical
  let U : Submodule k₀ V := k₀ ∙ q
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  have hqU : q ∈ U := Submodule.mem_span_singleton_self q
  let coeff (z : U) : k₀ := Classical.choose (Submodule.mem_span_singleton.mp z.2)
  have hcoeff (z : U) : coeff z • q = (z : V) :=
    Classical.choose_spec (Submodule.mem_span_singleton.mp z.2)
  let fU : U →ₗ[k₀] k₀ :=
    { toFun := coeff
      map_add' := fun z₁ z₂ ↦ by
        have h : (coeff (z₁ + z₂) - (coeff z₁ + coeff z₂)) • q = 0 := by
          rw [sub_smul, add_smul, hcoeff, hcoeff, hcoeff]; exact sub_self _
        exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hq)
      map_smul' := fun c z ↦ by
        have h : (coeff (c • z) - c * coeff z) • q = 0 := by
          rw [sub_smul, mul_smul, hcoeff, hcoeff]; exact sub_self _
        simpa using sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hq) }
  refine ⟨fU.comp (Submodule.projectionOnto U W hUW), ?_⟩
  rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_left hUW ⟨q, hqU⟩]
  have h : (coeff ⟨q, hqU⟩ - 1) • q = 0 := by rw [sub_smul, one_smul, hcoeff, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hq)

private lemma petriTangentMap_eq_zero_of_kerDimIdeal_firstOrderDeform_eq_bot
    [FiniteDimensional k₀ E₀] (φ₀ δ : E₀ →ₗ[k₀] F₀) {k : ℕ}
    (hk : Module.finrank k₀ (LinearMap.ker φ₀) = k)
    (hbot : (φ₀.firstOrderDeform δ).kerDimIdeal k = ⊥) :
    φ₀.petriTangentMap δ = 0 := by
  classical
  rw [petriTangentMap_eq_zero_iff]
  intro u hu
  by_contra hnot
  have hq_ne : (LinearMap.range φ₀).mkQ (δ u) ≠ 0 := by
    rwa [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
  obtain ⟨πQ, hπQ⟩ := exists_dual_eq_one_of_ne_zero (k₀ := k₀) hq_ne
  let ξ₀ : F₀ →ₗ[k₀] k₀ := πQ.comp (LinearMap.range φ₀).mkQ
  have hξ_range : ∀ x : E₀, ξ₀ (φ₀ x) = 0 := fun x ↦ by
    have h0 : (LinearMap.range φ₀).mkQ (φ₀ x) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self φ₀ x
    simp [ξ₀, h0]
  have hrn : Module.finrank k₀ (LinearMap.range φ₀) + k = Module.finrank k₀ E₀ := by
    rw [← hk]; exact LinearMap.finrank_range_add_finrank_ker φ₀
  have hrank : Module.finrank (DualNumber k₀) (DualNumber k₀ ⊗[k₀] E₀) = Module.finrank k₀ E₀ :=
    Module.finrank_baseChange
  set r₀ := Module.finrank k₀ (LinearMap.range φ₀)
  rw [(φ₀.firstOrderDeform δ).kerDimIdeal_of_le (by omega),
    show Module.finrank (DualNumber k₀) (DualNumber k₀ ⊗[k₀] E₀) + 1 - k = r₀ + 1 by omega] at hbot
  have : FiniteDimensional k₀ (LinearMap.range φ₀) := LinearMap.finiteDimensional_range φ₀
  let y : Module.Basis (Fin r₀) k₀ (LinearMap.range φ₀) := Module.finBasis k₀ (LinearMap.range φ₀)
  choose x hx using fun i : Fin r₀ ↦ (y i).2
  choose η hη using fun j : Fin r₀ ↦ LinearMap.exists_extend (y.coord j)
  have hηx (i j : Fin r₀) : η j (φ₀ (x i)) = if i = j then 1 else 0 := by
    have h := congr($(hη j) (y i))
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, ← hx i] at h
    simpa [Finsupp.single_apply, eq_comm] using h
  let hj := TensorProduct.isBaseChange k₀ F₀ (DualNumber k₀)
  let liftDual (μ₀ : F₀ →ₗ[k₀] k₀) :
      (DualNumber k₀ ⊗[k₀] F₀) →ₗ[DualNumber k₀] DualNumber k₀ := hj.toDual μ₀
  have hlift_one (μ₀ : F₀ →ₗ[k₀] k₀) (w : F₀) :
      liftDual μ₀ ((1 : DualNumber k₀) ⊗ₜ[k₀] w) = TrivSqZeroExt.inl (μ₀ w) := by
    change hj.toDual μ₀ (TensorProduct.mk k₀ (DualNumber k₀) F₀ 1 w) = _
    rw [IsBaseChange.toDual_comp_apply, TrivSqZeroExt.algebraMap_eq_inl]
  have hlift_eps (μ₀ : F₀ →ₗ[k₀] k₀) (w : F₀) :
      liftDual μ₀ ((DualNumber.eps : DualNumber k₀) ⊗ₜ[k₀] w) = TrivSqZeroExt.inr (μ₀ w) := by
    rw [show ((DualNumber.eps : DualNumber k₀) ⊗ₜ[k₀] w) =
      (DualNumber.eps : DualNumber k₀) • ((1 : DualNumber k₀) ⊗ₜ[k₀] w) by simp [smul_tmul'],
      map_smul, hlift_one]
    ext <;> simp
  set Φ := φ₀.firstOrderDeform δ
  let f : Fin (r₀ + 1) → Module.Dual (DualNumber k₀) (DualNumber k₀ ⊗[k₀] F₀) :=
    Fin.cons (liftDual ξ₀) fun j ↦ liftDual (η j)
  let w : Fin (r₀ + 1) → (DualNumber k₀ ⊗[k₀] F₀) :=
    Fin.cons (Φ ((1 : DualNumber k₀) ⊗ₜ[k₀] u)) fun i ↦ Φ ((1 : DualNumber k₀) ⊗ₜ[k₀] x i)
  have hw : ∀ i, w i ∈ LinearMap.range Φ := Fin.cases ⟨_, rfl⟩ fun _ ↦ ⟨_, rfl⟩
  have hmem := Submodule.det_mem_minorsIdeal f hw
  rw [hbot, Ideal.mem_bot] at hmem
  let M : Matrix (Fin (r₀ + 1)) (Fin (r₀ + 1)) (DualNumber k₀) := Matrix.of fun i j ↦ f j (w i)
  change M.det = 0 at hmem
  have hu0 : φ₀ u = 0 := hu
  have hξ_u : ξ₀ (δ u) = 1 := hπQ
  have hM00 : M 0 0 = TrivSqZeroExt.inr 1 := by simp [M, f, w, Φ, hu0, hlift_eps, hξ_u]
  have hM0s (j : Fin r₀) : M 0 j.succ = TrivSqZeroExt.inr (η j (δ u)) := by
    simp [M, f, w, Φ, hu0, hlift_eps]
  have hMs0 (i : Fin r₀) : M i.succ 0 = TrivSqZeroExt.inr (ξ₀ (δ (x i))) := by
    simp [M, f, w, Φ, hlift_one, hlift_eps, hξ_range]
  have hMss_fst (i j : Fin r₀) : (M i.succ j.succ).fst = if i = j then 1 else 0 := by
    simp [M, f, w, Φ, hlift_one, hlift_eps, hηx]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ] at hmem
  have htail : ∑ k' : Fin r₀, (-1 : DualNumber k₀) ^ k'.succ.val * M 0 k'.succ *
      (M.submatrix Fin.succ k'.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    let B := M.submatrix Fin.succ k'.succ.succAbove
    have hBfst : (B.det).fst = 0 := by
      change (TrivSqZeroExt.fstHom k₀ k₀ k₀).toRingHom B.det = 0
      rw [RingHom.map_det]
      let z₀ : Fin r₀ := ⟨0, Nat.zero_lt_of_lt k'.isLt⟩
      refine Matrix.det_eq_zero_of_column_eq_zero z₀ fun i ↦ ?_
      have hcol0 : k'.succ.succAbove z₀ = 0 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, z₀])]; rfl
      simp [B, hcol0, hMs0]
    have hprod0 : M 0 k'.succ * B.det = 0 := by ext <;> simp [hM0s, hBfst]
    rw [mul_assoc, hprod0, mul_zero]
  rw [htail, add_zero] at hmem
  have hsub_fst : ((M.submatrix Fin.succ Fin.succ).det).fst = 1 := by
    change (TrivSqZeroExt.fstHom k₀ k₀ k₀).toRingHom (M.submatrix Fin.succ Fin.succ).det = 1
    rw [RingHom.map_det]
    have hid : (TrivSqZeroExt.fstHom k₀ k₀ k₀).toRingHom.mapMatrix
        (M.submatrix Fin.succ Fin.succ) = 1 := by
      ext i j; change (M i.succ j.succ).fst = _; rw [hMss_fst, Matrix.one_apply]
    rw [hid, Matrix.det_one]
  have hsnd := congrArg TrivSqZeroExt.snd hmem
  simp [hM00, hsub_fst] at hsnd

/-- Over a field $k_0$, for a $k_0$-linear map $\varphi_0 : E_0 \to F_0$ from a finite-dimensional
$k_0$-vector space $E_0$ with $\dim_{k_0} \ker(\varphi_0) = k$, the determinantal ideal
$I_{\ker \ge k}(\Phi(\varphi_0, \delta))$ vanishes in $k_0[\varepsilon]$ if and only if
$\overline{\pi}_{\varphi_0}(\delta) = 0$. -/
theorem kerDimIdeal_firstOrderDeform_eq_bot_iff [FiniteDimensional k₀ E₀]
    (φ₀ δ : E₀ →ₗ[k₀] F₀) {k : ℕ} (hk : Module.finrank k₀ (LinearMap.ker φ₀) = k) :
    (φ₀.firstOrderDeform δ).kerDimIdeal k = ⊥ ↔ φ₀.petriTangentMap δ = 0 :=
  ⟨petriTangentMap_eq_zero_of_kerDimIdeal_firstOrderDeform_eq_bot φ₀ δ hk, fun h0 ↦
    kerDimIdeal_firstOrderDeform_eq_bot_of_lifts φ₀ δ hk
      ((forall_mem_ker_exists_firstOrderDeform_iff φ₀ δ).mpr h0)⟩

/-- Over a field $k_0$ with $\dim_{k_0} \ker(\varphi_0) = k$, every kernel vector of $\varphi_0$
lifts to $\ker(\Phi(\varphi_0, \delta))$ if and only if
$I_{\ker \ge k}(\Phi(\varphi_0, \delta)) = \bot$. -/
theorem forall_mem_ker_exists_firstOrderDeform_iff_kerDimIdeal_eq_bot [FiniteDimensional k₀ E₀]
    (φ₀ δ : E₀ →ₗ[k₀] F₀) {k : ℕ} (hk : Module.finrank k₀ (LinearMap.ker φ₀) = k) :
    (∀ u ∈ LinearMap.ker φ₀, ∃ v : E₀,
      (1 : DualNumber k₀) ⊗ₜ[k₀] u + (DualNumber.eps : DualNumber k₀) ⊗ₜ[k₀] v ∈
        LinearMap.ker (φ₀.firstOrderDeform δ)) ↔
      (φ₀.firstOrderDeform δ).kerDimIdeal k = ⊥ := by
  rw [forall_mem_ker_exists_firstOrderDeform_iff, kerDimIdeal_firstOrderDeform_eq_bot_iff φ₀ δ hk]

/-- **First-order Zariski tangent characterization**: over a field $k_0$, for a $k_0$-linear map
$\varphi_0 : E_0 \to F_0$ from a finite-dimensional $k_0$-vector space $E_0$ into a $k_0$-vector
space $F_0$ with $\dim_{k_0} \ker(\varphi_0) = k$, the following three conditions on a deformation
direction $\delta \in \mathrm{Hom}_{k_0}(E_0, F_0)$ are equivalent:
1. every $u \in \ker(\varphi_0)$ lifts to $1 \otimes u + \varepsilon \otimes v \in
   \ker(\Phi(\varphi_0, \delta))$;
2. $\overline{\pi}_{\varphi_0}(\delta) = 0$ in
   $\mathrm{Hom}_{k_0}(\ker(\varphi_0), \mathrm{coker}(\varphi_0))$;
3. $I_{\ker \ge k}(\Phi(\varphi_0, \delta)) = \bot$ in $k_0[\varepsilon]$. -/
theorem firstOrderDeform_tangent_tfae [FiniteDimensional k₀ E₀]
    (φ₀ δ : E₀ →ₗ[k₀] F₀) {k : ℕ} (hk : Module.finrank k₀ (LinearMap.ker φ₀) = k) :
    List.TFAE
      [∀ u ∈ LinearMap.ker φ₀, ∃ v : E₀,
        (1 : DualNumber k₀) ⊗ₜ[k₀] u + (DualNumber.eps : DualNumber k₀) ⊗ₜ[k₀] v ∈
          LinearMap.ker (φ₀.firstOrderDeform δ),
       φ₀.petriTangentMap δ = 0,
       (φ₀.firstOrderDeform δ).kerDimIdeal k = ⊥] := by
  tfae_have 1 ↔ 2 := forall_mem_ker_exists_firstOrderDeform_iff φ₀ δ
  tfae_have 3 ↔ 2 := kerDimIdeal_firstOrderDeform_eq_bot_iff φ₀ δ hk
  tfae_finish

/-- Over any field $k_0$, the Petri–Kodaira–Spencer tangent map
$\overline{\pi}_{\varphi_0} : \mathrm{Hom}_{k_0}(E_0, F_0) \to
\mathrm{Hom}_{k_0}(\ker(\varphi_0), \mathrm{coker}(\varphi_0))$ is surjective. -/
theorem petriTangentMap_surjective (φ₀ : E₀ →ₗ[k₀] F₀) :
    Function.Surjective φ₀.petriTangentMap := by
  intro α
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker φ₀)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range φ₀)
  let pK : E₀ →ₗ[k₀] LinearMap.ker φ₀ := Submodule.projectionOnto (LinearMap.ker φ₀) W hW
  let qC : (F₀ ⧸ LinearMap.range φ₀) ≃ₗ[k₀] C :=
    (LinearMap.range φ₀).quotientEquivOfIsCompl C hC
  let sF : (F₀ ⧸ LinearMap.range φ₀) →ₗ[k₀] F₀ := C.subtype.comp qC.toLinearMap
  refine ⟨sF.comp (α.comp pK), ?_⟩
  ext u
  have hpK : pK u = u := Submodule.projectionOnto_apply_left hW u
  have hsF (z : F₀ ⧸ LinearMap.range φ₀) : Submodule.Quotient.mk (sF z) = z := by
    simpa only [sF, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype] using
      (Submodule.quotientEquivOfIsCompl_symm_apply (LinearMap.range φ₀) C hC (qC z)).symm.trans
        (qC.symm_apply_apply z)
  simpa [LinearMap.comp_apply, hpK] using hsF (α u)

/-- **Porteous codimension of the Zariski tangent kernel**: for finite-dimensional $k_0$-vector
spaces $E_0, F_0$ and $\varphi_0 : E_0 \to F_0$ with $\dim_{k_0} \ker(\varphi_0) = k$, the kernel
of $\overline{\pi}_{\varphi_0}$ has codimension
$\mathrm{codim}_{\mathrm{Port}}(\dim_{k_0} E_0, \dim_{k_0} F_0, k)$ inside
$\mathrm{Hom}_{k_0}(E_0, F_0)$. -/
theorem finrank_sub_finrank_ker_petriTangentMap [FiniteDimensional k₀ E₀]
    [FiniteDimensional k₀ F₀] (φ₀ : E₀ →ₗ[k₀] F₀) {k : ℕ}
    (hk : Module.finrank k₀ (LinearMap.ker φ₀) = k) :
    (Module.finrank k₀ (E₀ →ₗ[k₀] F₀) : ℤ) -
        Module.finrank k₀ (LinearMap.ker φ₀.petriTangentMap) =
      porteousCodim (Module.finrank k₀ E₀) (Module.finrank k₀ F₀) k := by
  have hsurj : LinearMap.range φ₀.petriTangentMap = ⊤ :=
    LinearMap.range_eq_top.mpr φ₀.petriTangentMap_surjective
  have hrn_pi := LinearMap.finrank_range_add_finrank_ker φ₀.petriTangentMap
  rw [hsurj, finrank_top, Module.finrank_linearMap k₀ k₀, hk] at hrn_pi
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ₀
  rw [hk] at hrn_φ
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range φ₀)
  have hhom := Module.finrank_linearMap k₀ k₀ E₀ F₀
  rw [porteousCodim_def]
  have hcod :
      Module.finrank k₀ (E₀ →ₗ[k₀] F₀) -
          Module.finrank k₀ (LinearMap.ker φ₀.petriTangentMap) =
        k * Module.finrank k₀ (F₀ ⧸ LinearMap.range φ₀) := by
    omega
  zify [show Module.finrank k₀ (LinearMap.ker φ₀.petriTangentMap) ≤
      Module.finrank k₀ (E₀ →ₗ[k₀] F₀) by omega] at hcod
  rw [hcod, show (Module.finrank k₀ (F₀ ⧸ LinearMap.range φ₀) : ℤ) =
    Module.finrank k₀ F₀ - Module.finrank k₀ E₀ + k by omega]

end ZariskiTangent

end LinearMap

/-! ### Diagonal polynomial separation witness over $k_0[X]$ and at $X = 0$ -/

namespace AlgebraicGeometry

section DiagonalWitness

variable (k₀ : Type*) [Field k₀]

/-- The diagonal $k_0[X]$-linear map $\varphi_t : k_0[X]^2 \to k_0[X]^2$ sending
$(p, q) \mapsto (p, X \cdot q)$, representing the matrix $\mathrm{diag}(1, X)$. -/
def diagPolyLinearMap : (k₀[X] × k₀[X]) →ₗ[k₀[X]] (k₀[X] × k₀[X]) :=
  (LinearMap.id : k₀[X] →ₗ[k₀[X]] k₀[X]).prodMap
    (LinearMap.lsmul k₀[X] k₀[X] (Polynomial.X : k₀[X]))

/-- Evaluation of `AlgebraicGeometry.diagPolyLinearMap`: $\varphi_t(p, q) = (p, X \cdot q)$. -/
@[simp, grind =]
theorem diagPolyLinearMap_apply (pq : k₀[X] × k₀[X]) :
    diagPolyLinearMap k₀ pq = (pq.1, Polynomial.X * pq.2) :=
  rfl

/-- At $k = 0$, $I_{\ker \ge 0}(\varphi_t) = \bot$. -/
theorem kerDimIdeal_diagPolyLinearMap_zero :
    (diagPolyLinearMap k₀).kerDimIdeal 0 = ⊥ :=
  LinearMap.kerDimIdeal_zero _

/-- At $k = 1$, $I_{\ker \ge 1}(\varphi_t) = (X)$ in $k_0[X]$. -/
@[simp]
theorem kerDimIdeal_diagPolyLinearMap_one :
    (diagPolyLinearMap k₀).kerDimIdeal 1 = Ideal.span {(Polynomial.X : k₀[X])} := by
  have hrank : Module.finrank k₀[X] (k₀[X] × k₀[X]) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [(diagPolyLinearMap k₀).kerDimIdeal_of_le (by omega),
    show Module.finrank k₀[X] (k₀[X] × k₀[X]) + 1 - 1 = Module.finrank k₀[X] (k₀[X] × k₀[X]) by
      omega,
    LinearMap.minorsIdeal_range_finrank_eq_span_det]
  let b : Module.Basis (Fin 2) k₀[X] (k₀[X] × k₀[X]) := Module.Basis.finTwoProd k₀[X]
  have hmat : LinearMap.toMatrix b b (diagPolyLinearMap k₀) =
      Matrix.diagonal (![(1 : k₀[X]), Polynomial.X]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b, LinearMap.toMatrix_apply]
  simp [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal, Fin.prod_univ_two]

/-- At $k = 2$, $I_{\ker \ge 2}(\varphi_t) = \top$ in $k_0[X]$. -/
@[simp]
theorem kerDimIdeal_diagPolyLinearMap_two :
    (diagPolyLinearMap k₀).kerDimIdeal 2 = ⊤ := by
  have hrank : Module.finrank k₀[X] (k₀[X] × k₀[X]) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [(diagPolyLinearMap k₀).kerDimIdeal_of_le (by omega), hrank,
    show 2 + 1 - 2 = 1 from rfl, Ideal.eq_top_iff_one]
  have hmem : ((1 : k₀[X]), (0 : k₀[X])) ∈ LinearMap.range (diagPolyLinearMap k₀) :=
    ⟨(1, 0), by simp⟩
  simpa using (LinearMap.fst k₀[X] k₀[X] k₀[X]).apply_mem_minorsIdeal_one hmem

/-- At $k = 3$, $I_{\ker \ge 3}(\varphi_t) = \top$ in $k_0[X]$. -/
theorem kerDimIdeal_diagPolyLinearMap_three :
    (diagPolyLinearMap k₀).kerDimIdeal 3 = ⊤ := by
  have hrank : Module.finrank k₀[X] (k₀[X] × k₀[X]) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  exact (diagPolyLinearMap k₀).kerDimIdeal_of_lt (by omega)

/-- The fiber map $\varphi_0 : k_0^2 \to k_0^2$ of `diagPolyLinearMap` at $X = 0$, sending
$(a, b) \mapsto (a, 0)$. -/
def diagZeroLinearMap : (k₀ × k₀) →ₗ[k₀] (k₀ × k₀) :=
  (LinearMap.id : k₀ →ₗ[k₀] k₀).prodMap (0 : k₀ →ₗ[k₀] k₀)

/-- Evaluation of `AlgebraicGeometry.diagZeroLinearMap`: $\varphi_0(a, b) = (a, 0)$. -/
@[simp, grind =]
theorem diagZeroLinearMap_apply (ab : k₀ × k₀) :
    diagZeroLinearMap k₀ ab = (ab.1, 0) :=
  rfl

/-- The diagonal deformation direction $\dot{\varphi} = \mathrm{diag}(0, 1) : k_0^2 \to k_0^2$,
sending $(a, b) \mapsto (0, b)$. -/
def diagObstructedDeform : (k₀ × k₀) →ₗ[k₀] (k₀ × k₀) :=
  (0 : k₀ →ₗ[k₀] k₀).prodMap (LinearMap.id : k₀ →ₗ[k₀] k₀)

/-- Evaluation of `AlgebraicGeometry.diagObstructedDeform`: $\dot{\varphi}(a, b) = (0, b)$. -/
@[simp, grind =]
theorem diagObstructedDeform_apply (ab : k₀ × k₀) :
    diagObstructedDeform k₀ ab = (0, ab.2) :=
  rfl

/-- The off-diagonal tangent deformation direction
$\dot{\varphi}' = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} : k_0^2 \to k_0^2$, sending
$(a, b) \mapsto (b, 0)$. -/
def diagTangentDeform : (k₀ × k₀) →ₗ[k₀] (k₀ × k₀) :=
  (LinearMap.inl k₀ k₀ k₀).comp (LinearMap.snd k₀ k₀ k₀)

/-- Evaluation of `AlgebraicGeometry.diagTangentDeform`: $\dot{\varphi}'(a, b) = (b, 0)$. -/
@[simp, grind =]
theorem diagTangentDeform_apply (ab : k₀ × k₀) :
    diagTangentDeform k₀ ab = (ab.2, 0) :=
  rfl

/-- At $X = 0$, the deformation direction $\dot{\varphi} = \mathrm{diag}(0, 1)$ is obstructed for
preserving $\dim \ker \ge 1$: $\overline{\pi}_{\varphi_0}(\dot{\varphi}) \ne 0$. -/
theorem petriTangentMap_diagZeroLinearMap_obstructed_ne_zero :
    (diagZeroLinearMap k₀).petriTangentMap (diagObstructedDeform k₀) ≠ 0 := by
  rw [ne_eq, LinearMap.petriTangentMap_eq_zero_iff]
  push Not
  refine ⟨(0, 1), by simp, ?_⟩
  rintro ⟨_, hab⟩
  simpa using congrArg Prod.snd hab

/-- At $X = 0$, the off-diagonal deformation direction
$\dot{\varphi}'(a, b) = (b, 0)$ lies in the Zariski tangent kernel:
$\overline{\pi}_{\varphi_0}(\dot{\varphi}') = 0$. -/
@[simp]
theorem petriTangentMap_diagZeroLinearMap_tangent_eq_zero :
    (diagZeroLinearMap k₀).petriTangentMap (diagTangentDeform k₀) = 0 := by
  rw [LinearMap.petriTangentMap_eq_zero_iff]
  rintro ⟨a, b⟩ -
  exact ⟨(b, 0), by simp⟩

end DiagonalWitness

end AlgebraicGeometry

end
