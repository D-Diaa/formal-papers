module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.MakarLimanov
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import PaperLib.RingTheory.Derivation.HigherDerivation
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# $\mathbb{A}^1$-Chain-Invariant Regular Functions and Homotopy Invariance

For a field $k$ and a commutative $k$-algebra $A$, affine lines $g \colon \mathbb{A}^1_k \to
\mathrm{Spec}(A)$ over $k$ correspond canonically to $k$-algebra homomorphisms
$g \colon A \to_k k[T]$. This module develops the subalgebras $\mathcal{O}_{\mathrm{ch}, g}(A)$
(`Algebra.chainConstAlongSubalgebra`) and $\mathcal{O}_{\mathrm{ch}}(A) = \bigcap_g
\mathcal{O}_{\mathrm{ch}, g}(A)$ (`Algebra.chainRegularSubalgebra`) of $\mathbb{A}^1$-chain
invariant regular functions, their basic algebraic and birational properties, functoriality,
inclusion into the Makar–Limanov subalgebra and LND kernels, and $\mathbb{A}^1$-homotopy
invariance. Geometric properties of parallel and isolated lines and $\mathbb{A}^1$-chain connected
components are developed in `PaperLib.AlgebraicGeometry.MotivicHomotopy.ChainLineGeometry`.

## Main declarations

* `Polynomial.isConstant_algHom_iff`, `Algebra.IsNonConstantLine`, `Algebra.isNonConstantLine_def`,
  `Algebra.isNonConstantLine_iff`, `Algebra.isNonConstantLine_iff_not_range_le_C`: non-constant
  affine lines $g \colon A \to_k k[T]$ and constancy characterization for polynomial endomorphisms.
* `Algebra.chainConstAlongSubalgebra`, `Algebra.chainConstAlongSubalgebra_def`,
  `Algebra.mem_chainConstAlongSubalgebra_iff`,
  `Algebra.mem_chainConstAlongSubalgebra_iff_exists_sub_mem_ker`,
  `Algebra.aeval_apply_eq_of_mem_chainConstAlongSubalgebra`,
  `Algebra.chainRegularSubalgebra`, `Algebra.chainRegularSubalgebra_def`,
  `Algebra.chainRegularSubalgebra_eq_iInf`, `Algebra.mem_chainRegularSubalgebra_iff`,
  `Algebra.IsChainRegularTrivial`, `Algebra.isChainRegularTrivial_def`,
  `Algebra.isChainRegularTrivial_iff`: $\mathcal{O}_{\mathrm{ch}, g}(A)$,
  $\mathcal{O}_{\mathrm{ch}}(A)$, and $\mathbb{A}^1$-chain regularity triviality.
* `Algebra.mul_mem_chainConstAlongSubalgebra_imp_or`,
  `Algebra.mul_mem_chainConstAlongSubalgebra_and_of_map_ne_zero`,
  `Algebra.exists_mul_mem_chainConstAlongSubalgebra_ne_zero_and_not_mem`,
  `Algebra.mem_chainConstAlongSubalgebra_of_isUnit`,
  `Algebra.mem_chainRegularSubalgebra_of_isUnit`,
  `Algebra.units_eq_algebraMap_of_isChainRegularTrivial`,
  `Algebra.ringHom_ker_ne_bot_of_trdeg_ge_two`,
  `Algebra.localizationAwayChainConstEquiv`,
  `Algebra.chainConstAlongSubalgebra_id`,
  `Algebra.not_isNoetherianRing_chainConstAlongSubalgebra_yAxis`,
  `Algebra.mem_inf_chainConstAlongSubalgebra_iff_of_exists_aeval_eq`: multiplicative factorization
  (with sharp Erratum 1 repairs and counterexample), unit rigidity, kernel non-triviality in
  transcendence degree $\ge 2$, principal-open birationality, dimension sharpness,
  non-Noetherianity along the $y$-axis in $k[X_0, X_1]$, and intersecting-line kernel description.
* `Algebra.chainRegularSubalgebra_map_le`, `Algebra.chainRegularSubalgebraMap`,
  `Algebra.chainRegularSubalgebraEquiv`, `Algebra.isChainRegularTrivial_congr`,
  `Algebra.chainRegularSubalgebra_le_makarLimanovSubalgebra`,
  `Algebra.chainRegularSubalgebra_le_kerSubalgebra_lnd`,
  `Algebra.isChainRegularTrivial_of_isMakarLimanovTrivial`,
  `Algebra.chainRegularSubalgebraPolynomialEquiv`,
  `Algebra.isChainRegularTrivial_polynomial`, `Algebra.not_isChainRegularTrivial_laurent`:
  functoriality, inclusion in the Makar–Limanov subalgebra and LND kernels, $\mathbb{A}^1$-homotopy
  invariance $\mathcal{O}_{\mathrm{ch}}(A) \simeq_k \mathcal{O}_{\mathrm{ch}}(A[T])$, and
  separating witnesses on $k[T]$ and $k[T, T^{-1}]$.
-/

@[expose] public noncomputable section

open Polynomial

namespace Polynomial

/-- A $k$-algebra endomorphism $\varphi \colon k[T] \to_k k[T]$ over a commutative semiring $k$ has
constant image on all polynomials if and only if $\varphi(T)$ is a constant polynomial. -/
theorem isConstant_algHom_iff {k : Type*} [CommSemiring k]
    (φ : Polynomial k →ₐ[k] Polynomial k) :
    (∀ p : Polynomial k, ∃ c : k, φ p = Polynomial.C c) ↔
      ∃ c : k, φ Polynomial.X = Polynomial.C c := by
  refine ⟨fun h ↦ h Polynomial.X, fun ⟨c, hc⟩ p ↦ ?_⟩
  have hφ : φ = Polynomial.CAlgHom.comp (Polynomial.aeval c) := by
    apply Polynomial.algHom_ext
    simpa using hc
  exact ⟨Polynomial.aeval c p, by rw [hφ]; rfl⟩

end Polynomial

namespace Algebra

/-! ### 1. Definitions and basic algebraic properties -/

section Basic

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- An affine line $g \colon A \to_k k[T]$ in $\mathrm{Spec}(A)$ is *non-constant* if some element
$a \in A$ maps to a polynomial of degree at least $1$. -/
def IsNonConstantLine (g : A →ₐ[k] Polynomial k) : Prop :=
  ∃ a : A, 1 ≤ (g a).natDegree

/-- Definitional unfolding of `Algebra.IsNonConstantLine`. -/
theorem isNonConstantLine_def (g : A →ₐ[k] Polynomial k) :
    IsNonConstantLine g = (∃ a : A, 1 ≤ (g a).natDegree) := rfl

@[simp, grind =]
theorem isNonConstantLine_iff (g : A →ₐ[k] Polynomial k) :
    IsNonConstantLine g ↔ ∃ a : A, 1 ≤ (g a).natDegree := Iff.rfl

/-- An affine line $g \colon A \to_k k[T]$ is non-constant if and only if its range is not
contained in the scalar subalgebra $\bot = k \subseteq k[T]$. -/
theorem isNonConstantLine_iff_not_range_le_C (g : A →ₐ[k] Polynomial k) :
    IsNonConstantLine g ↔ ¬ g.range ≤ ⊥ := by
  rw [isNonConstantLine_iff]
  refine ⟨fun ⟨a, ha⟩ hle ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hle ⟨a, rfl⟩)
    have hc' : (Polynomial.C c).natDegree = (g a).natDegree := by
      rw [← Polynomial.algebraMap_eq, hc]
      rfl
    rw [Polynomial.natDegree_C] at hc'
    omega
  · by_contra! hdeg
    apply hnot
    rintro _ ⟨a, rfl⟩
    rw [Algebra.mem_bot, Polynomial.algebraMap_eq]
    exact ⟨(g a).coeff 0, (Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp (hdeg a))).symm⟩

/-- The $k$-subalgebra $\mathcal{O}_{\mathrm{ch}, g}(A) = \{f \in A \mid \exists c \in k,\,
g(f) = C(c)\}$ of elements of $A$ that are constant along the affine line $g \colon A \to_k k[T]$.
-/
def chainConstAlongSubalgebra (g : A →ₐ[k] Polynomial k) : Subalgebra k A where
  carrier := {f : A | ∃ c : k, g f = Polynomial.C c}
  mul_mem' := by
    rintro f₁ f₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    exact ⟨c₁ * c₂, by rw [map_mul, hc₁, hc₂, Polynomial.C_mul]⟩
  one_mem' := ⟨1, by rw [map_one, Polynomial.C_1]⟩
  add_mem' := by
    rintro f₁ f₂ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂, Polynomial.C_add]⟩
  zero_mem' := ⟨0, by rw [map_zero, Polynomial.C_0]⟩
  algebraMap_mem' c := ⟨c, g.commutes c⟩

/-- Definitional unfolding of the carrier of `Algebra.chainConstAlongSubalgebra`. -/
theorem chainConstAlongSubalgebra_def (g : A →ₐ[k] Polynomial k) :
    (chainConstAlongSubalgebra g : Set A) = {f : A | ∃ c : k, g f = Polynomial.C c} := rfl

@[simp, grind =]
theorem mem_chainConstAlongSubalgebra_iff {g : A →ₐ[k] Polynomial k} {f : A} :
    f ∈ chainConstAlongSubalgebra g ↔ ∃ c : k, g f = Polynomial.C c := Iff.rfl

/-- Explicit kernel decomposition $\mathcal{O}_{\mathrm{ch}, g}(A) = k + \ker(g)$: an element
$f \in A$ lies in `chainConstAlongSubalgebra g` if and only if $f - c \in \ker(g)$ for some
$c \in k$. -/
theorem mem_chainConstAlongSubalgebra_iff_exists_sub_mem_ker {g : A →ₐ[k] Polynomial k} {f : A} :
    f ∈ chainConstAlongSubalgebra g ↔ ∃ c : k, f - algebraMap k A c ∈ RingHom.ker g.toRingHom := by
  rw [mem_chainConstAlongSubalgebra_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, hc, g.commutes,
      Polynomial.algebraMap_eq, sub_self]
  · rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, g.commutes,
      Polynomial.algebraMap_eq, sub_eq_zero] at hc
    exact hc

/-- Evaluation along an affine line $g \colon A \to_k k[T]$ sends any $f \in
\mathcal{O}_{\mathrm{ch}, g}(A)$ to the same value at every $t_1, t_2 \in k$. -/
theorem aeval_apply_eq_of_mem_chainConstAlongSubalgebra {g : A →ₐ[k] Polynomial k} {f : A}
    (hf : f ∈ chainConstAlongSubalgebra g) (t₁ t₂ : k) :
    Polynomial.aeval t₁ (g f) = Polynomial.aeval t₂ (g f) := by
  obtain ⟨c, hc⟩ := mem_chainConstAlongSubalgebra_iff.mp hf
  simp [hc]

variable (k A) in
/-- The $k$-subalgebra $\mathcal{O}_{\mathrm{ch}}(A) = \bigcap_{g : A \to_k k[T]}
\mathcal{O}_{\mathrm{ch}, g}(A)$ of $\mathbb{A}^1$-chain-invariant regular functions on $A$. -/
def chainRegularSubalgebra : Subalgebra k A :=
  ⨅ g : A →ₐ[k] Polynomial k, chainConstAlongSubalgebra g

variable (k A) in
/-- Definitional unfolding of `Algebra.chainRegularSubalgebra`. -/
theorem chainRegularSubalgebra_def :
    chainRegularSubalgebra k A = ⨅ g : A →ₐ[k] Polynomial k, chainConstAlongSubalgebra g := rfl

variable (k A) in
/-- Infimum representation of `Algebra.chainRegularSubalgebra`. -/
theorem chainRegularSubalgebra_eq_iInf :
    chainRegularSubalgebra k A = ⨅ g : A →ₐ[k] Polynomial k, chainConstAlongSubalgebra g := rfl

@[simp, grind =]
theorem mem_chainRegularSubalgebra_iff {f : A} :
    f ∈ chainRegularSubalgebra k A ↔ ∀ g : A →ₐ[k] Polynomial k, ∃ c : k, g f = Polynomial.C c := by
  simp [chainRegularSubalgebra_def]

variable (k A) in
/-- A commutative $k$-algebra $A$ is *$\mathbb{A}^1$-chain regular trivial* if
$\mathcal{O}_{\mathrm{ch}}(A) = \bot$ (every regular function constant along all affine lines lies
in the image of $k \to A$). -/
def IsChainRegularTrivial : Prop :=
  chainRegularSubalgebra k A = ⊥

variable (k A) in
/-- Definitional unfolding of `Algebra.IsChainRegularTrivial`. -/
theorem isChainRegularTrivial_def :
    IsChainRegularTrivial k A = (chainRegularSubalgebra k A = ⊥) := rfl

variable (k A) in
@[simp, grind =]
theorem isChainRegularTrivial_iff :
    IsChainRegularTrivial k A ↔ chainRegularSubalgebra k A = ⊥ := Iff.rfl

/-- Sharp Repair (a) of the multiplicative property along an affine line: if
$f_1 f_2 \in \mathcal{O}_{\mathrm{ch}, g}(A)$, then $f_1 \in \mathcal{O}_{\mathrm{ch}, g}(A)$ or
$f_2 \in \mathcal{O}_{\mathrm{ch}, g}(A)$. -/
theorem mul_mem_chainConstAlongSubalgebra_imp_or {g : A →ₐ[k] Polynomial k} {f₁ f₂ : A}
    (h : f₁ * f₂ ∈ chainConstAlongSubalgebra g) :
    f₁ ∈ chainConstAlongSubalgebra g ∨ f₂ ∈ chainConstAlongSubalgebra g := by
  obtain ⟨c, hc⟩ := mem_chainConstAlongSubalgebra_iff.mp h
  rw [map_mul] at hc
  by_cases h₁ : g f₁ = 0
  · exact Or.inl ⟨0, by simp [h₁]⟩
  · by_cases h₂ : g f₂ = 0
    · exact Or.inr ⟨0, by simp [h₂]⟩
    · have hdeg : (g f₁).natDegree + (g f₂).natDegree = 0 := by
        rw [← Polynomial.natDegree_mul h₁ h₂, hc, Polynomial.natDegree_C]
      have hdeg₁ : (g f₁).natDegree = 0 := by omega
      exact Or.inl ⟨(g f₁).coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg₁⟩

/-- Sharp Repair (b) of the multiplicative property along an affine line: if
$f_1 f_2 \in \mathcal{O}_{\mathrm{ch}, g}(A)$ and $g(f_1 f_2) \neq 0$, then both
$f_1 \in \mathcal{O}_{\mathrm{ch}, g}(A)$ and $f_2 \in \mathcal{O}_{\mathrm{ch}, g}(A)$. -/
theorem mul_mem_chainConstAlongSubalgebra_and_of_map_ne_zero {g : A →ₐ[k] Polynomial k} {f₁ f₂ : A}
    (h : f₁ * f₂ ∈ chainConstAlongSubalgebra g) (hne : g (f₁ * f₂) ≠ 0) :
    f₁ ∈ chainConstAlongSubalgebra g ∧ f₂ ∈ chainConstAlongSubalgebra g := by
  obtain ⟨c, hc⟩ := mem_chainConstAlongSubalgebra_iff.mp h
  rw [map_mul] at hc hne
  have h₁ : g f₁ ≠ 0 := left_ne_zero_of_mul hne
  have h₂ : g f₂ ≠ 0 := right_ne_zero_of_mul hne
  have hdeg : (g f₁).natDegree + (g f₂).natDegree = 0 := by
    rw [← Polynomial.natDegree_mul h₁ h₂, hc, Polynomial.natDegree_C]
  have hdeg₁ : (g f₁).natDegree = 0 := by omega
  have hdeg₂ : (g f₂).natDegree = 0 := by omega
  exact ⟨⟨(g f₁).coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg₁⟩,
    ⟨(g f₂).coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hdeg₂⟩⟩

/-- Every unit $u \in A^\times$ of a $k$-algebra $A$ lies in $\mathcal{O}_{\mathrm{ch}, g}(A)$ for
every affine line $g \colon A \to_k k[T]$ ($\mathbb{G}_m$ is $\mathbb{A}^1$-rigid). -/
theorem mem_chainConstAlongSubalgebra_of_isUnit (g : A →ₐ[k] Polynomial k) {u : A}
    (hu : IsUnit u) : u ∈ chainConstAlongSubalgebra g := by
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp (hu.map g)
  exact ⟨r, hr.symm⟩

/-- Every unit $u \in A^\times$ of a $k$-algebra $A$ lies in $\mathcal{O}_{\mathrm{ch}}(A)$. -/
theorem mem_chainRegularSubalgebra_of_isUnit {u : A} (hu : IsUnit u) :
    u ∈ chainRegularSubalgebra k A := by
  rw [mem_chainRegularSubalgebra_iff]
  intro g
  exact mem_chainConstAlongSubalgebra_iff.mp (mem_chainConstAlongSubalgebra_of_isUnit g hu)

/-- If $A$ is $\mathbb{A}^1$-chain regular trivial over $k$, then every unit of $A$ lies in the
image of $k^\times \to A^\times$. -/
theorem units_eq_algebraMap_of_isChainRegularTrivial (h : IsChainRegularTrivial k A) {u : A}
    (hu : IsUnit u) : ∃ c : kˣ, algebraMap k A c = u := by
  have hmem : u ∈ (⊥ : Subalgebra k A) := h ▸ mem_chainRegularSubalgebra_of_isUnit hu
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hmem
  by_cases hc0 : c = 0
  · subst hc0
    rw [map_zero] at hc
    have h01 : (0 : A) = 1 := isUnit_zero_iff.mp (hc ▸ hu)
    exact ⟨1, by rw [Units.val_one, map_one, ← h01, hc]⟩
  · exact ⟨Units.mk0 c hc0, hc⟩

/-- If $A$ is an integral domain over a field $k$ whose fraction field has transcendence degree at
least $2$ over $k$, then every $k$-algebra homomorphism $g \colon A \to_k k[T]$ has nonzero
kernel. -/
theorem ringHom_ker_ne_bot_of_trdeg_ge_two [IsDomain A]
    (htr : 2 ≤ Algebra.trdeg k (FractionRing A)) (g : A →ₐ[k] Polynomial k) :
    RingHom.ker g.toRingHom ≠ ⊥ := by
  intro hbot
  have hinj : Function.Injective g :=
    (RingHom.injective_iff_ker_eq_bot g.toRingHom).mpr hbot
  have hAK : Function.Injective (algebraMap A (FractionRing A)) :=
    IsFractionRing.injective A (FractionRing A)
  have : FaithfulSMul A (FractionRing A) :=
    (faithfulSMul_iff_algebraMap_injective A (FractionRing A)).mpr hAK
  have : Algebra.IsAlgebraic A (FractionRing A) :=
    IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  have htower := trdeg_add_eq k A (A := FractionRing A)
  rw [_root_.trdeg_eq_zero (R := A) (A := FractionRing A), add_zero] at htower
  have htrA : 2 ≤ Algebra.trdeg k A := by
    rw [htower]
    exact htr
  let e : A ≃ₐ[k] g.range := AlgEquiv.ofInjective g hinj
  have hsub : Algebra.trdeg k g.range ≤ Algebra.trdeg k (Polynomial k) :=
    _root_.trdeg_le_of_injective g.range.val Subtype.val_injective
  have heq_tr : Cardinal.lift.{u_1} (Algebra.trdeg k A) =
      Cardinal.lift.{u_2} (Algebra.trdeg k g.range) :=
    _root_.AlgEquiv.lift_trdeg_eq e
  have hbad : (2 : Cardinal) ≤ 1 := by
    calc
      (2 : Cardinal) = Cardinal.lift.{u_1} (2 : Cardinal.{u_2}) := by simp
      _ ≤ Cardinal.lift.{u_1} (Algebra.trdeg k A) := Cardinal.lift_le.mpr htrA
      _ = Cardinal.lift.{u_2} (Algebra.trdeg k g.range) := heq_tr
      _ ≤ Cardinal.lift.{u_2} (Algebra.trdeg k (Polynomial k)) := Cardinal.lift_le.mpr hsub
      _ = 1 := by rw [Polynomial.trdeg_of_isDomain]; simp
  norm_num at hbad

/-- For any element $f \in \ker(g)$ of an affine line $g \colon A \to_k k[T]$ (in particular any
nonzero $f \in \ker(g)$), the inclusion $\mathcal{O}_{\mathrm{ch}, g}(A) \hookrightarrow A$ induces
a canonical $k$-algebra isomorphism $\mathcal{O}_{\mathrm{ch}, g}(A)[1/f] \simeq_k A[1/f]$,
witnessing birationality of $\mathrm{Spec}(A) \to \mathrm{Spec}(\mathcal{O}_{\mathrm{ch}, g}(A))$
on the principal open $D(f)$. -/
def localizationAwayChainConstEquiv (g : A →ₐ[k] Polynomial k) {f : A}
    (hf : f ∈ RingHom.ker g.toRingHom) :
    Localization.Away (⟨f, ⟨0, by simpa using hf⟩⟩ : chainConstAlongSubalgebra g) ≃ₐ[k]
      Localization.Away f :=
  let fSub : chainConstAlongSubalgebra g := ⟨f, ⟨0, by simpa using hf⟩⟩
  have hf_map : g f = 0 := hf
  have hmul_mem : ∀ a : A, f * a ∈ chainConstAlongSubalgebra g := fun a ↦
    ⟨0, by rw [map_mul, hf_map, zero_mul, Polynomial.C_0]⟩
  let invBase : A →ₐ[k] Localization.Away fSub :=
    { toFun := fun a ↦
        algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub) ⟨f * a, hmul_mem a⟩ *
          IsLocalization.Away.invSelf fSub
      map_one' := by
        have h1 : (⟨f * 1, hmul_mem 1⟩ : chainConstAlongSubalgebra g) = fSub :=
          Subtype.ext (mul_one f)
        rw [h1, IsLocalization.Away.mul_invSelf]
      map_mul' := fun a b ↦ by
        have hab : (⟨f * (a * b), hmul_mem (a * b)⟩ : chainConstAlongSubalgebra g) * fSub =
            ⟨f * a, hmul_mem a⟩ * ⟨f * b, hmul_mem b⟩ :=
          Subtype.ext (by dsimp [fSub]; ring)
        calc
          algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub)
              ⟨f * (a * b), hmul_mem (a * b)⟩ *
              IsLocalization.Away.invSelf fSub
            = algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub)
                ⟨f * (a * b), hmul_mem (a * b)⟩ *
                (algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub) fSub *
                  IsLocalization.Away.invSelf fSub) *
                IsLocalization.Away.invSelf fSub := by
              rw [IsLocalization.Away.mul_invSelf, mul_one]
          _ = algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub)
                (⟨f * (a * b), hmul_mem (a * b)⟩ * fSub) *
                IsLocalization.Away.invSelf fSub * IsLocalization.Away.invSelf fSub := by
              rw [map_mul]; ring
          _ = (algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub)
                ⟨f * a, hmul_mem a⟩ *
                IsLocalization.Away.invSelf fSub) *
              (algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub)
                ⟨f * b, hmul_mem b⟩ *
                IsLocalization.Away.invSelf fSub) := by
              rw [hab, map_mul]; ring
      map_zero' := by
        have h0 : (⟨f * 0, hmul_mem 0⟩ : chainConstAlongSubalgebra g) = 0 :=
          Subtype.ext (mul_zero f)
        exact (congrArg
          (fun x ↦ algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub) x *
            IsLocalization.Away.invSelf fSub) h0).trans (by rw [map_zero, zero_mul])
      map_add' := fun a b ↦ by
        have hadd : (⟨f * (a + b), hmul_mem (a + b)⟩ : chainConstAlongSubalgebra g) =
            ⟨f * a, hmul_mem a⟩ + ⟨f * b, hmul_mem b⟩ :=
          Subtype.ext (mul_add f a b)
        rw [hadd, map_add, add_mul]
      commutes' := fun c ↦ by
        have hc : (⟨f * algebraMap k A c, hmul_mem (algebraMap k A c)⟩ :
            chainConstAlongSubalgebra g) =
            algebraMap k (chainConstAlongSubalgebra g) c * fSub :=
          Subtype.ext (mul_comm f (algebraMap k A c))
        rw [hc, map_mul, mul_assoc, IsLocalization.Away.mul_invSelf, mul_one,
          ← IsScalarTower.algebraMap_apply] }
  have hinvUnit : IsUnit (invBase f) := by
    change IsUnit (algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub)
        ⟨f * f, hmul_mem f⟩ * IsLocalization.Away.invSelf fSub)
    refine IsUnit.mul ?_ ⟨⟨IsLocalization.Away.invSelf fSub,
        algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub) fSub,
        by rw [mul_comm, IsLocalization.Away.mul_invSelf],
        IsLocalization.Away.mul_invSelf fSub⟩, rfl⟩
    have hsq : (⟨f * f, hmul_mem f⟩ : chainConstAlongSubalgebra g) = fSub * fSub :=
      Subtype.ext rfl
    rw [hsq, map_mul]
    exact (IsLocalization.Away.algebraMap_isUnit fSub).mul
      (IsLocalization.Away.algebraMap_isUnit fSub)
  let fwdBase : chainConstAlongSubalgebra g →ₐ[k] Localization.Away f :=
    (IsScalarTower.toAlgHom k A (Localization.Away f)).comp (chainConstAlongSubalgebra g).val
  have hfwdUnit : IsUnit (fwdBase fSub) := IsLocalization.Away.algebraMap_isUnit f
  let fwd : Localization.Away fSub →ₐ[k] Localization.Away f :=
    IsLocalization.Away.liftAlgHom fSub hfwdUnit
  let inv : Localization.Away f →ₐ[k] Localization.Away fSub :=
    IsLocalization.Away.liftAlgHom f hinvUnit
  AlgEquiv.ofAlgHom fwd inv
    (by
      apply AlgHom.toRingHom_injective
      refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun a ↦ ?_)
      have hinv_a : inv (algebraMap A (Localization.Away f) a) = invBase a := by
        change IsLocalization.Away.lift f hinvUnit (algebraMap A (Localization.Away f) a) =
          invBase a
        exact IsLocalization.Away.lift_eq f hinvUnit a
      have hfwd_fa : fwd (algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub)
          ⟨f * a, hmul_mem a⟩) = algebraMap A (Localization.Away f) (f * a) := by
        change IsLocalization.Away.lift fSub hfwdUnit
            (algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub)
              ⟨f * a, hmul_mem a⟩) = fwdBase ⟨f * a, hmul_mem a⟩
        exact IsLocalization.Away.lift_eq fSub hfwdUnit ⟨f * a, hmul_mem a⟩
      have hfwd_inv : fwd (IsLocalization.Away.invSelf fSub) = IsLocalization.Away.invSelf f := by
        refine (IsLocalization.Away.algebraMap_isUnit f).mul_left_cancel ?_
        have h1 : algebraMap A (Localization.Away f) f =
            fwd (algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub) fSub) := by
          change fwdBase fSub = IsLocalization.Away.lift fSub hfwdUnit
              (algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub) fSub)
          exact (IsLocalization.Away.lift_eq fSub hfwdUnit fSub).symm
        rw [IsLocalization.Away.mul_invSelf, h1, ← map_mul, IsLocalization.Away.mul_invSelf,
          map_one]
      change fwd (inv (algebraMap A (Localization.Away f) a)) = algebraMap A (Localization.Away f) a
      rw [hinv_a]
      change fwd (algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub)
          ⟨f * a, hmul_mem a⟩ * IsLocalization.Away.invSelf fSub) =
        algebraMap A (Localization.Away f) a
      rw [map_mul, hfwd_fa, hfwd_inv, map_mul, mul_comm (algebraMap A _ f), mul_assoc,
        IsLocalization.Away.mul_invSelf, mul_one])
    (by
      apply AlgHom.toRingHom_injective
      refine IsLocalization.ringHom_ext (Submonoid.powers fSub) (RingHom.ext fun b ↦ ?_)
      have hfwd_b : fwd (algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub) b) =
          algebraMap A (Localization.Away f) b.1 := by
        change IsLocalization.Away.lift fSub hfwdUnit
            (algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub) b) = fwdBase b
        exact IsLocalization.Away.lift_eq fSub hfwdUnit b
      have hinv_b : inv (algebraMap A (Localization.Away f) b.1) = invBase b.1 := by
        change IsLocalization.Away.lift f hinvUnit (algebraMap A (Localization.Away f) b.1) =
          invBase b.1
        exact IsLocalization.Away.lift_eq f hinvUnit b.1
      have hsub_mul : (⟨f * b.1, hmul_mem b.1⟩ : chainConstAlongSubalgebra g) = fSub * b :=
        Subtype.ext rfl
      change inv (fwd (algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub) b)) =
        algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub) b
      rw [hfwd_b, hinv_b]
      change algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub)
          ⟨f * b.1, hmul_mem b.1⟩ * IsLocalization.Away.invSelf fSub =
        algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub) b
      rw [hsub_mul, map_mul, mul_comm (algebraMap _ _ fSub), mul_assoc,
        IsLocalization.Away.mul_invSelf, mul_one])

@[simp]
theorem localizationAwayChainConstEquiv_algebraMap
    (g : A →ₐ[k] Polynomial k) {f : A} (hf : f ∈ RingHom.ker g.toRingHom)
    (b : chainConstAlongSubalgebra g) :
    localizationAwayChainConstEquiv g hf
      (algebraMap (chainConstAlongSubalgebra g) _ b) =
      algebraMap A (Localization.Away f) b.1 := by
  let fSub : chainConstAlongSubalgebra g := ⟨f, ⟨0, by simpa using hf⟩⟩
  let fwdBase : chainConstAlongSubalgebra g →ₐ[k] Localization.Away f :=
    (IsScalarTower.toAlgHom k A (Localization.Away f)).comp (chainConstAlongSubalgebra g).val
  have hfwdUnit : IsUnit (fwdBase fSub) := IsLocalization.Away.algebraMap_isUnit f
  change IsLocalization.Away.lift fSub hfwdUnit
      (algebraMap (chainConstAlongSubalgebra g) (Localization.Away fSub) b) = fwdBase b
  exact IsLocalization.Away.lift_eq fSub hfwdUnit b

@[simp]
theorem localizationAwayChainConstEquiv_symm_algebraMap
    (g : A →ₐ[k] Polynomial k) {f : A} (hf : f ∈ RingHom.ker g.toRingHom) (a : A) :
    (localizationAwayChainConstEquiv g hf).symm
      (algebraMap A (Localization.Away f) a) =
      algebraMap (chainConstAlongSubalgebra g) _
        ⟨f * a, ⟨0, by
          have hf0 : g f = 0 := hf
          rw [map_mul, hf0, zero_mul, Polynomial.C_0]⟩⟩ *
        IsLocalization.Away.invSelf
          (⟨f, ⟨0, by simpa using hf⟩⟩ : chainConstAlongSubalgebra g) := by
  dsimp only [localizationAwayChainConstEquiv]
  rw [AlgEquiv.ofAlgHom_symm_apply, IsLocalization.Away.liftAlgHom_apply]
  exact IsLocalization.Away.lift_eq f _ a

/-- Intersecting-lines kernel description: if two affine lines $g_1, g_2 \colon A \to_k k[T]$
share a $k$-point ($\mathrm{ev}_{t_1} \circ g_1 = \mathrm{ev}_{t_2} \circ g_2$), then
$\mathcal{O}_{\mathrm{ch}, g_1}(A) \cap \mathcal{O}_{\mathrm{ch}, g_2}(A) = k + (\ker g_1 \cap
\ker g_2)$. -/
theorem mem_inf_chainConstAlongSubalgebra_iff_of_exists_aeval_eq
    {g₁ g₂ : A →ₐ[k] Polynomial k}
    (hinter : ∃ t₁ t₂ : k, (Polynomial.aeval t₁).comp g₁ = (Polynomial.aeval t₂).comp g₂)
    {f : A} :
    f ∈ chainConstAlongSubalgebra g₁ ⊓ chainConstAlongSubalgebra g₂ ↔
      ∃ c : k, f - algebraMap k A c ∈ RingHom.ker g₁.toRingHom ⊓ RingHom.ker g₂.toRingHom := by
  obtain ⟨t₁, t₂, ht⟩ := hinter
  rw [Algebra.mem_inf, mem_chainConstAlongSubalgebra_iff_exists_sub_mem_ker,
    mem_chainConstAlongSubalgebra_iff_exists_sub_mem_ker]
  refine ⟨fun ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ ↦ ?_, fun ⟨c, hc₁, hc₂⟩ ↦ ⟨⟨c, hc₁⟩, ⟨c, hc₂⟩⟩⟩
  have hev₁ : Polynomial.aeval t₁ (g₁ f) = c₁ := by
    have h0 : g₁ (f - algebraMap k A c₁) = 0 := hc₁
    rw [map_sub, g₁.commutes, Polynomial.algebraMap_eq, sub_eq_zero] at h0
    simp [h0]
  have hev₂ : Polynomial.aeval t₂ (g₂ f) = c₂ := by
    have h0 : g₂ (f - algebraMap k A c₂) = 0 := hc₂
    rw [map_sub, g₂.commutes, Polynomial.algebraMap_eq, sub_eq_zero] at h0
    simp [h0]
  have hc_eq : c₁ = c₂ := hev₁.symm.trans ((AlgHom.congr_fun ht f).trans hev₂)
  subst hc_eq
  exact ⟨c₁, hc₁, hc₂⟩

end Basic

section BasicExamples

variable (k : Type*) [Field k]

/-- Counterexample to the literal multiplicative claim when $g(f_1 f_2) = 0$ (Erratum 1): on
$k[X_0, X_1]$ along the $y$-axis $g = \mathrm{aeval}(0, T)$, the product $X_0 X_1$ is nonzero in
$k[X_0, X_1]$ and lies in $\mathcal{O}_{\mathrm{ch}, g}(k[X_0, X_1])$, yet $X_1 \notin
\mathcal{O}_{\mathrm{ch}, g}(k[X_0, X_1])$. -/
theorem exists_mul_mem_chainConstAlongSubalgebra_ne_zero_and_not_mem :
    let g : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := MvPolynomial.aeval ![0, Polynomial.X]
    ∃ f₁ f₂ : MvPolynomial (Fin 2) k,
      f₁ * f₂ ≠ 0 ∧ f₁ * f₂ ∈ chainConstAlongSubalgebra g ∧
        f₂ ∉ chainConstAlongSubalgebra g := by
  intro g
  refine ⟨MvPolynomial.X 0, MvPolynomial.X 1,
    mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1), ⟨0, by simp [g]⟩, ?_⟩
  rw [mem_chainConstAlongSubalgebra_iff]
  rintro ⟨c, hc⟩
  have hdeg := congrArg Polynomial.natDegree hc
  simp [g] at hdeg

/-- Dimension-sharpness witness: on $\mathbb{A}^1_k = \mathrm{Spec}(k[T])$ along the identity line
$\mathrm{id}_{k[T]}$, $\mathcal{O}_{\mathrm{ch}, \mathrm{id}}(k[T]) = \bot$. -/
@[simp]
theorem chainConstAlongSubalgebra_id :
    chainConstAlongSubalgebra (AlgHom.id k (Polynomial k)) = ⊥ := by
  ext p
  rw [mem_chainConstAlongSubalgebra_iff, Algebra.mem_bot, Polynomial.algebraMap_eq]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

private lemma coeff_yAxis_eval (p : MvPolynomial (Fin 2) k) (n : ℕ) :
    ((MvPolynomial.aeval ![0, Polynomial.X] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k) p).coeff
      n = p.coeff (Finsupp.single 1 n) := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | monomial d c =>
    rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_monomial]
    by_cases hd0 : d 0 = 0
    · have hd_eq : d = Finsupp.single 1 (d 1) := by
        ext i; fin_cases i
        · simpa [Finsupp.single_apply] using hd0
        · simp
      have hprod : (d.prod fun i e ↦ (![0, Polynomial.X] i : Polynomial k) ^ e) =
          Polynomial.X ^ d 1 := by
        conv_lhs => rw [hd_eq, Finsupp.prod_single_index (by simp)]
        rfl
      rw [hprod, Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hn : d 1 = n
      · subst hn; simp [← hd_eq]
      · have hne : d ≠ Finsupp.single 1 n := fun h ↦
          hn (by simpa using congrArg (fun m : Fin 2 →₀ ℕ ↦ m 1) h)
        simp [hn, hne]
    · have h0_mem : (0 : Fin 2) ∈ d.support := Finsupp.mem_support_iff.mpr hd0
      have hprod0 : (d.prod fun i e ↦ (![0, Polynomial.X] i : Polynomial k) ^ e) = 0 :=
        Finset.prod_eq_zero h0_mem (by simp [zero_pow hd0])
      rw [hprod0, mul_zero, Polynomial.coeff_zero, eq_comm, ite_eq_right_iff]
      intro heq
      have h0 := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) heq
      simp [hd0] at h0

/-- Non-Noetherianity of $\mathcal{O}_{\mathrm{ch}, g}$: on $k[X_0, X_1]$ along the $y$-axis
$g = \mathrm{aeval}(0, T)$, the subalgebra $\mathcal{O}_{\mathrm{ch}, g}(k[X_0, X_1]) =
k + X_0 k[X_0, X_1]$ is not Noetherian, witnessed by the ideal generated by
$\{X_0 X_1^n \mid n \in \mathbb{N}\}$. -/
theorem not_isNoetherianRing_chainConstAlongSubalgebra_yAxis :
    let g : MvPolynomial (Fin 2) k →ₐ[k] Polynomial k := MvPolynomial.aeval ![0, Polynomial.X]
    ¬ IsNoetherianRing (chainConstAlongSubalgebra g) := by
  intro g hnoeth
  let S := chainConstAlongSubalgebra g
  let e : ℕ → S := fun n ↦ ⟨MvPolynomial.X 0 * MvPolynomial.X 1 ^ n, ⟨0, by simp [g]⟩⟩
  let I : Ideal S := Ideal.span (Set.range e)
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg S).mp hnoeth I
  classical
  let M : ℕ := s.sup fun x : S ↦ x.1.degreeOf 1
  have hmem_span : e (M + 1) ∈ Ideal.span (s : Set S) := by
    rw [hs]; exact Ideal.subset_span ⟨M + 1, rfl⟩
  have h0_zero : ∀ z ∈ I, ∀ d : Fin 2 →₀ ℕ, d 0 = 0 → z.1.coeff d = 0 := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨n, rfl⟩ d hd0
      dsimp [e]
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
      split_ifs with heq
      · have h1 := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) heq
        simp [hd0] at h1
      · rfl
    · intro d _; simp
    · intro z₁ z₂ _ _ ih₁ ih₂ d hd0
      change (z₁.1 + z₂.1).coeff d = 0
      simp [AddMonoidAlgebra.coeff_add, ih₁ d hd0, ih₂ d hd0]
    · intro a z _ ih d hd0
      change (a.1 * z.1).coeff d = 0
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [Finset.mem_antidiagonal] at huv
      have hv0 : uv.2 0 = 0 := by
        have h0 := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) huv
        simp only [Finsupp.add_apply, hd0] at h0; omega
      rw [ih uv.2 hv0, mul_zero]
  let dTarget : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 (M + 1)
  have hcoeff_zero : ∀ y ∈ Ideal.span (s : Set S), y.1.coeff dTarget = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro x hx
      have hdeg_le : x.1.degreeOf 1 ≤ M := Finset.le_sup (f := fun z : S ↦ z.1.degreeOf 1) hx
      by_contra hne
      have h1 : dTarget 1 ≤ x.1.degreeOf 1 :=
        MvPolynomial.monomial_le_degreeOf 1 (MvPolynomial.mem_support_iff.mpr hne)
      have hd1 : dTarget 1 = M + 1 := by simp [dTarget]
      omega
    · simp
    · intro x₁ x₂ _ _ ih₁ ih₂
      change (x₁.1 + x₂.1).coeff dTarget = 0
      simp [AddMonoidAlgebra.coeff_add, ih₁, ih₂]
    · intro r x hx ih
      obtain ⟨c, hc⟩ := mem_chainConstAlongSubalgebra_iff.mp r.2
      change (r.1 * x.1).coeff dTarget = 0
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun pq hpq ↦ ?_
      rw [Finset.mem_antidiagonal] at hpq
      have hp0_or : pq.1 0 = 0 ∨ pq.2 0 = 0 := by
        have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) hpq
        have hdt0 : dTarget 0 = 1 := by simp [dTarget]
        rw [Finsupp.add_apply, hdt0] at h0
        omega
      rcases hp0_or with hp0 | hq0
      · by_cases hp1 : pq.1 1 = 0
        · have hp_zero : pq.1 = 0 := by ext i; fin_cases i <;> assumption
          have hq_eq : pq.2 = dTarget := by rw [hp_zero, zero_add] at hpq; exact hpq
          rw [hq_eq, ih, mul_zero]
        · have hpq1_eq : pq.1 = Finsupp.single 1 (pq.1 1) := by
            ext i; fin_cases i
            · simpa [Finsupp.single_apply] using hp0
            · simp
          have hr_zero : r.1.coeff pq.1 = 0 := by
            rw [hpq1_eq, ← coeff_yAxis_eval k r.1 (pq.1 1)]
            change (g r.1).coeff (pq.1 1) = 0
            rw [hc, Polynomial.coeff_C_of_ne_zero hp1]
          rw [hr_zero, zero_mul]
      · have hxI : x ∈ I := hs ▸ hx
        rw [h0_zero x hxI pq.2 hq0, mul_zero]
  have h1 : (e (M + 1)).1.coeff dTarget = 1 := by
    dsimp [e, dTarget]
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_pow,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
    simp
  exact one_ne_zero (h1.symm.trans (hcoeff_zero (e (M + 1)) hmem_span))

end BasicExamples

/-! ### 2. Functoriality, Makar–Limanov inclusion, homotopy invariance, and witnesses -/

section FunctorialityAndHomotopy

/-- Functoriality of $\mathcal{O}_{\mathrm{ch}}$ under $k$-algebra homomorphisms:
$\varphi(\mathcal{O}_{\mathrm{ch}}(A)) \le \mathcal{O}_{\mathrm{ch}}(B)$. -/
theorem chainRegularSubalgebra_map_le {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) :
    (chainRegularSubalgebra k A).map φ ≤ chainRegularSubalgebra k B := by
  rintro _ ⟨a, ha, rfl⟩
  change a ∈ chainRegularSubalgebra k A at ha
  rw [mem_chainRegularSubalgebra_iff] at ha ⊢
  intro g
  exact ha (g.comp φ)

/-- The $k$-algebra homomorphism $\mathcal{O}_{\mathrm{ch}}(A) \to_k \mathcal{O}_{\mathrm{ch}}(B)$
induced functorially by a $k$-algebra homomorphism $\varphi \colon A \to_k B$. -/
def chainRegularSubalgebraMap {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) :
    chainRegularSubalgebra k A →ₐ[k] chainRegularSubalgebra k B where
  toFun x := ⟨φ x.1, chainRegularSubalgebra_map_le φ ⟨x.1, x.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' x y := Subtype.ext (map_mul φ x.1 y.1)
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ x.1 y.1)
  commutes' c := Subtype.ext (φ.commutes c)

/-- Definitional unfolding of `Algebra.chainRegularSubalgebraMap` on underlying elements. -/
theorem chainRegularSubalgebraMap_def {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (x : chainRegularSubalgebra k A) :
    (chainRegularSubalgebraMap φ x).1 = φ x.1 := rfl

@[simp, grind =]
theorem coe_chainRegularSubalgebraMap_apply {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (x : chainRegularSubalgebra k A) :
    (chainRegularSubalgebraMap φ x : B) = φ x := rfl

@[simp]
theorem chainRegularSubalgebraMap_id (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    chainRegularSubalgebraMap (AlgHom.id k A) = AlgHom.id k (chainRegularSubalgebra k A) := by
  ext x; rfl

@[simp]
theorem chainRegularSubalgebraMap_comp {k A B C : Type*} [Field k] [CommRing A] [CommRing B]
    [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C] (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) :
    chainRegularSubalgebraMap (ψ.comp φ) =
      (chainRegularSubalgebraMap ψ).comp (chainRegularSubalgebraMap φ) := by
  ext x; rfl

/-- The $k$-algebra isomorphism $\mathcal{O}_{\mathrm{ch}}(A) \simeq_k \mathcal{O}_{\mathrm{ch}}(B)$
induced by a $k$-algebra isomorphism $e \colon A \simeq_k B$. -/
def chainRegularSubalgebraEquiv {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    chainRegularSubalgebra k A ≃ₐ[k] chainRegularSubalgebra k B :=
  AlgEquiv.ofAlgHom (chainRegularSubalgebraMap e.toAlgHom)
    (chainRegularSubalgebraMap e.symm.toAlgHom)
    (by ext x; simp)
    (by ext x; simp)

/-- Definitional unfolding of `Algebra.chainRegularSubalgebraEquiv` on underlying elements. -/
theorem chainRegularSubalgebraEquiv_def {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (x : chainRegularSubalgebra k A) :
    (chainRegularSubalgebraEquiv e x).1 = e x.1 := rfl

@[simp, grind =]
theorem coe_chainRegularSubalgebraEquiv_apply {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (x : chainRegularSubalgebra k A) :
    (chainRegularSubalgebraEquiv e x : B) = e x := rfl

@[simp, grind =]
theorem chainRegularSubalgebraEquiv_symm {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    (chainRegularSubalgebraEquiv e).symm = chainRegularSubalgebraEquiv e.symm := rfl

@[simp]
theorem chainRegularSubalgebraEquiv_refl (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    chainRegularSubalgebraEquiv (AlgEquiv.refl : A ≃ₐ[k] A) = AlgEquiv.refl := by
  ext x; rfl

@[simp]
theorem chainRegularSubalgebraEquiv_trans {k A B C : Type*} [Field k] [CommRing A] [CommRing B]
    [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C] (e₁ : A ≃ₐ[k] B) (e₂ : B ≃ₐ[k] C) :
    chainRegularSubalgebraEquiv (e₁.trans e₂) =
      (chainRegularSubalgebraEquiv e₁).trans (chainRegularSubalgebraEquiv e₂) := by
  ext x; rfl

/-- Isomorphism invariance of `Algebra.IsChainRegularTrivial`. -/
theorem isChainRegularTrivial_congr {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    IsChainRegularTrivial k A ↔ IsChainRegularTrivial k B := by
  refine ⟨fun hA ↦ ?_, fun hB ↦ ?_⟩
  · rw [isChainRegularTrivial_iff, eq_bot_iff]
    intro b hb
    have hmem : e.symm b ∈ chainRegularSubalgebra k A :=
      ((chainRegularSubalgebraEquiv e).symm ⟨b, hb⟩).2
    rw [(isChainRegularTrivial_iff k A).mp hA] at hmem
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hmem
    exact Algebra.mem_bot.mpr ⟨c, by rw [← e.apply_symm_apply b, ← hc, e.commutes]⟩
  · rw [isChainRegularTrivial_iff, eq_bot_iff]
    intro a ha
    have hmem : e a ∈ chainRegularSubalgebra k B := (chainRegularSubalgebraEquiv e ⟨a, ha⟩).2
    rw [(isChainRegularTrivial_iff k B).mp hB] at hmem
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hmem
    exact Algebra.mem_bot.mpr ⟨c, e.injective (by rw [e.commutes, hc])⟩

/-- Inclusion in the Makar–Limanov subalgebra: over an algebraically closed field $k$ (in arbitrary
characteristic), for any reduced finitely generated $k$-algebra $A$,
$\mathcal{O}_{\mathrm{ch}}(A) \le \mathrm{ML}_k(A)$. -/
theorem chainRegularSubalgebra_le_makarLimanovSubalgebra {k A : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A] :
    chainRegularSubalgebra k A ≤ makarLimanovSubalgebra k A := by
  intro f hf
  rw [mem_makarLimanovSubalgebra_iff]
  intro D hD n hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  refine TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := k) fun p ↦ ?_
  rw [map_zero]
  let g : A →ₐ[k] Polynomial k := (Polynomial.mapAlgHom p).comp (D.expPolyHom hD.2.1)
  obtain ⟨c, hc⟩ := mem_chainRegularSubalgebra_iff.mp hf g
  have hcoeff := congrArg (fun q : Polynomial k ↦ q.coeff n) hc
  simpa [g, Polynomial.coeff_C_of_ne_zero hn0] using hcoeff

/-- Inclusion in kernels of locally nilpotent derivations in characteristic zero: over an
algebraically closed field $k$ of characteristic zero, for any reduced finitely generated
$k$-algebra $A$ and any locally nilpotent $k$-derivation $D \colon A \to A$,
$\mathcal{O}_{\mathrm{ch}}(A) \le \ker(D)$. -/
theorem chainRegularSubalgebra_le_kerSubalgebra_lnd {k A : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing A] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A]
    (D : Derivation k A A) (hD : D.IsLocallyNilpotent) :
    chainRegularSubalgebra k A ≤ D.kerSubalgebra := by
  let _ : Algebra ℚ k := DivisionRing.toRatAlgebra
  intro f hf
  have hf_ml : f ∈ makarLimanovSubalgebra k A :=
    chainRegularSubalgebra_le_makarLimanovSubalgebra hf
  have hLFI : (HigherDerivation.exp D).IsLFI :=
    (HigherDerivation.isLFI_exp_iff D).mpr hD
  have h1 := mem_makarLimanovSubalgebra_iff.mp hf_ml (HigherDerivation.exp D) hLFI 1 le_rfl
  rw [Derivation.mem_kerSubalgebra_iff]
  simpa using h1

/-- Over an algebraically closed field $k$, if a reduced finitely generated $k$-algebra $A$ is
Makar–Limanov trivial over $k$, then it is $\mathbb{A}^1$-chain regular trivial over $k$. -/
theorem isChainRegularTrivial_of_isMakarLimanovTrivial {k A : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A]
    (h : IsMakarLimanovTrivial k A) : IsChainRegularTrivial k A :=
  le_bot_iff.mp (chainRegularSubalgebra_le_makarLimanovSubalgebra.trans h.le)

/-- $\mathbb{A}^1$-homotopy invariance of $\mathcal{O}_{\mathrm{ch}}$: over an algebraically closed
field $k$, for any reduced finitely generated $k$-algebra $A$, `Polynomial.CAlgHom` induces a
canonical $k$-algebra isomorphism
$\mathcal{O}_{\mathrm{ch}}(A) \simeq_k \mathcal{O}_{\mathrm{ch}}(A[T])$. -/
def chainRegularSubalgebraPolynomialEquiv (k A : Type*) [Field k] [IsAlgClosed k]
    [CommRing A] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A] :
    chainRegularSubalgebra k A ≃ₐ[k] chainRegularSubalgebra k (Polynomial A) :=
  AlgEquiv.ofAlgHom
    (chainRegularSubalgebraMap ((Polynomial.CAlgHom : A →ₐ[A] Polynomial A).restrictScalars k))
    (chainRegularSubalgebraMap ((Polynomial.aeval (0 : A)).restrictScalars k))
    (by
      ext F n
      change (Polynomial.C (Polynomial.aeval (0 : A) F.1)).coeff n = F.1.coeff n
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [Polynomial.coeff_C_of_ne_zero hn]
        symm
        refine TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := k) fun p ↦ ?_
        rw [map_zero]
        let jp : Polynomial A →ₐ[k] Polynomial k := Polynomial.mapAlgHom p
        obtain ⟨c, hc⟩ := mem_chainRegularSubalgebra_iff.mp F.2 jp
        have hcoeff := congrArg (fun q : Polynomial k ↦ q.coeff n) hc
        simpa [jp, Polynomial.coeff_C_of_ne_zero hn] using hcoeff)
    (by
      ext a
      change Polynomial.aeval (0 : A) (Polynomial.C a.1) = a.1
      simp)

/-- Definitional unfolding of `Algebra.chainRegularSubalgebraPolynomialEquiv` on elements. -/
theorem chainRegularSubalgebraPolynomialEquiv_def (k A : Type*) [Field k] [IsAlgClosed k]
    [CommRing A] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A]
    (x : chainRegularSubalgebra k A) :
    (chainRegularSubalgebraPolynomialEquiv k A x).1 = Polynomial.C x.1 := rfl

@[simp, grind =]
theorem coe_chainRegularSubalgebraPolynomialEquiv_apply {k A : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A]
    (x : chainRegularSubalgebra k A) :
    (chainRegularSubalgebraPolynomialEquiv k A x : Polynomial A) = Polynomial.C x.1 := rfl

@[simp, grind =]
theorem coe_chainRegularSubalgebraPolynomialEquiv_symm_apply {k A : Type*} [Field k]
    [IsAlgClosed k] [CommRing A] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A]
    (F : chainRegularSubalgebra k (Polynomial A)) :
    ((chainRegularSubalgebraPolynomialEquiv k A).symm F : A) =
      Polynomial.aeval (0 : A) F.1 := rfl

/-! ### 3. Separating `[Nontrivial]` witnesses -/

/-- Positive `[Nontrivial]` witness: over any field $k$, the polynomial algebra $k[T]$ is
$\mathbb{A}^1$-chain regular trivial ($\mathcal{O}_{\mathrm{ch}}(k[T]) = \bot$). -/
theorem isChainRegularTrivial_polynomial (k : Type*) [Field k] :
    IsChainRegularTrivial k (Polynomial k) := by
  rw [isChainRegularTrivial_iff, eq_bot_iff]
  have hle : chainRegularSubalgebra k (Polynomial k) ≤
      chainConstAlongSubalgebra (AlgHom.id k (Polynomial k)) :=
    iInf_le _ (AlgHom.id k (Polynomial k))
  rwa [chainConstAlongSubalgebra_id] at hle

/-- Negative `[Nontrivial]` witness: over any field $k$, the Laurent polynomial algebra
$k[T, T^{-1}]$ is not $\mathbb{A}^1$-chain regular trivial
($\mathcal{O}_{\mathrm{ch}}(k[T, T^{-1}]) \neq \bot$). -/
theorem not_isChainRegularTrivial_laurent (k : Type*) [Field k] :
    ¬ IsChainRegularTrivial k (LaurentPolynomial k) := by
  intro htriv
  have hu : IsUnit (LaurentPolynomial.T 1 : LaurentPolynomial k) :=
    LaurentPolynomial.isUnit_T 1
  obtain ⟨c, hc⟩ := units_eq_algebraMap_of_isChainRegularTrivial htriv hu
  have hcoeff := congrArg (fun p : LaurentPolynomial k ↦ p.coeff 1) hc
  rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply,
    LaurentPolynomial.T_apply] at hcoeff
  simp at hcoeff

end FunctorialityAndHomotopy

end Algebra
