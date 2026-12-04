module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.GroupTheory.FixedSubgroup
public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.UnramifiedBaseChange
public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.ArchimedeanPackets
public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.TwistedTraceComparison
public import PaperLib.RepresentationTheory.ConjugateSelfDualBaseChange.GlobalBaseChange

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unitary-to-$\mathrm{GL}_n$ Conjugate Self-Dual Base Change: Entry Point and Witnesses

This entry-point module integrates the four foundational components of conjugate self-dual base
change from quasi-split unitary groups $U_{E/F}(n)$ to $\mathrm{Res}_{E/F} \mathrm{GL}_n$
(`UnramifiedBaseChange`, `ArchimedeanPackets`, `TwistedTraceComparison`, `GlobalBaseChange`) and
establishes the mandatory unconditional low-rank and archimedean witnesses:

1. **Complete unconditional $U_{E/F}(1)$ base change via Hilbert's Theorem 90**:
   * For any commutative group $G$ with involution $\sigma$, reuses `TauCeti.fixedSubgroup` as
     `fixedSubgroup σ`, constructs the norm-one subgroup `normOneSubgroup σ`, norm map
     `normHom σ hσ`, and Hilbert 90 map `hilbert90Map σ hσ` ($x \mapsto x \cdot \sigma(x)^{-1}$)
     with exact kernel `fixedSubgroup σ`.
   * Proves bijectivity of both **standard base change** `u1StandardBaseChangeEquiv`
     ($\chi_0 \mapsto \chi_0 \circ h_{90}$, landing bijectively on characters trivial on the fixed
     subgroup) and **Labesse $\mu$-twisted base change** `u1TwistedBaseChangeEquiv`
     ($\chi_0 \mapsto \mu \cdot (\chi_0 \circ h_{90})$, landing bijectively on characters
     restricting to the quadratic norm-trivial character $\omega_{E/F}$), verifying conjugate
     self-duality in both cases.
   * Proves unconditional Hilbert 90 surjectivity `surjective_hilbert90Map_of_field` for every
     field $E$ with nontrivial ring involution $\sigma$ (in all characteristics) and identifies
     `quasiSplitUnitaryGroup σ hσ 1 ≃* normOneSubgroup (Units.mapEquiv σ.toMulEquiv)`.
   * Instantiates concrete non-vacuous witnesses over $\mathbb{C}/\mathbb{R}$ (both standard and
     $\mu$-twisted with $\omega_{\mathbb{C}/\mathbb{R}} = \mathrm{sgn}$) and over
     $\mathbb{Q}(\sqrt{-1})/\mathbb{Q}$ via `QuadraticAlgebra ℚ (-1) 0`.
2. **Explicit archimedean discrete-series $L$-packet for $U(2, 1)$**:
   * Constructs the integer-triple Harish-Chandra parameter `u21HCParam a₁ a₂ a₃` ($a_1 > a_2 >
     a_3 \in \mathbb{Z}$) with dominant weight $(a_1 - 1, a_2, a_3 + 1)$.
   * Explicitly enumerates the three chambers of $\Pi_\varphi(U(2, 1))$ (`u21HolomorphicChamber`,
     `u21GenericChamber`, `u21AntiholomorphicChamber`), verifies pairwise distinctness, exact
     Kostant permutation signs $(+1, -1, +1)$, Euler--Poincar\'e traces, regular algebraic
     conjugate-orthogonal $\mathrm{GL}_3(\mathbb{C})$ parity sign $+1$, and explicit nonzero
     three-term twisted character matching at $(a_1, a_2, a_3) = (2, 0, -1)$ and
     $z = (1, 1 + i, i)$.
3. **Unified unitary-to-$\mathrm{GL}_n$ base-change theorem**:
   * Combines stabilized trace collapse, Labesse simple global base change with local $L$-factor
     matching and cuspidality, converse descent, and archimedean discrete-series $L$-packet
     twisted character matching with parity sign $(-1)^{n-1}$.

All results in this module are proved unconditionally from standard Lean axioms.
-/

public section

open scoped BigOperators ConjugateSelfDualBaseChange Matrix

namespace ConjugateSelfDualBaseChange

/-! ### Section 1: Complete Unconditional $U_{E/F}(1)$ Base Change via Hilbert's Theorem 90 -/

section U1BaseChange

variable {G : Type*} [CommGroup G]

/-- The fixed-point subgroup $G^\sigma = \{x \in G : \sigma(x) = x\}$ of an involution $\sigma$
on a commutative group $G$ (modeling $F^\times \le E^\times$ or
$\mathbb{A}_F^\times \le \mathbb{A}_E^\times$), reusing canonical `TauCeti.fixedSubgroup`. -/
abbrev fixedSubgroup (σ : G ≃* G) : Subgroup G :=
  TauCeti.fixedSubgroup σ.toMonoidHom

@[grind =]
theorem mem_fixedSubgroup_iff (σ : G ≃* G) {x : G} :
    x ∈ fixedSubgroup σ ↔ σ x = x :=
  TauCeti.mem_fixedSubgroup

/-- The norm-one subgroup $G^1 = \{u \in G : u \cdot \sigma(u) = 1\}$ attached to an involution
$\sigma$ on a commutative group $G$ (modeling $U_{E/F}(1)(F) = E^1$ or
$U_{E/F}(1)(\mathbb{A}_F) = \mathbb{A}_E^1$). -/
def normOneSubgroup (σ : G ≃* G) : Subgroup G where
  carrier := {u | u * σ u = 1}
  mul_mem' {a b} ha hb := by
    change (a * b) * σ (a * b) = 1
    rw [map_mul]
    calc
      a * b * (σ a * σ b) = (a * σ a) * (b * σ b) := mul_mul_mul_comm a b (σ a) (σ b)
      _ = 1 * 1 := by rw [ha, hb]
      _ = 1 := one_mul 1
  one_mem' := by
    change (1 : G) * σ 1 = 1
    rw [map_one, mul_one]
  inv_mem' {a} ha := by
    change a⁻¹ * σ a⁻¹ = 1
    rw [map_inv, ← mul_inv, ha, inv_one]

@[simp, grind =]
theorem mem_normOneSubgroup_iff (σ : G ≃* G) {u : G} :
    u ∈ normOneSubgroup σ ↔ u * σ u = 1 := (Iff.rfl)

/-- The norm homomorphism $N_{E/F} : G \to G^\sigma$, $x \mapsto x \cdot \sigma(x)$. -/
def normHom (σ : G ≃* G) (hσ : Function.Involutive σ) : G →* fixedSubgroup σ where
  toFun x := ⟨x * σ x, by
    rw [mem_fixedSubgroup_iff, map_mul, hσ x, mul_comm]⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' a b := by
    apply Subtype.ext
    change (a * b) * σ (a * b) = (a * σ a) * (b * σ b)
    rw [map_mul]
    exact mul_mul_mul_comm a b (σ a) (σ b)

@[simp, grind =]
theorem coe_normHom (σ : G ≃* G) (hσ : Function.Involutive σ) (x : G) :
    (normHom σ hσ x : G) = x * σ x := (rfl)

/-- The Hilbert 90 homomorphism $h_{90} : G \to G^1$, $x \mapsto x \cdot \sigma(x)^{-1}$. -/
def hilbert90Map (σ : G ≃* G) (hσ : Function.Involutive σ) : G →* normOneSubgroup σ where
  toFun x := ⟨x * (σ x)⁻¹, by
    rw [mem_normOneSubgroup_iff, map_mul, map_inv, hσ x]
    group⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' a b := by
    apply Subtype.ext
    change (a * b) * (σ (a * b))⁻¹ = (a * (σ a)⁻¹) * (b * (σ b)⁻¹)
    rw [map_mul, mul_inv]
    exact mul_mul_mul_comm a b (σ a)⁻¹ (σ b)⁻¹

@[simp, grind =]
theorem coe_hilbert90Map (σ : G ≃* G) (hσ : Function.Involutive σ) (x : G) :
    (hilbert90Map σ hσ x : G) = x * (σ x)⁻¹ := (rfl)

/-- The kernel of the Hilbert 90 homomorphism $x \mapsto x \cdot \sigma(x)^{-1}$ is precisely the
fixed-point subgroup $G^\sigma$. -/
theorem ker_hilbert90Map (σ : G ≃* G) (hσ : Function.Involutive σ) :
    (hilbert90Map σ hσ).ker = fixedSubgroup σ := by
  ext x
  rw [MonoidHom.mem_ker, mem_fixedSubgroup_iff, Subtype.ext_iff, coe_hilbert90Map,
    Subgroup.coe_one, mul_inv_eq_one, eq_comm]

/-- When $h_{90}$ is surjective, it induces the Hilbert 90 isomorphism
$G / G^\sigma \xrightarrow{\sim} G^1$. -/
noncomputable def hilbert90QuotEquiv (σ : G ≃* G) (hσ : Function.Involutive σ)
    (hsurj : Function.Surjective (hilbert90Map σ hσ)) :
    G ⧸ fixedSubgroup σ ≃* normOneSubgroup σ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_hilbert90Map σ hσ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (hilbert90Map σ hσ) hsurj)

@[simp, grind =]
theorem hilbert90QuotEquiv_mk (σ : G ≃* G) (hσ : Function.Involutive σ)
    (hsurj : Function.Surjective (hilbert90Map σ hσ)) (x : G) :
    hilbert90QuotEquiv σ hσ hsurj (QuotientGroup.mk x) = hilbert90Map σ hσ x := (rfl)

/-- A character $\chi : G \to A$ is **conjugate-self-dual** with respect to $\sigma$ if
$\chi(\sigma(x)) = \chi(x)^{-1}$ for all $x \in G$. -/
def IsConjugateSelfDualChar {A : Type*} [CommGroup A] (σ : G ≃* G) (χ : G →* A) : Prop :=
  ∀ x : G, χ (σ x) = (χ x)⁻¹

theorem isConjugateSelfDualChar_def {A : Type*} [CommGroup A] (σ : G ≃* G) (χ : G →* A) :
    IsConjugateSelfDualChar σ χ ↔ ∀ x : G, χ (σ x) = (χ x)⁻¹ := (Iff.rfl)

/-- A character $\chi : G \to A$ is conjugate-self-dual if and only if it is trivial on all norms
$x \cdot \sigma(x)$. -/
theorem isConjugateSelfDualChar_iff_norm_eq_one {A : Type*} [CommGroup A] (σ : G ≃* G)
    (χ : G →* A) :
    IsConjugateSelfDualChar σ χ ↔ ∀ x : G, χ (x * σ x) = 1 := by
  constructor
  · intro h x
    rw [map_mul, h x, mul_inv_cancel]
  · intro h x
    have hx := h x
    rw [map_mul] at hx
    exact eq_inv_of_mul_eq_one_right hx

/-- Every character $\chi : G \to A$ that is trivial on the fixed subgroup $G^\sigma$ is
automatically conjugate-self-dual. -/
theorem isConjugateSelfDualChar_of_restrict_fixed_eq_one {A : Type*} [CommGroup A]
    (σ : G ≃* G) (hσ : Function.Involutive σ) {χ : G →* A}
    (hfix : ∀ x ∈ fixedSubgroup σ, χ x = 1) :
    IsConjugateSelfDualChar σ χ := by
  rw [isConjugateSelfDualChar_iff_norm_eq_one]
  intro x
  exact hfix (x * σ x) (normHom σ hσ x).2

/-- **Standard $U(1)$ base change**: pulls back a character $\chi_0 : G^1 \to A$ along the
Hilbert 90 map $h_{90} : G \to G^1$, sending $x \mapsto \chi_0(x \cdot \sigma(x)^{-1})$. -/
def u1StandardBaseChange {A : Type*} [CommGroup A] (σ : G ≃* G) (hσ : Function.Involutive σ)
    (χ₀ : normOneSubgroup σ →* A) : G →* A :=
  χ₀.comp (hilbert90Map σ hσ)

@[simp, grind =]
theorem u1StandardBaseChange_apply {A : Type*} [CommGroup A] (σ : G ≃* G)
    (hσ : Function.Involutive σ) (χ₀ : normOneSubgroup σ →* A) (x : G) :
    u1StandardBaseChange σ hσ χ₀ x = χ₀ (hilbert90Map σ hσ x) := (rfl)

/-- The standard $U(1)$ base change is trivial on the fixed subgroup $G^\sigma$. -/
theorem u1StandardBaseChange_restrict_fixed {A : Type*} [CommGroup A] (σ : G ≃* G)
    (hσ : Function.Involutive σ) (χ₀ : normOneSubgroup σ →* A)
    {x : G} (hx : x ∈ fixedSubgroup σ) :
    u1StandardBaseChange σ hσ χ₀ x = 1 := by
  rw [u1StandardBaseChange_apply]
  have hker : hilbert90Map σ hσ x = 1 := by
    rw [← MonoidHom.mem_ker, ker_hilbert90Map]
    exact hx
  rw [hker, map_one]

/-- Every standard $U(1)$ base-change character is conjugate-self-dual. -/
theorem isConjugateSelfDualChar_u1StandardBaseChange {A : Type*} [CommGroup A] (σ : G ≃* G)
    (hσ : Function.Involutive σ) (χ₀ : normOneSubgroup σ →* A) :
    IsConjugateSelfDualChar σ (u1StandardBaseChange σ hσ χ₀) :=
  isConjugateSelfDualChar_of_restrict_fixed_eq_one σ hσ
    (fun _ hx ↦ u1StandardBaseChange_restrict_fixed σ hσ χ₀ hx)

/-- **Complete unconditional standard $U(1)$ base-change bijection**: whenever $h_{90} : G \to G^1$
is surjective, $\chi_0 \mapsto \chi_0 \circ h_{90}$ is a bijection between characters of $G^1$
and characters $\chi : G \to A$ satisfying $\chi|_{G^\sigma} = 1$. -/
noncomputable def u1StandardBaseChangeEquiv {A : Type*} [CommGroup A] (σ : G ≃* G)
    (hσ : Function.Involutive σ) (hsurj : Function.Surjective (hilbert90Map σ hσ)) :
    (normOneSubgroup σ →* A) ≃ { χ : G →* A // ∀ x ∈ fixedSubgroup σ, χ x = 1 } where
  toFun χ₀ := ⟨u1StandardBaseChange σ hσ χ₀,
    fun _ hx ↦ u1StandardBaseChange_restrict_fixed σ hσ χ₀ hx⟩
  invFun χ :=
    (QuotientGroup.lift (fixedSubgroup σ) χ.1 (fun x hx ↦ MonoidHom.mem_ker.mpr (χ.2 x hx))).comp
      (hilbert90QuotEquiv σ hσ hsurj).symm.toMonoidHom
  left_inv χ₀ := by
    apply MonoidHom.ext
    intro u
    obtain ⟨x, rfl⟩ := hsurj u
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← hilbert90QuotEquiv_mk σ hσ hsurj x, MulEquiv.symm_apply_apply]
    rfl
  right_inv χ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    simp only [u1StandardBaseChange_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← hilbert90QuotEquiv_mk σ hσ hsurj x, MulEquiv.symm_apply_apply]
    rfl

/-- **Labesse $\mu$-twisted $U(1)$ base change**: twists the standard base change by an auxiliary
character $\mu : G \to A$, sending $x \mapsto \mu(x) \cdot \chi_0(x \cdot \sigma(x)^{-1})$. -/
def u1TwistedBaseChange {A : Type*} [CommGroup A] (σ : G ≃* G) (hσ : Function.Involutive σ)
    (μ : G →* A) (χ₀ : normOneSubgroup σ →* A) : G →* A :=
  μ * u1StandardBaseChange σ hσ χ₀

@[simp, grind =]
theorem u1TwistedBaseChange_apply {A : Type*} [CommGroup A] (σ : G ≃* G)
    (hσ : Function.Involutive σ) (μ : G →* A) (χ₀ : normOneSubgroup σ →* A) (x : G) :
    u1TwistedBaseChange σ hσ μ χ₀ x = μ x * χ₀ (hilbert90Map σ hσ x) := (rfl)

/-- If $\mu|_{G^\sigma} = \omega$, then the Labesse $\mu$-twisted base change of every
$\chi_0 : G^1 \to A$ restricts to $\omega$ on $G^\sigma$. -/
theorem u1TwistedBaseChange_restrict_fixed {A : Type*} [CommGroup A] (σ : G ≃* G)
    (hσ : Function.Involutive σ) {μ : G →* A} {ω : fixedSubgroup σ →* A}
    (hμ : ∀ x : fixedSubgroup σ, μ x = ω x) (χ₀ : normOneSubgroup σ →* A)
    (x : fixedSubgroup σ) :
    u1TwistedBaseChange σ hσ μ χ₀ x = ω x := by
  rw [u1TwistedBaseChange_apply, hμ x]
  have h1 : χ₀ (hilbert90Map σ hσ x) = 1 :=
    u1StandardBaseChange_restrict_fixed σ hσ χ₀ x.2
  rw [h1, mul_one]

/-- If $\mu|_{G^\sigma} = \omega$ and $\omega$ vanishes on norms $N(x) = x \cdot \sigma(x)$
(the defining class-field-theory property of $\omega_{E/F}$), then every Labesse $\mu$-twisted
base-change character is conjugate-self-dual. -/
theorem isConjugateSelfDualChar_u1TwistedBaseChange {A : Type*} [CommGroup A] (σ : G ≃* G)
    (hσ : Function.Involutive σ) {μ : G →* A} {ω : fixedSubgroup σ →* A}
    (hμ : ∀ x : fixedSubgroup σ, μ x = ω x)
    (hω_norm : ∀ x : G, ω (normHom σ hσ x) = 1)
    (χ₀ : normOneSubgroup σ →* A) :
    IsConjugateSelfDualChar σ (u1TwistedBaseChange σ hσ μ χ₀) := by
  rw [isConjugateSelfDualChar_iff_norm_eq_one]
  intro x
  have hmem : x * σ x = (normHom σ hσ x : G) := rfl
  rw [hmem, u1TwistedBaseChange_restrict_fixed σ hσ hμ χ₀ (normHom σ hσ x), hω_norm x]

/-- **Complete unconditional Labesse $\mu$-twisted $U(1)$ base-change bijection**: whenever
$h_{90} : G \to G^1$ is surjective and $\mu|_{G^\sigma} = \omega$, the map
$\chi_0 \mapsto \mu \cdot (\chi_0 \circ h_{90})$ is a bijection between characters of $G^1$ and
characters $\chi : G \to A$ satisfying $\chi|_{G^\sigma} = \omega$. -/
noncomputable def u1TwistedBaseChangeEquiv {A : Type*} [CommGroup A] (σ : G ≃* G)
    (hσ : Function.Involutive σ) (hsurj : Function.Surjective (hilbert90Map σ hσ))
    (μ : G →* A) (ω : fixedSubgroup σ →* A) (hμ : ∀ x : fixedSubgroup σ, μ x = ω x) :
    (normOneSubgroup σ →* A) ≃ { χ : G →* A // ∀ x : fixedSubgroup σ, χ x = ω x } where
  toFun χ₀ := ⟨u1TwistedBaseChange σ hσ μ χ₀,
    u1TwistedBaseChange_restrict_fixed σ hσ hμ χ₀⟩
  invFun χ :=
    (u1StandardBaseChangeEquiv σ hσ hsurj).symm
      ⟨μ⁻¹ * χ.1, fun x hx ↦ by
        simp only [MonoidHom.mul_apply, MonoidHom.inv_apply]
        have h1 : μ x = ω ⟨x, hx⟩ := hμ ⟨x, hx⟩
        have h2 : χ.1 x = ω ⟨x, hx⟩ := χ.2 ⟨x, hx⟩
        rw [h1, h2, inv_mul_cancel]⟩
  left_inv χ₀ := by
    have hEq :
        (⟨μ⁻¹ * u1TwistedBaseChange σ hσ μ χ₀, by
          intro x hx
          simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, u1TwistedBaseChange_apply]
          have h1 : χ₀ (hilbert90Map σ hσ x) = 1 :=
            u1StandardBaseChange_restrict_fixed σ hσ χ₀ hx
          rw [h1, mul_one, inv_mul_cancel]⟩ :
            { χ : G →* A // ∀ x ∈ fixedSubgroup σ, χ x = 1 }) =
          u1StandardBaseChangeEquiv σ hσ hsurj χ₀ := by
      apply Subtype.ext
      apply MonoidHom.ext
      intro x
      change (μ x)⁻¹ * (μ x * χ₀ (hilbert90Map σ hσ x)) = χ₀ (hilbert90Map σ hσ x)
      group
    exact (congrArg (u1StandardBaseChangeEquiv σ hσ hsurj).symm hEq).trans
      ((u1StandardBaseChangeEquiv σ hσ hsurj).symm_apply_apply χ₀)
  right_inv χ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    have hstd := congrArg (fun f : { χ : G →* A // ∀ x ∈ fixedSubgroup σ, χ x = 1 } ↦ f.1 x)
      ((u1StandardBaseChangeEquiv σ hσ hsurj).apply_symm_apply
        ⟨μ⁻¹ * χ.1, fun y hy ↦ by
          simp only [MonoidHom.mul_apply, MonoidHom.inv_apply]
          rw [hμ ⟨y, hy⟩, χ.2 ⟨y, hy⟩, inv_mul_cancel]⟩)
    change μ x * ((u1StandardBaseChangeEquiv σ hσ hsurj
      ((u1StandardBaseChangeEquiv σ hσ hsurj).symm _)).1 x) = χ.1 x
    rw [hstd]
    change μ x * ((μ x)⁻¹ * χ.1 x) = χ.1 x
    group

/-- For any commutative ring $E$ with involution $\sigma$, the rank-$1$ quasi-split unitary group
`quasiSplitUnitaryGroup σ hσ 1` is canonically isomorphic to the norm-one subgroup
`normOneSubgroup (Units.mapEquiv σ.toMulEquiv)` inside $E^\times$. -/
def quasiSplitUnitaryGroupOneEquivNormOne {E : Type*} [CommRing E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) :
    quasiSplitUnitaryGroup σ hσ 1 ≃* normOneSubgroup (Units.mapEquiv σ.toMulEquiv) where
  toFun g :=
    ⟨{ val := (g.1 : Matrix (Fin 1) (Fin 1) E) 0 0
       inv := ((g.1⁻¹ : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) 0 0
       val_inv := by
         have h := congrFun (congrFun g.1.val_inv 0) 0
         rw [Matrix.mul_apply, Fin.sum_univ_one] at h
         exact h
       inv_val := by
         have h := congrFun (congrFun g.1.inv_val 0) 0
         rw [Matrix.mul_apply, Fin.sum_univ_one] at h
         exact h },
      by
        rw [mem_normOneSubgroup_iff]
        apply Units.ext
        have hform := (mem_quasiSplitUnitaryGroup_iff_form (σ := σ) (hσ := hσ) (n := 1)).mp g.2
        have h00 := congrFun (congrFun hform 0) 0
        rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.transpose_apply, Matrix.map_apply, antiDiagAltMatrix_apply] at h00
        simp only [Fin.val_zero, Nat.zero_add, ↓reduceIte, pow_zero, mul_one] at h00
        exact (mul_comm _ _).trans h00⟩
  invFun u :=
    ⟨{ val := Matrix.of fun _ _ ↦ (u.1 : E)
       inv := Matrix.of fun _ _ ↦ ((u.1⁻¹ : Eˣ) : E)
       val_inv := by
         ext i j
         fin_cases i; fin_cases j
         rw [Matrix.mul_apply, Fin.sum_univ_one]
         exact u.1.val_inv
       inv_val := by
         ext i j
         fin_cases i; fin_cases j
         rw [Matrix.mul_apply, Fin.sum_univ_one]
         exact u.1.inv_val },
      by
        rw [mem_quasiSplitUnitaryGroup_iff_form]
        ext i j
        fin_cases i; fin_cases j
        have hu : (u.1 : E) * σ (u.1 : E) = 1 := congrArg Units.val u.2
        rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one,
          Matrix.transpose_apply, Matrix.map_apply]
        simp only [antiDiagAltMatrix_apply, Fin.val_zero, Nat.zero_add, ↓reduceIte, pow_zero,
          mul_one, Matrix.of_apply]
        exact (mul_comm _ _).trans hu⟩
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i; fin_cases j
    rfl
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    rfl
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    apply Units.ext
    change ((g₁.1 * g₂.1 : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) 0 0 =
      (g₁.1 : Matrix (Fin 1) (Fin 1) E) 0 0 * (g₂.1 : Matrix (Fin 1) (Fin 1) E) 0 0
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]

/-- **Hilbert's Theorem 90 for quadratic field extensions (all characteristics)**: for every field
$E$ equipped with a nontrivial involutive automorphism $\sigma : E \simeq+* E$, the Hilbert 90
homomorphism $x \mapsto x \cdot \sigma(x)^{-1}$ maps $E^\times$ surjectively onto $E^1$. -/
theorem surjective_hilbert90Map_of_field {E : Type*} [Field E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (hne : ∃ y : E, σ y ≠ y) :
    Function.Surjective
      (hilbert90Map (Units.mapEquiv σ.toMulEquiv) (fun x ↦ Units.ext (hσ (x : E)))) := by
  let hσU : Function.Involutive (Units.mapEquiv σ.toMulEquiv) :=
    fun x ↦ Units.ext (hσ (x : E))
  intro ⟨u, hu⟩
  have hu_mul : (u : E) * σ (u : E) = 1 := congrArg Units.val hu
  have hσu : σ (u : E) = (u : E)⁻¹ := eq_inv_of_mul_eq_one_right hu_mul
  by_cases h1 : (1 : E) + (u : E) = 0
  · obtain ⟨y, hy⟩ := hne
    have hne0 : y - σ y ≠ 0 := sub_ne_zero.mpr hy.symm
    let x : Eˣ := Units.mk0 (y - σ y) hne0
    refine ⟨x, ?_⟩
    apply Subtype.ext
    apply Units.ext
    have hu_neg : (u : E) = -1 := eq_neg_of_add_eq_zero_right h1
    have hlhs : ((hilbert90Map (Units.mapEquiv σ.toMulEquiv) hσU x : Eˣ) : E) =
        (y - σ y) * (σ (y - σ y))⁻¹ := by
      rw [coe_hilbert90Map, Units.val_mul, Units.val_inv_eq_inv_val]
      rfl
    rw [hlhs, map_sub, hσ y, hu_neg]
    have hsub : σ y - y = -(y - σ y) := by ring
    rw [hsub, inv_neg, mul_neg, mul_inv_cancel₀ hne0]
  · let x : Eˣ := Units.mk0 (1 + (u : E)) h1
    refine ⟨x, ?_⟩
    apply Subtype.ext
    apply Units.ext
    have hlhs : ((hilbert90Map (Units.mapEquiv σ.toMulEquiv) hσU x : Eˣ) : E) =
        (1 + (u : E)) * (σ (1 + (u : E)))⁻¹ := by
      rw [coe_hilbert90Map, Units.val_mul, Units.val_inv_eq_inv_val]
      rfl
    rw [hlhs, map_add, map_one, hσu]
    have hden : (1 : E) + (u : E)⁻¹ ≠ 0 := by
      intro h0
      have hmul : (u : E) * (1 + (u : E)⁻¹) = 0 := by rw [h0, mul_zero]
      rw [mul_add, mul_one, mul_inv_cancel₀ u.ne_zero, add_comm] at hmul
      exact h1 hmul
    rw [mul_inv_eq_iff_eq_mul₀ hden, mul_add, mul_one, mul_inv_cancel₀ u.ne_zero, add_comm]

/-- Complete Hilbert 90 isomorphism $E^\times / F^\times \xrightarrow{\sim} U_{E/F}(1)(F)$ for any
field $E$ with nontrivial involution $\sigma$. -/
noncomputable def fieldUnitsQuotEquivQuasiSplitU1 {E : Type*} [Field E] (σ : E ≃+* E)
    (hσ : Function.Involutive σ) (hne : ∃ y : E, σ y ≠ y) :
    Eˣ ⧸ fixedSubgroup (Units.mapEquiv σ.toMulEquiv) ≃* quasiSplitUnitaryGroup σ hσ 1 :=
  (hilbert90QuotEquiv (Units.mapEquiv σ.toMulEquiv) (fun x ↦ Units.ext (hσ (x : E)))
    (surjective_hilbert90Map_of_field σ hσ hne)).trans
    (quasiSplitUnitaryGroupOneEquivNormOne σ hσ).symm

/-- Complete unconditional standard $U_{E/F}(1)$ base-change bijection for any field $E$ with
nontrivial involution $\sigma$: characters of `quasiSplitUnitaryGroup σ hσ 1` correspond
bijectively to characters $\chi : E^\times \to A$ trivial on $F^\times$. -/
noncomputable def u1FieldStandardBaseChangeEquiv {E A : Type*} [Field E] [CommGroup A]
    (σ : E ≃+* E) (hσ : Function.Involutive σ) (hne : ∃ y : E, σ y ≠ y) :
    (quasiSplitUnitaryGroup σ hσ 1 →* A) ≃
      { χ : Eˣ →* A // ∀ x ∈ fixedSubgroup (Units.mapEquiv σ.toMulEquiv), χ x = 1 } :=
  (Equiv.ofBijective
      (fun χ₀ : quasiSplitUnitaryGroup σ hσ 1 →* A ↦
        χ₀.comp (quasiSplitUnitaryGroupOneEquivNormOne σ hσ).symm.toMonoidHom)
      ⟨fun χ₁ χ₂ h ↦ by
          apply MonoidHom.ext; intro g
          have hg := DFunLike.congr_fun h (quasiSplitUnitaryGroupOneEquivNormOne σ hσ g)
          simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulEquiv.symm_apply_apply] using hg,
        fun ψ ↦ ⟨ψ.comp (quasiSplitUnitaryGroupOneEquivNormOne σ hσ).toMonoidHom, by
          apply MonoidHom.ext; intro u
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulEquiv.apply_symm_apply]⟩⟩).trans
    (u1StandardBaseChangeEquiv (Units.mapEquiv σ.toMulEquiv) (fun x ↦ Units.ext (hσ (x : E)))
      (surjective_hilbert90Map_of_field σ hσ hne))

/-- Complete unconditional Labesse $\mu$-twisted $U_{E/F}(1)$ base-change bijection for any field
$E$ with nontrivial involution $\sigma$: characters of `quasiSplitUnitaryGroup σ hσ 1` correspond
bijectively to characters $\chi : E^\times \to A$ restricting to $\omega$ on $F^\times$. -/
noncomputable def u1FieldTwistedBaseChangeEquiv {E A : Type*} [Field E] [CommGroup A]
    (σ : E ≃+* E) (hσ : Function.Involutive σ) (hne : ∃ y : E, σ y ≠ y)
    (μ : Eˣ →* A) (ω : fixedSubgroup (Units.mapEquiv σ.toMulEquiv) →* A)
    (hμ : ∀ x : fixedSubgroup (Units.mapEquiv σ.toMulEquiv), μ x = ω x) :
    (quasiSplitUnitaryGroup σ hσ 1 →* A) ≃
      { χ : Eˣ →* A // ∀ x : fixedSubgroup (Units.mapEquiv σ.toMulEquiv), χ x = ω x } :=
  (Equiv.ofBijective
      (fun χ₀ : quasiSplitUnitaryGroup σ hσ 1 →* A ↦
        χ₀.comp (quasiSplitUnitaryGroupOneEquivNormOne σ hσ).symm.toMonoidHom)
      ⟨fun χ₁ χ₂ h ↦ by
          apply MonoidHom.ext; intro g
          have hg := DFunLike.congr_fun h (quasiSplitUnitaryGroupOneEquivNormOne σ hσ g)
          simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulEquiv.symm_apply_apply] using hg,
        fun ψ ↦ ⟨ψ.comp (quasiSplitUnitaryGroupOneEquivNormOne σ hσ).toMonoidHom, by
          apply MonoidHom.ext; intro u
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulEquiv.apply_symm_apply]⟩⟩).trans
    (u1TwistedBaseChangeEquiv (Units.mapEquiv σ.toMulEquiv) (fun x ↦ Units.ext (hσ (x : E)))
      (surjective_hilbert90Map_of_field σ hσ hne) μ ω hμ)

/-! #### Concrete $U_{E/F}(1)$ witnesses over $\mathbb{C}/\mathbb{R}$ and
$\mathbb{Q}(i)/\mathbb{Q}$ -/

/-- Complex conjugation as a ring equivalence $\mathbb{C} \simeq+* \mathbb{C}$. -/
def complexConjRingEquiv : ℂ ≃+* ℂ :=
  { starRingEnd ℂ with
    invFun := starRingEnd ℂ
    left_inv := Complex.conj_conj
    right_inv := Complex.conj_conj }

@[simp, grind =]
theorem complexConjRingEquiv_apply (z : ℂ) :
    complexConjRingEquiv z = starRingEnd ℂ z := (rfl)

/-- Complex conjugation as an involutive group automorphism of $\mathbb{C}^\times$. -/
def complexConjUnits : ℂˣ ≃* ℂˣ :=
  Units.mapEquiv complexConjRingEquiv.toMulEquiv

theorem complexConjUnits_involutive : Function.Involutive complexConjUnits := fun z ↦
  Units.ext (Complex.conj_conj (z : ℂ))

@[simp, grind =]
theorem complexConjUnits_val (z : ℂˣ) :
    (complexConjUnits z : ℂ) = starRingEnd ℂ (z : ℂ) := (rfl)

/-- The quadratic sign character $\omega_{\mathbb{C}/\mathbb{R}} : \mathbb{R}^\times \to
\mathbb{C}^\times$ on the fixed subgroup of complex conjugation, sending $r \mapsto r / |r| \in
\{\pm 1\}$. -/
noncomputable def complexQuadSignChar :
    fixedSubgroup complexConjUnits →* ℂˣ :=
  complexPhaseHom.comp (fixedSubgroup complexConjUnits).subtype

@[simp, grind =]
theorem complexQuadSignChar_val (r : fixedSubgroup complexConjUnits) :
    (complexQuadSignChar r : ℂ) = ((r : ℂˣ) : ℂ) / (‖((r : ℂˣ) : ℂ)‖ : ℂ) := by
  rw [complexQuadSignChar, MonoidHom.comp_apply, Subgroup.coe_subtype, complexPhaseHom_val]

/-- **Instantiated witness 1a ($U_{\mathbb{C}/\mathbb{R}}(1)$ standard and $\mu$-twisted base
change)**: on $\mathbb{C}/\mathbb{R}$, Hilbert's Theorem 90 gives the surjective norm map
$z \mapsto z/\bar z$, standard base change of $\chi_0(u) = u$ yields a nontrivial
conjugate-self-dual character trivial on $\mathbb{R}^\times$ (with value $i \ne 1$ at $1 + i$),
and Labesse $\mu$-twisted base change with $\mu(z) = z/|z|$ yields a conjugate-self-dual character
restricting to $\omega_{\mathbb{C}/\mathbb{R}}$ on $\mathbb{R}^\times$ (taking $-1$ at $-1$ and
vanishing on positive real norms $z \bar z$). -/
theorem u1BaseChange_complex_witness :
    let χ₀ : normOneSubgroup complexConjUnits →* ℂˣ := (normOneSubgroup complexConjUnits).subtype
    let χStd := u1StandardBaseChange complexConjUnits complexConjUnits_involutive χ₀
    let χTw := u1TwistedBaseChange complexConjUnits complexConjUnits_involutive
      complexPhaseHom χ₀
    let z₁ : ℂˣ := Units.mk0 (1 + Complex.I) (by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre)
    Function.Surjective (hilbert90Map complexConjUnits complexConjUnits_involutive) ∧
      (∀ z : ℂˣ, (hilbert90Map complexConjUnits complexConjUnits_involutive z : ℂˣ) =
        complexNormMap z) ∧
      (∀ r ∈ fixedSubgroup complexConjUnits, χStd r = 1) ∧
      IsConjugateSelfDualChar complexConjUnits χStd ∧
      ((χStd z₁ : ℂ) = Complex.I ∧ (χStd z₁ : ℂ) ≠ 1) ∧
      (∀ z : ℂˣ, complexQuadSignChar (normHom complexConjUnits complexConjUnits_involutive z) =
        1) ∧
      (∀ r : fixedSubgroup complexConjUnits, χTw r = complexQuadSignChar r) ∧
      IsConjugateSelfDualChar complexConjUnits χTw ∧
      ((χTw (-1 : ℂˣ) : ℂ) = -1) := by
  have hsurj :
      Function.Surjective (hilbert90Map complexConjUnits complexConjUnits_involutive) :=
    surjective_hilbert90Map_of_field complexConjRingEquiv Complex.conj_conj
      ⟨Complex.I, by
        rw [complexConjRingEquiv_apply, Complex.conj_I]
        intro h
        have him := congrArg Complex.im h
        norm_num at him⟩
  have hnorm_eq : ∀ z : ℂˣ,
      (hilbert90Map complexConjUnits complexConjUnits_involutive z : ℂˣ) = complexNormMap z := by
    intro z
    apply Units.ext
    rw [coe_hilbert90Map, Units.val_mul, Units.val_inv_eq_inv_val, complexConjUnits_val,
      complexNormMap_val, div_eq_mul_inv]
  have hω_norm : ∀ z : ℂˣ,
      complexQuadSignChar (normHom complexConjUnits complexConjUnits_involutive z) = 1 := by
    intro z
    apply Units.ext
    rw [complexQuadSignChar_val, coe_normHom, Units.val_mul, complexConjUnits_val, Units.val_one]
    have hmul : (z : ℂ) * starRingEnd ℂ (z : ℂ) = (‖(z : ℂ)‖ ^ 2 : ℝ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hnorm : ‖(z : ℂ) * starRingEnd ℂ (z : ℂ)‖ = ‖(z : ℂ)‖ ^ 2 := by
      rw [norm_mul, Complex.norm_conj, sq]
    have hpos : (‖(z : ℂ)‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr z.ne_zero)
    rw [hnorm, hmul, div_self (Complex.ofReal_ne_zero.mpr hpos)]
  let χ₀ : normOneSubgroup complexConjUnits →* ℂˣ := (normOneSubgroup complexConjUnits).subtype
  let χStd := u1StandardBaseChange complexConjUnits complexConjUnits_involutive χ₀
  let χTw := u1TwistedBaseChange complexConjUnits complexConjUnits_involutive complexPhaseHom χ₀
  let z₁ : ℂˣ := Units.mk0 (1 + Complex.I) (by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre)
  refine ⟨hsurj, hnorm_eq,
    fun r hr ↦ u1StandardBaseChange_restrict_fixed complexConjUnits complexConjUnits_involutive
      χ₀ hr,
    isConjugateSelfDualChar_u1StandardBaseChange complexConjUnits complexConjUnits_involutive χ₀,
    ?_, hω_norm,
    u1TwistedBaseChange_restrict_fixed complexConjUnits complexConjUnits_involutive
      (fun _ ↦ rfl) χ₀,
    isConjugateSelfDualChar_u1TwistedBaseChange complexConjUnits complexConjUnits_involutive
      (fun _ ↦ rfl) hω_norm χ₀,
    ?_⟩
  · have hval : (χStd z₁ : ℂ) = Complex.I := by
      have hz1 : (χStd z₁ : ℂ) = (1 + Complex.I) * (1 - Complex.I)⁻¹ := by
        simp only [χStd, χ₀, u1StandardBaseChange_apply, Subgroup.coe_subtype, coe_hilbert90Map,
          Units.val_mul, Units.val_inv_eq_inv_val, complexConjUnits_val, z₁, Units.val_mk0,
          map_add, map_one, Complex.conj_I, sub_eq_add_neg]
      rw [hz1]
      have hden : (1 - Complex.I : ℂ) ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        norm_num at hre
      rw [mul_inv_eq_iff_eq_mul₀ hden]
      ring_nf
      rw [Complex.I_sq]
      ring
    refine ⟨hval, ?_⟩
    rw [hval]
    intro hI
    have him := congrArg Complex.im hI
    norm_num at him
  · have hm1 : (-1 : ℂˣ) ∈ fixedSubgroup complexConjUnits := by
      rw [mem_fixedSubgroup_iff]
      apply Units.ext
      rw [complexConjUnits_val, Units.val_neg, Units.val_one, map_neg, map_one]
    have h1 : χTw (-1 : ℂˣ) = complexQuadSignChar ⟨-1, hm1⟩ :=
      u1TwistedBaseChange_restrict_fixed complexConjUnits complexConjUnits_involutive
        (fun _ ↦ rfl) χ₀ ⟨-1, hm1⟩
    rw [h1, complexQuadSignChar_val]
    simp

/-- **Instantiated witness 1b ($U_{\mathbb{Q}(\sqrt{-1})/\mathbb{Q}}(1)$ via
`QuadraticAlgebra ℚ (-1) 0`)**: constructs the explicit unit $z = 2 + i \in \mathbb{Q}(i)^\times$,
verifies `hilbert90Map` sends $z$ to $z \cdot (\bar{z})^{-1} = \frac{3}{5} + \frac{4}{5} i \ne 1$,
and shows `u1StandardBaseChange` yields a nontrivial conjugate-self-dual character trivial on
$\mathbb{Q}^\times$. -/
theorem u1BaseChange_gaussianRat_witness :
    let σ : QuadraticAlgebra ℚ (-1) 0 ≃+* QuadraticAlgebra ℚ (-1) 0 :=
      (QuadraticAlgebra.starAlgEquiv (R := ℚ) (a := -1) (b := 0)).toRingEquiv
    let hσ : Function.Involutive σ := fun x ↦ by
      change star (star x) = x
      exact star_star x
    let σU : (QuadraticAlgebra ℚ (-1) 0)ˣ ≃* (QuadraticAlgebra ℚ (-1) 0)ˣ :=
      Units.mapEquiv σ.toMulEquiv
    let hσU : Function.Involutive σU := fun u ↦ Units.ext (hσ (u : QuadraticAlgebra ℚ (-1) 0))
    let χStd : (QuadraticAlgebra ℚ (-1) 0)ˣ →* (QuadraticAlgebra ℚ (-1) 0)ˣ :=
      u1StandardBaseChange σU hσU (normOneSubgroup σU).subtype
    ∃ z : (QuadraticAlgebra ℚ (-1) 0)ˣ,
      (z : QuadraticAlgebra ℚ (-1) 0) = ⟨2, 1⟩ ∧
      ((hilbert90Map σU hσU z : (QuadraticAlgebra ℚ (-1) 0)ˣ) : QuadraticAlgebra ℚ (-1) 0) =
        (z : QuadraticAlgebra ℚ (-1) 0) * ((σU z)⁻¹ : (QuadraticAlgebra ℚ (-1) 0)ˣ) ∧
      (χStd z : QuadraticAlgebra ℚ (-1) 0) = ⟨(3 : ℚ) / 5, (4 : ℚ) / 5⟩ ∧
      χStd z ≠ 1 ∧
      IsConjugateSelfDualChar σU χStd ∧
      (∀ x ∈ fixedSubgroup σU, χStd x = 1) := by
  let σ : QuadraticAlgebra ℚ (-1) 0 ≃+* QuadraticAlgebra ℚ (-1) 0 :=
    (QuadraticAlgebra.starAlgEquiv (R := ℚ) (a := -1) (b := 0)).toRingEquiv
  let hσ : Function.Involutive σ := fun x ↦ by
    change star (star x) = x
    exact star_star x
  let σU : (QuadraticAlgebra ℚ (-1) 0)ˣ ≃* (QuadraticAlgebra ℚ (-1) 0)ˣ :=
    Units.mapEquiv σ.toMulEquiv
  let hσU : Function.Involutive σU := fun u ↦ Units.ext (hσ (u : QuadraticAlgebra ℚ (-1) 0))
  let χStd : (QuadraticAlgebra ℚ (-1) 0)ˣ →* (QuadraticAlgebra ℚ (-1) 0)ˣ :=
    u1StandardBaseChange σU hσU (normOneSubgroup σU).subtype
  let z : (QuadraticAlgebra ℚ (-1) 0)ˣ :=
    { val := ⟨2, 1⟩
      inv := ⟨(2 : ℚ) / 5, -(1 : ℚ) / 5⟩
      val_inv := by
        ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> norm_num
      inv_val := by
        ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> norm_num }
  have hval : (χStd z : QuadraticAlgebra ℚ (-1) 0) = ⟨(3 : ℚ) / 5, (4 : ℚ) / 5⟩ := by
    have hσz_inv : (((σU z)⁻¹ : (QuadraticAlgebra ℚ (-1) 0)ˣ) : QuadraticAlgebra ℚ (-1) 0) =
        ⟨(2 : ℚ) / 5, (1 : ℚ) / 5⟩ := by
      rw [← map_inv σU]
      change star (z.inv : QuadraticAlgebra ℚ (-1) 0) = ⟨(2 : ℚ) / 5, (1 : ℚ) / 5⟩
      ext <;> simp [z]; norm_num
    change ((z * (σU z)⁻¹ : (QuadraticAlgebra ℚ (-1) 0)ˣ) : QuadraticAlgebra ℚ (-1) 0) =
      ⟨(3 : ℚ) / 5, (4 : ℚ) / 5⟩
    rw [Units.val_mul, hσz_inv]
    ext <;> simp [z] <;> norm_num
  refine ⟨z, rfl, ?_, hval, ?_,
    isConjugateSelfDualChar_u1StandardBaseChange σU hσU (normOneSubgroup σU).subtype,
    fun x hx ↦ u1StandardBaseChange_restrict_fixed σU hσU (normOneSubgroup σU).subtype hx⟩
  · rfl
  · intro h1
    have hval1 : ((1 : (QuadraticAlgebra ℚ (-1) 0)ˣ) : QuadraticAlgebra ℚ (-1) 0) =
        ⟨(3 : ℚ) / 5, (4 : ℚ) / 5⟩ := by
      rw [← h1]
      exact hval
    have hre : (1 : ℚ) = (3 : ℚ) / 5 := congrArg (fun w : QuadraticAlgebra ℚ (-1) 0 ↦ w.re) hval1
    norm_num at hre

end U1BaseChange

/-! ### Section 2: Explicit Archimedean Discrete-Series $L$-Packet for $U(2, 1)$ -/

section U21DiscreteSeriesPacket

/-- Explicit regular Harish-Chandra parameter for $U(2, 1)$ attached to any strictly decreasing
integer triple $a_1 > a_2 > a_3$ in $\mathbb{Z}^3$ (since $(n - 1)/2 = 1 \in \mathbb{Z}$ for
$n = 3$). -/
def u21HCParam (a₁ a₂ a₃ : ℤ) (h12 : a₂ < a₁) (h23 : a₃ < a₂) : ArchimedeanHCParam 3 where
  toRat := ![(a₁ : ℚ), (a₂ : ℚ), (a₃ : ℚ)]
  strictAnti := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · change (a₂ : ℚ) < (a₁ : ℚ); exact_mod_cast h12
    · change (a₃ : ℚ) < (a₁ : ℚ); exact_mod_cast h23.trans h12
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
    · change (a₃ : ℚ) < (a₂ : ℚ); exact_mod_cast h23
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (lt_irrefl _)
  halfIntParity i := by
    fin_cases i
    · exact ⟨a₁ - 1, by push_cast; ring⟩
    · exact ⟨a₂ - 1, by push_cast; ring⟩
    · exact ⟨a₃ - 1, by push_cast; ring⟩

@[simp, grind =]
theorem u21HCParam_toRat (a₁ a₂ a₃ : ℤ) (h12 : a₂ < a₁) (h23 : a₃ < a₂) :
    (u21HCParam a₁ a₂ a₃ h12 h23).toRat = ![(a₁ : ℚ), (a₂ : ℚ), (a₃ : ℚ)] := (rfl)

theorem u21HCParam_shiftedInt (a₁ a₂ a₃ : ℤ) (h12 : a₂ < a₁) (h23 : a₃ < a₂) :
    (u21HCParam a₁ a₂ a₃ h12 h23).shiftedInt = ![a₁ + 1, a₂ + 1, a₃ + 1] := by
  ext i
  fin_cases i
  · have hcast := (u21HCParam a₁ a₂ a₃ h12 h23).shiftedInt_cast 0
    have hq : (((u21HCParam a₁ a₂ a₃ h12 h23).shiftedInt 0 : ℤ) : ℚ) = ((a₁ + 1 : ℤ) : ℚ) := by
      rw [hcast, u21HCParam_toRat]
      push_cast
      linarith
    exact_mod_cast hq
  · have hcast := (u21HCParam a₁ a₂ a₃ h12 h23).shiftedInt_cast 1
    have hq : (((u21HCParam a₁ a₂ a₃ h12 h23).shiftedInt 1 : ℤ) : ℚ) = ((a₂ + 1 : ℤ) : ℚ) := by
      rw [hcast, u21HCParam_toRat]
      push_cast
      linarith
    exact_mod_cast hq
  · have hcast := (u21HCParam a₁ a₂ a₃ h12 h23).shiftedInt_cast 2
    have hq : (((u21HCParam a₁ a₂ a₃ h12 h23).shiftedInt 2 : ℤ) : ℚ) = ((a₃ + 1 : ℤ) : ℚ) := by
      rw [hcast, u21HCParam_toRat]
      push_cast
      linarith
    exact_mod_cast hq

theorem u21HCParam_toDominantWeight (a₁ a₂ a₃ : ℤ) (h12 : a₂ < a₁) (h23 : a₃ < a₂) :
    (u21HCParam a₁ a₂ a₃ h12 h23).toDominantWeight.1 = ![a₁ - 1, a₂, a₃ + 1] := by
  ext i
  have hs := u21HCParam_shiftedInt a₁ a₂ a₃ h12 h23
  fin_cases i
  · have hadd := (u21HCParam a₁ a₂ a₃ h12 h23).toDominantWeight_add_glRho 0
    have hsi : (u21HCParam a₁ a₂ a₃ h12 h23).shiftedInt 0 = a₁ + 1 := congrFun hs 0
    rw [hsi, TauCeti.glRho_apply] at hadd
    change (u21HCParam a₁ a₂ a₃ h12 h23).toDominantWeight.1 0 = a₁ - 1
    omega
  · have hadd := (u21HCParam a₁ a₂ a₃ h12 h23).toDominantWeight_add_glRho 1
    have hsi : (u21HCParam a₁ a₂ a₃ h12 h23).shiftedInt 1 = a₂ + 1 := congrFun hs 1
    rw [hsi, TauCeti.glRho_apply] at hadd
    change (u21HCParam a₁ a₂ a₃ h12 h23).toDominantWeight.1 1 = a₂
    omega
  · have hadd := (u21HCParam a₁ a₂ a₃ h12 h23).toDominantWeight_add_glRho 2
    have hsi : (u21HCParam a₁ a₂ a₃ h12 h23).shiftedInt 2 = a₃ + 1 := congrFun hs 2
    rw [hsi, TauCeti.glRho_apply] at hadd
    change (u21HCParam a₁ a₂ a₃ h12 h23).toDominantWeight.1 2 = a₃ + 1
    omega

/-- The holomorphic discrete-series chamber $\{0, 1\} \subseteq \mathrm{Fin}\,3$ for $U(2, 1)$. -/
def u21HolomorphicChamber : DiscreteSeriesChamber 2 1 :=
  ⟨{(0 : Fin 3), 1}, by decide⟩

/-- The generic (middle) discrete-series chamber $\{0, 2\} \subseteq \mathrm{Fin}\,3$ for
$U(2, 1)$. -/
def u21GenericChamber : DiscreteSeriesChamber 2 1 :=
  ⟨{(0 : Fin 3), 2}, by decide⟩

/-- The antiholomorphic discrete-series chamber $\{1, 2\} \subseteq \mathrm{Fin}\,3$ for
$U(2, 1)$. -/
def u21AntiholomorphicChamber : DiscreteSeriesChamber 2 1 :=
  ⟨{(1 : Fin 3), 2}, by decide⟩

theorem u21Chambers_pairwise_ne :
    u21HolomorphicChamber ≠ u21GenericChamber ∧
      u21HolomorphicChamber ≠ u21AntiholomorphicChamber ∧
      u21GenericChamber ≠ u21AntiholomorphicChamber := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> exact absurd (congrArg Subtype.val h) (by decide)

/-- The discrete-series $L$-packet $\Pi_\varphi(U(2, 1))$ has cardinality $3$ and consists
precisely of the holomorphic, generic middle, and antiholomorphic chambers. -/
theorem u21Chambers_univ :
    (Finset.univ : Finset (DiscreteSeriesChamber 2 1)) =
      {u21HolomorphicChamber, u21GenericChamber, u21AntiholomorphicChamber} := by
  ext S
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have h0 : (0 : Fin 3) ∈ S.1 ∨ (0 : Fin 3) ∉ S.1 := em _
  have h1 : (1 : Fin 3) ∈ S.1 ∨ (1 : Fin 3) ∉ S.1 := em _
  have h2 : (2 : Fin 3) ∈ S.1 ∨ (2 : Fin 3) ∉ S.1 := em _
  have hcard : S.1.card = 2 := S.2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · have hEq : S.1 = {(0 : Fin 3), 1, 2} := by
      ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hEq] at hcard; exact absurd hcard (by decide)
  · left; apply Subtype.ext; ext x; fin_cases x <;> simp [u21HolomorphicChamber, h0, h1, h2]
  · right; left; apply Subtype.ext; ext x; fin_cases x <;> simp [u21GenericChamber, h0, h1, h2]
  · have hEq : S.1 = {(0 : Fin 3)} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hEq] at hcard; exact absurd hcard (by decide)
  · right; right; apply Subtype.ext; ext x
    fin_cases x <;> simp [u21AntiholomorphicChamber, h0, h1, h2]
  · have hEq : S.1 = {(1 : Fin 3)} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hEq] at hcard; exact absurd hcard (by decide)
  · have hEq : S.1 = {(2 : Fin 3)} := by ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hEq] at hcard; exact absurd hcard (by decide)
  · have hEq : S.1 = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2]
    rw [hEq] at hcard; exact absurd hcard (by decide)

theorem card_u21_packet : Fintype.card (DiscreteSeriesChamber 2 1) = 3 := by
  rw [card_discreteSeriesChamber]
  decide

private lemma orderIsoOfFin_apply_zero_one {S : Finset (Fin 3)} (hS : S.card = 2)
    {a b : Fin 3} (hab : a < b) (hEq : S = {a, b}) :
    (S.orderIsoOfFin hS 0).1 = a ∧ (S.orderIsoOfFin hS 1).1 = b := by
  have hlt : (S.orderIsoOfFin hS 0).1 < (S.orderIsoOfFin hS 1).1 :=
    (S.orderIsoOfFin hS).strictMono (by decide : (0 : Fin 2) < 1)
  have hm0 : (S.orderIsoOfFin hS 0).1 ∈ ({a, b} : Finset (Fin 3)) :=
    hEq ▸ (S.orderIsoOfFin hS 0).2
  have hm1 : (S.orderIsoOfFin hS 1).1 ∈ ({a, b} : Finset (Fin 3)) :=
    hEq ▸ (S.orderIsoOfFin hS 1).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1
  · rw [h0, h1] at hlt; exact absurd hlt (lt_irrefl _)
  · exact ⟨h0, h1⟩
  · rw [h0, h1] at hlt; exact absurd hlt (not_lt.mpr hab.le)
  · rw [h0, h1] at hlt; exact absurd hlt (lt_irrefl _)

private lemma orderIsoOfFin_singleton {S : Finset (Fin 3)} (hS : S.card = 1)
    {c : Fin 3} (hEq : S = {c}) :
    (S.orderIsoOfFin hS 0).1 = c := by
  have hm : (S.orderIsoOfFin hS 0).1 ∈ ({c} : Finset (Fin 3)) :=
    hEq ▸ (S.orderIsoOfFin hS 0).2
  exact Finset.mem_singleton.mp hm

/-- Exact Kostant coset representatives for the three chambers of $U(2, 1)$:
$w_{\mathrm{hol}} = \mathrm{id}$, $w_{\mathrm{gen}} = (1\;2)$, and
$w_{\mathrm{anti}} = (0\;1\;2)$, with signs $+1$, $-1$, and $+1$. -/
theorem u21_kostantPerm_signs :
    kostantPerm u21HolomorphicChamber = 1 ∧
      kostantPerm u21GenericChamber = Equiv.swap (1 : Fin 3) 2 ∧
      kostantPerm u21AntiholomorphicChamber =
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 ∧
      Equiv.Perm.sign (kostantPerm u21HolomorphicChamber) = 1 ∧
      Equiv.Perm.sign (kostantPerm u21GenericChamber) = -1 ∧
      Equiv.Perm.sign (kostantPerm u21AntiholomorphicChamber) = 1 := by
  have hhol : kostantPerm u21HolomorphicChamber = 1 := by
    obtain ⟨h0, h1⟩ := orderIsoOfFin_apply_zero_one u21HolomorphicChamber.2
      (by decide : (0 : Fin 3) < 1) rfl
    have hc : (u21HolomorphicChamber.1ᶜ : Finset (Fin 3)) = {2} := by
      ext x; fin_cases x <;> decide
    have h2 := orderIsoOfFin_singleton
      (by rw [Finset.card_compl, Fintype.card_fin, u21HolomorphicChamber.2]) hc
    apply Equiv.ext; intro x
    fin_cases x
    · exact (kostantPerm_castAdd u21HolomorphicChamber 0).trans h0
    · exact (kostantPerm_castAdd u21HolomorphicChamber 1).trans h1
    · exact (kostantPerm_natAdd u21HolomorphicChamber 0).trans h2
  have hgen : kostantPerm u21GenericChamber = Equiv.swap (1 : Fin 3) 2 := by
    obtain ⟨h0, h1⟩ := orderIsoOfFin_apply_zero_one u21GenericChamber.2
      (by decide : (0 : Fin 3) < 2) rfl
    have hc : (u21GenericChamber.1ᶜ : Finset (Fin 3)) = {1} := by
      ext x; fin_cases x <;> decide
    have h2 := orderIsoOfFin_singleton
      (by rw [Finset.card_compl, Fintype.card_fin, u21GenericChamber.2]) hc
    apply Equiv.ext; intro x
    fin_cases x
    · exact (kostantPerm_castAdd u21GenericChamber 0).trans h0
    · exact (kostantPerm_castAdd u21GenericChamber 1).trans h1
    · exact (kostantPerm_natAdd u21GenericChamber 0).trans h2
  have hanti : kostantPerm u21AntiholomorphicChamber =
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 := by
    obtain ⟨h0, h1⟩ := orderIsoOfFin_apply_zero_one u21AntiholomorphicChamber.2
      (by decide : (1 : Fin 3) < 2) rfl
    have hc : (u21AntiholomorphicChamber.1ᶜ : Finset (Fin 3)) = {0} := by
      ext x; fin_cases x <;> decide
    have h2 := orderIsoOfFin_singleton
      (by rw [Finset.card_compl, Fintype.card_fin, u21AntiholomorphicChamber.2]) hc
    apply Equiv.ext; intro x
    fin_cases x
    · exact (kostantPerm_castAdd u21AntiholomorphicChamber 0).trans h0
    · exact (kostantPerm_castAdd u21AntiholomorphicChamber 1).trans h1
    · exact (kostantPerm_natAdd u21AntiholomorphicChamber 0).trans h2
  refine ⟨hhol, hgen, hanti, ?_, ?_, ?_⟩
  · rw [hhol, map_one]
  · rw [hgen, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
  · rw [hanti, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
    decide

/-- For any regular integer Harish-Chandra parameter $(a_1, a_2, a_3) \in \mathbb{Z}^3$ of
$U(2, 1)$, the corresponding $\mathrm{GL}_3(\mathbb{C})$ archimedean base change is
**conjugate-orthogonal** (parity sign $+1$, trivial on all of $\mathbb{R}^\times$) and its twisted
character matches the exact three-term sum of the holomorphic, generic middle, and antiholomorphic
discrete-series characters. -/
theorem u21_baseChange_three_chambers_and_orthogonal (a₁ a₂ a₃ : ℤ)
    (h12 : a₂ < a₁) (h23 : a₃ < a₂) {z : Fin 3 → ℂˣ}
    (hz : Function.Injective fun j ↦ complexNormMap (z j)) :
    let a := u21HCParam a₁ a₂ a₃ h12 h23
    let t : Fin 3 → ℂˣ := fun j ↦ complexNormMap (z j)
    conjugateSelfDualSign 3 = 1 ∧
      (∀ i : Fin 3, ∀ r : ℝˣ,
        (archimedeanWeilChar a i (Units.map Complex.ofRealHom.toMonoidHom r) : ℂ) = 1) ∧
      (∀ i : Fin 3, ∀ w : ℂˣ,
        archimedeanWeilChar a i (Units.map (starRingEnd ℂ).toMonoidHom w) =
          (archimedeanWeilChar a i w)⁻¹) ∧
      eulerPoincareDegree 2 1 = 2 ∧
      (∑ _S : DiscreteSeriesChamber 2 1, eulerPoincareTrace 2 1 = 3) ∧
      archimedeanBaseChangeTwistedChar a z =
        discreteSeriesCharacter 2 1 a u21HolomorphicChamber t +
          discreteSeriesCharacter 2 1 a u21GenericChamber t +
          discreteSeriesCharacter 2 1 a u21AntiholomorphicChamber t := by
  let a := u21HCParam a₁ a₂ a₃ h12 h23
  let t : Fin 3 → ℂˣ := fun j ↦ complexNormMap (z j)
  have hmatch := archimedeanBaseChangeTwistedChar_eq_stableSum 2 1 a hz
  have hne := u21Chambers_pairwise_ne
  have hsum : stableDiscreteSeriesChar 2 1 a t =
      discreteSeriesCharacter 2 1 a u21HolomorphicChamber t +
        discreteSeriesCharacter 2 1 a u21GenericChamber t +
        discreteSeriesCharacter 2 1 a u21AntiholomorphicChamber t := by
    rw [stableDiscreteSeriesChar_def, u21Chambers_univ, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton]
    · ring
    · simp [hne.2.2]
    · simp [hne.1, hne.2.1]
  refine ⟨conjugateSelfDualSign_three, ?_,
    fun i w ↦ archimedeanWeilChar_conj_self_dual a i w,
    by rw [eulerPoincareDegree_def], ?_, ?_⟩
  · intro i r
    rw [archimedeanWeilChar_real (by omega : 1 ≤ 3) a i r, conjugateSelfDualSign_three]
    split_ifs <;> norm_num
  · rw [sum_eulerPoincareTrace_packet]
    decide
  · rw [hmatch, hsum]
    ring

/-- **Explicit non-vacuous $U(2, 1)$ discrete-series $L$-packet witness**: for the regular
Harish-Chandra parameter $(a_1, a_2, a_3) = (2, 0, -1) \in \mathbb{Z}^3$ (attached to the standard
$3$-dimensional algebraic representation $\lambda = (1, 0, 0)$ of $\mathrm{GL}_3(\mathbb{C})$) and
the $\theta$-regular torus element $z = (1, 1 + i, i)$ with distinct norms
$z / \bar z = (1, i, -1)$, the size-$3$ discrete-series $L$-packet
$\{\pi_{\mathrm{hol}}, \pi_{\mathrm{gen}}, \pi_{\mathrm{anti}}\}$ is conjugate-orthogonal and
satisfies exact twisted character matching with nonzero value $i \ne 0$. -/
theorem u21_concrete_packet_witness :
    let a := u21HCParam 2 0 (-1) (by omega) (by omega)
    let z₁ : ℂˣ := Units.mk0 (1 + Complex.I) (by
      intro h; have := congrArg Complex.re h; norm_num at this)
    let zI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    let z : Fin 3 → ℂˣ := ![1, z₁, zI]
    let t : Fin 3 → ℂˣ := fun j ↦ complexNormMap (z j)
    Fintype.card (DiscreteSeriesChamber 2 1) = 3 ∧
      a.toDominantWeight.1 = ![1, 0, 0] ∧
      conjugateSelfDualSign 3 = 1 ∧
      Function.Injective t ∧
      archimedeanBaseChangeTwistedChar a z = Complex.I ∧
      archimedeanBaseChangeTwistedChar a z ≠ 0 ∧
      archimedeanBaseChangeTwistedChar a z =
        discreteSeriesCharacter 2 1 a u21HolomorphicChamber t +
          discreteSeriesCharacter 2 1 a u21GenericChamber t +
          discreteSeriesCharacter 2 1 a u21AntiholomorphicChamber t := by
  let a := u21HCParam 2 0 (-1) (by omega) (by omega)
  let z₁ : ℂˣ := Units.mk0 (1 + Complex.I) (by
    intro h; have := congrArg Complex.re h; norm_num at this)
  let zI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  let z : Fin 3 → ℂˣ := ![1, z₁, zI]
  let t : Fin 3 → ℂˣ := fun j ↦ complexNormMap (z j)
  have ht0 : (t 0 : ℂ) = 1 := by
    rw [show (t 0 : ℂ) = (z 0 : ℂ) / starRingEnd ℂ (z 0 : ℂ) from complexNormMap_val (z 0)]
    have hz0 : (z 0 : ℂ) = 1 := rfl
    rw [hz0, map_one, div_one]
  have ht1 : (t 1 : ℂ) = Complex.I := by
    rw [show (t 1 : ℂ) = (z 1 : ℂ) / starRingEnd ℂ (z 1 : ℂ) from complexNormMap_val (z 1)]
    have hz1 : (z 1 : ℂ) = 1 + Complex.I := rfl
    rw [hz1]
    have hden : starRingEnd ℂ (1 + Complex.I : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre
    rw [div_eq_iff hden, map_add, map_one, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have ht2 : (t 2 : ℂ) = -1 := by
    rw [show (t 2 : ℂ) = (z 2 : ℂ) / starRingEnd ℂ (z 2 : ℂ) from complexNormMap_val (z 2)]
    have hz2 : (z 2 : ℂ) = Complex.I := rfl
    rw [hz2, Complex.conj_I, div_neg, div_self Complex.I_ne_zero]
  have htinj : Function.Injective t := by
    intro i j hij
    have hval := congrArg (fun u : ℂˣ ↦ (u : ℂ)) hij
    fin_cases i <;> fin_cases j
    · rfl
    · change (t 0 : ℂ) = (t 1 : ℂ) at hval
      rw [ht0, ht1] at hval; exact absurd (congrArg Complex.im hval) (by norm_num)
    · change (t 0 : ℂ) = (t 2 : ℂ) at hval
      rw [ht0, ht2] at hval; exact absurd (congrArg Complex.re hval) (by norm_num)
    · change (t 1 : ℂ) = (t 0 : ℂ) at hval
      rw [ht1, ht0] at hval; exact absurd (congrArg Complex.im hval) (by norm_num)
    · rfl
    · change (t 1 : ℂ) = (t 2 : ℂ) at hval
      rw [ht1, ht2] at hval; exact absurd (congrArg Complex.im hval) (by norm_num)
    · change (t 2 : ℂ) = (t 0 : ℂ) at hval
      rw [ht2, ht0] at hval; exact absurd (congrArg Complex.re hval) (by norm_num)
    · change (t 2 : ℂ) = (t 1 : ℂ) at hval
      rw [ht2, ht1] at hval; exact absurd (congrArg Complex.im hval) (by norm_num)
    · rfl
  have hlam : a.toDominantWeight.1 = ![1, 0, 0] :=
    u21HCParam_toDominantWeight 2 0 (-1) (by omega) (by omega)
  have hchar : archimedeanBaseChangeTwistedChar a z = Complex.I := by
    rw [archimedeanBaseChangeTwistedChar_def,
      TauCeti.char_rationalWeylFDRep_diagGL_eq_div a.toDominantWeight htinj,
      TauCeti.glWeylNum_def, TauCeti.glWeylDenom_def]
    have hnum : (TauCeti.glAlternantMatrix 3 (a.toDominantWeight.1 + TauCeti.glRho 3) t).det =
        ((t 0 : ℂ) + (t 1 : ℂ) + (t 2 : ℂ)) *
          (TauCeti.glAlternantMatrix 3 (TauCeti.glRho 3) t).det := by
      have hexp0 : (a.toDominantWeight.1 + TauCeti.glRho 3) 0 = 3 := by
        simp [hlam, TauCeti.glRho_apply]
      have hexp1 : (a.toDominantWeight.1 + TauCeti.glRho 3) 1 = 1 := by
        simp [hlam, TauCeti.glRho_apply]
      have hexp2 : (a.toDominantWeight.1 + TauCeti.glRho 3) 2 = 0 := by
        simp [hlam, TauCeti.glRho_apply]
      have hr0 : TauCeti.glRho 3 0 = 2 := by simp [TauCeti.glRho_apply]
      have hr1 : TauCeti.glRho 3 1 = 1 := by simp [TauCeti.glRho_apply]
      have hr2 : TauCeti.glRho 3 2 = 0 := by simp [TauCeti.glRho_apply]
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp only [TauCeti.glAlternantMatrix_apply, hexp0, hexp1, hexp2, hr0, hr1, hr2,
        zpow_zero, zpow_one, Units.val_one]
      have hz2 : ∀ u : ℂˣ, ((u ^ (2 : ℤ) : ℂˣ) : ℂ) = (u : ℂ) ^ (2 : ℕ) := fun u ↦ by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val]
      have hz3 : ∀ u : ℂˣ, ((u ^ (3 : ℤ) : ℂˣ) : ℂ) = (u : ℂ) ^ (3 : ℕ) := fun u ↦ by
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val]
      simp only [hz2, hz3]
      ring
    have hden_ne : (TauCeti.glAlternantMatrix 3 (TauCeti.glRho 3) t).det ≠ 0 := by
      rw [← TauCeti.glWeylDenom_def, TauCeti.glWeylDenom_ne_zero_iff]
      exact htinj
    rw [hnum, mul_div_cancel_right₀ _ hden_ne, ht0, ht1, ht2]
    ring
  have hmain := u21_baseChange_three_chambers_and_orthogonal 2 0 (-1) (by omega) (by omega) htinj
  refine ⟨card_u21_packet, hlam, conjugateSelfDualSign_three, htinj, hchar, ?_, hmain.2.2.2.2.2⟩
  rw [hchar]
  exact Complex.I_ne_zero

end U21DiscreteSeriesPacket

/-! ### Section 3: Unified Unitary-to-$\mathrm{GL}_n$ Base Change Theorem -/

section UnifiedBaseChange

/-- **Unified unitary-to-$\mathrm{GL}_n$ conjugate self-dual base-change theorem**:
combining stabilized elliptic trace comparison, Labesse simple global base change with strong
multiplicity one, local unramified $L$-factor matching, converse descent, and archimedean
discrete-series $L$-packet twisted character matching with parity sign $(-1)^{p + q - 1}$. -/
theorem unitary_to_gln_base_change_package
    {K Place IU IGL : Type*} [Field K] [CharZero K]
    {TestU TestGL : ℕ → Type*}
    {splitting : Place → PlaceSplitting} {p q : ℕ} (hpq : 1 ≤ p + q)
    {η : Kˣ}
    [DecidableEq (GLSatakeFamily splitting (p + q) K)]
    (T : StabilizedTraceComparison K TestU TestGL)
    {f : TestU (p + q)} {φ : TestGL (p + q)}
    (hf : T.HasVanishingProperTransferU f)
    (hφ : T.HasVanishingProperTransferGL φ)
    (hstd : T.transferStd (p + q) φ = f)
    (htw : T.transferTw (p + q) φ = T.zeroU (p + q))
    (C : SimpleGlobalTraceComparison splitting (p + q) K η IU IGL)
    (hSMO : C.HasStrongMultiplicityOne)
    (hnoncusp : ∀ j ∈ C.glSupport, j ∉ C.glCuspidalSupport → C.glTrace j = 0)
    (a : ArchimedeanHCParam (p + q)) :
    (2 : K) * T.twistedGL (p + q) φ = T.ellipticU (p + q) f ∧
      (∀ i₀ : IU, C.unitaryFiberTrace (globalUnramifiedBaseChange splitting (p + q) η
          (C.uSatake i₀)) ≠ 0 →
        ∃! j₀ : IGL,
          j₀ ∈ C.glSupport ∧
          C.glSatake j₀ = globalUnramifiedBaseChange splitting (p + q) η (C.uSatake i₀) ∧
          j₀ ∈ C.glCuspidalSupport ∧
          IsGlobalConjugateSelfDual (C.glSatake j₀) ∧
          ∀ (v : Place) (c : LocalTwist K (splitting v)),
            localGLInvLPoly (splitting v) (C.glSatake j₀ v) c =
              localUnitaryBaseChangeInvLPoly η (splitting v) (C.uSatake i₀ v) c) ∧
      (∀ j₀ ∈ C.glSupport, C.glTrace j₀ ≠ 0 →
        ∃ i₀ ∈ C.uSupport,
          globalUnramifiedBaseChange splitting (p + q) η (C.uSatake i₀) = C.glSatake j₀ ∧
          C.uTrace i₀ ≠ 0) ∧
      Fintype.card (DiscreteSeriesChamber p q) = Nat.choose (p + q) p ∧
      (∀ i : Fin (p + q),
        (archimedeanWeilChar a i (-1 : ℂˣ) : ℂ) = (conjugateSelfDualSign (p + q) : ℂ)) ∧
      (∀ z : Fin (p + q) → ℂˣ,
        Function.Injective (fun j ↦ complexNormMap (z j)) →
        archimedeanBaseChangeTwistedChar a z =
          ((-1 : ℂ) ^ (p * q)) *
            stableDiscreteSeriesChar p q a (fun j ↦ complexNormMap (z j))) := by
  refine ⟨T.two_mul_twistedGL_eq_ellipticU_of_std_match hpq hstd htw hf hφ, ?_,
    fun j₀ hj₀ htr ↦ converse_descent_of_conjugate_self_dual C hSMO hj₀ htr,
    card_discreteSeriesChamber p q,
    fun i ↦ archimedeanWeilChar_neg_one hpq a i,
    fun z hz ↦ archimedeanBaseChangeTwistedChar_eq_stableSum p q a hz⟩
  intro i₀ hne
  obtain ⟨j₀, ⟨hj₀, hsat, hcusp⟩, huniq⟩ :=
    labesse_simple_global_base_change_cuspidal C hSMO hnoncusp i₀ hne
  obtain ⟨_, hcsd, hlpoly⟩ :=
    labesse_simple_global_base_change_props C hSMO hj₀ hsat
  refine ⟨j₀, ⟨hj₀, hsat, hcusp, hcsd, hlpoly⟩, ?_⟩
  rintro j' ⟨hj', hsat', hcusp', _, _⟩
  exact huniq j' ⟨hj', hsat', hcusp'⟩

end UnifiedBaseChange

end ConjugateSelfDualBaseChange
