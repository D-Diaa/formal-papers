module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.DFinsupp.Defs
public import Mathlib.Data.DFinsupp.Module
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Exact
public import TauCeti.Algebra.Category.ModuleCat.Tower.ProZero

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Universal-Coefficient Bockstein Towers and Pro-Zero Torsion Control

For a number field $F$ with ring of integers $\mathcal{O}_F$, a rational prime $p$, and a degree
$i \ge 2$, the universal-coefficient theorem for algebraic $K$-theory with
$\mathbb{Z}/p^m\mathbb{Z}$ coefficients fits $K_{2i-1}(\mathcal{O}_F, \mathbb{Z}/p^m\mathbb{Z})$
into a Bockstein short exact sequence
$$0 \longrightarrow K_{2i-1}(\mathcal{O}_F) / p^m
  \xrightarrow{\ \iota_m\ } K_{2i-1}(\mathcal{O}_F, \mathbb{Z}/p^m\mathbb{Z})
  \xrightarrow{\ \beta_m\ } K_{2i-2}(\mathcal{O}_F)[p^m] \longrightarrow 0.$$
Passing to projective limits as $m \to \infty$ couples canonical quotient reduction
$A / p^{m'} A \twoheadrightarrow A / p^m A$ on the left with multiplication by $p^{m' - m}$ on
$p$-power torsion $B[p^{m'}] \to B[p^m]$ on the right. By Quillen's finite-generation theorem for
$K_{2i-2}(\mathcal{O}_F)$, the abelian group $B$ is finitely generated over $\mathbb{Z}$, so its
ascending $p$-primary torsion chain stabilizes at a uniform exponent $e_0$. Every $e_0$-step
transition $B[p^{m + e_0}] \to B[p^m]$ then vanishes identically, making the torsion tower pro-zero
with vanishing $\varprojlim$ and $\varprojlim^1$, while surjectivity makes the quotient tower
Mittag-Leffler and turns $\varprojlim_m \iota_m$ into an isomorphism of abelian groups.

## Main declarations

* `AlgebraicKTheory.bocksteinPPowSubmodule`, `AlgebraicKTheory.pPowQuotient`,
  `AlgebraicKTheory.pPowQuotientMk`, `AlgebraicKTheory.pPowQuotientReduce`,
  `AlgebraicKTheory.pPowQuotientTower`: mod-$p^m$ quotients, canonical reductions, and the
  Mittag-Leffler quotient tower (`AlgebraicKTheory.isMittagLeffler_pPowQuotientTower`).
* `AlgebraicKTheory.pPowTorsion`, `AlgebraicKTheory.pPowTorsionMul`,
  `AlgebraicKTheory.pPowTorsionTower`: $p^m$-torsion submodules and multiplication-by-$p$ towers.
* `AlgebraicKTheory.BocksteinExtension`, `AlgebraicKTheory.BocksteinTower`: level-$m$ Bockstein
  short exact sequences and inverse systems, with unconditional exactness on `lim` and
  `AlgebraicKTheory.BocksteinTower.middleLimOneLinearEquiv`.
* `AlgebraicKTheory.bockstein_exists_pPowTorsion_exponent_of_moduleFinite`,
  `AlgebraicKTheory.pPowTorsionMul_eq_zero_of_exponent`,
  `AlgebraicKTheory.isProZero_pPowTorsionTower_of_bounded`,
  `AlgebraicKTheory.isProZero_pPowTorsionTower`: Quillen finite generation implies bounded
  $p$-primary torsion exponent and pro-zero vanishing of `pPowTorsionTower`.
* `AlgebraicKTheory.bocksteinLimLinearEquivOfBounded`,
  `AlgebraicKTheory.bocksteinLimAddEquivOfBounded`, `AlgebraicKTheory.bocksteinLimLinearEquiv`,
  `AlgebraicKTheory.bocksteinLimAddEquiv`: projective-limit equivalences $\varprojlim_m (A / p^m
  A) \simeq \varprojlim_m E_m$.
* `AlgebraicKTheory.BocksteinExtension.split`, `AlgebraicKTheory.BocksteinTower.split`,
  `AlgebraicKTheory.bocksteinIntZeroTower`, `AlgebraicKTheory.bocksteinIntZModPowTower`,
  `AlgebraicKTheory.bocksteinCoprimeMixedTower`,
  `AlgebraicKTheory.bocksteinNonSplitZModSqExtension`: four concrete ground producers, including
  coprime prime-to-$p$ kernel annihilation and non-splitting of $\mathbb{Z}/p^2\mathbb{Z}$.
* `AlgebraicKTheory.bocksteinUnboundedDirectSum`,
  `AlgebraicKTheory.pTorsionTower_not_isProZero_unboundedDirectSum`,
  `AlgebraicKTheory.bocksteinRatModInt`,
  `AlgebraicKTheory.bockstein_not_surjective_limMap_iota_ratModInt`: sharpness counterexamples
  with unbounded $p$-primary torsion.

## Source correspondence

* C. Soulé (1979), *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. 55, 251–295, and D. Quillen (1973), *Finite generation of the groups $K_i$ of
  rings of integers of number fields*, Springer Lecture Notes in Math. 341, 179–198.
-/

@[expose] public section

namespace AlgebraicKTheory

open CategoryTheory Opposite TauCeti
open scoped Pointwise

universe u

/-! ### 1. Mod-$p^m$ quotients and the surjective reduction tower -/

section PPowQuotient

variable (A : Type u) [AddCommGroup A]

/-- The `ℤ`-submodule `((p : ℤ) ^ m) • ⊤` of `p^m`-multiples (`\label{def:ak_ppow_quotient}`). -/
def bocksteinPPowSubmodule (p m : ℕ) : Submodule ℤ A := ((p : ℤ) ^ m) • (⊤ : Submodule ℤ A)

/-- Membership in `p^m • ⊤` as `p^m`-divisibility (`\label{lem:ak_ppow_quotient_properties}`). -/
theorem bocksteinPPowSubmodule_mem_iff {p m : ℕ} {a : A} : a ∈ bocksteinPPowSubmodule A p m ↔ ∃ x
    : A, (p ^ m) • x = a := by
  rw [bocksteinPPowSubmodule, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨x, _, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, Submodule.mem_top, ?_⟩⟩
  · rw [← Nat.cast_pow, natCast_zsmul] at hx
    exact hx
  · rw [← Nat.cast_pow, natCast_zsmul]
    exact hx

/-- Level-`0` equality `p^0 • ⊤ = ⊤` (`\label{lem:ak_ppow_quotient_properties}`). -/
@[scoped simp]
theorem bocksteinPPowSubmodule_zero (p : ℕ) : bocksteinPPowSubmodule A p 0 = ⊤ := by
  ext a
  rw [bocksteinPPowSubmodule_mem_iff]
  exact ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ⟨a, one_smul ℕ a⟩⟩

/-- Antitonicity of `m ↦ p^m • ⊤` (`\label{lem:ak_ppow_quotient_properties}`). -/
theorem bocksteinPPowSubmodule_antitone (p : ℕ) : Antitone (bocksteinPPowSubmodule A p) := by
  intro m m' h a ha
  rw [bocksteinPPowSubmodule_mem_iff] at ha ⊢
  obtain ⟨x, rfl⟩ := ha
  refine ⟨(p ^ (m' - m)) • x, ?_⟩
  rw [← mul_smul, ← pow_add, Nat.add_sub_of_le h]

/-- Mod-$p^m$ quotient abelian group `A ⧸ (p^m • ⊤)` (`\label{def:ak_ppow_quotient}`). -/
abbrev pPowQuotient (p m : ℕ) : Type u := A ⧸ bocksteinPPowSubmodule A p m

/-- Quotient projection `A →ₗ[ℤ] pPowQuotient A p m` (`\label{def:ak_ppow_quotient}`). -/
def pPowQuotientMk (p m : ℕ) : A →ₗ[ℤ] pPowQuotient A p m := (bocksteinPPowSubmodule A p m).mkQ

/-- `pPowQuotientMk A p m` is surjective (`\label{lem:ak_ppow_quotient_properties}`). -/
theorem pPowQuotientMk_surjective (p m : ℕ) : Function.Surjective (pPowQuotientMk A p m) :=
  Submodule.mkQ_surjective (bocksteinPPowSubmodule A p m)

/-- The kernel of `pPowQuotientMk A p m` is `bocksteinPPowSubmodule A p m`. -/
theorem pPowQuotientMk_ker (p m : ℕ) : LinearMap.ker (pPowQuotientMk A p m) =
    bocksteinPPowSubmodule A p m :=
  Submodule.ker_mkQ (bocksteinPPowSubmodule A p m)

/-- `pPowQuotientMk A p m a = 0` iff `a` is a `p ^ m`-multiple in `A`. -/
theorem pPowQuotientMk_eq_zero_iff {p m : ℕ} {a : A} : pPowQuotientMk A p m a = 0 ↔ ∃ x : A, (p ^
    m) • x = a := by
  rw [← LinearMap.mem_ker, pPowQuotientMk_ker, bocksteinPPowSubmodule_mem_iff]

/-- Period-`p^m` annihilation on `pPowQuotient` (`\label{lem:ak_ppow_quotient_properties}`). -/
theorem pPowQuotient_nsmul_eq_zero (p m : ℕ) (q : pPowQuotient A p m) : (p ^ m) • q = 0 := by
  obtain ⟨a, rfl⟩ := pPowQuotientMk_surjective A p m q
  rw [← map_nsmul, pPowQuotientMk_eq_zero_iff]
  exact ⟨a, rfl⟩

/-- Reduction `A / p^m' A →ₗ[ℤ] A / p^m A` (`\label{def:ak_ppow_quotient}`). -/
def pPowQuotientReduce (p : ℕ) {m m' : ℕ} (h : m ≤ m') : pPowQuotient A p m' →ₗ[ℤ] pPowQuotient A
    p m :=
  Submodule.factor (bocksteinPPowSubmodule_antitone A p h)

/-- `pPowQuotientReduce` maps the class of `a` at level `m'` to the class of `a` at level `m`. -/
theorem pPowQuotientReduce_mk (p : ℕ) {m m' : ℕ} (h : m ≤ m') (a : A) : pPowQuotientReduce A p h
    (pPowQuotientMk A p m' a) = pPowQuotientMk A p m a :=
  Submodule.factor_mk (bocksteinPPowSubmodule_antitone A p h) a

/-- Reflexivity `pPowQuotientReduce = id` (`\label{lem:ak_ppow_quotient_properties}`). -/
@[scoped simp]
theorem pPowQuotientReduce_refl (p m : ℕ) : pPowQuotientReduce A p (le_refl m) = LinearMap.id := by
  ext a
  rfl

/-- Composition law for `pPowQuotientReduce` (`\label{lem:ak_ppow_quotient_properties}`). -/
theorem pPowQuotientReduce_comp (p : ℕ) {m m' m'' : ℕ} (h₁ : m ≤ m') (h₂ : m' ≤ m'') :
    pPowQuotientReduce A p h₁ ∘ₗ pPowQuotientReduce A p h₂ = pPowQuotientReduce A p (h₁.trans h₂)
    :=
  Submodule.factor_comp (bocksteinPPowSubmodule_antitone A p h₂)
    (bocksteinPPowSubmodule_antitone A p h₁)

/-- Surjectivity of `pPowQuotientReduce` (`\label{lem:ak_ppow_quotient_properties}`). -/
theorem pPowQuotientReduce_surjective (p : ℕ) {m m' : ℕ} (h : m ≤ m') : Function.Surjective
    (pPowQuotientReduce A p h) :=
  Submodule.factor_surjective (bocksteinPPowSubmodule_antitone A p h)

/-- Quotient `ℤ`-module tower `(A ⧸ p^m A)` (`\label{def:ak_ppow_quotient}`). -/
def pPowQuotientTower (p : ℕ) : ModuleTower.{u} ℤ where
  obj n := ModuleCat.of ℤ (pPowQuotient A p n.unop)
  map f := ModuleCat.ofHom (pPowQuotientReduce A p (leOfHom f.unop))
  map_id n := ModuleCat.hom_ext (pPowQuotientReduce_refl A p n.unop)
  map_comp f g :=
    ModuleCat.hom_ext (pPowQuotientReduce_comp A p (leOfHom g.unop) (leOfHom f.unop)).symm

/-- Composite transition identification of `pPowQuotientTower A p` with `pPowQuotientReduce`. -/
theorem pPowQuotientTower_transitionOfLE (p : ℕ) {m m' : ℕ} (h : m ≤ m') : (pPowQuotientTower A
    p).transitionOfLE h = pPowQuotientReduce A p h := by
  rw [ModuleTower.transitionOfLE_def]
  rfl

/-- Single-step transition identification of `pPowQuotientTower A p`. -/
theorem pPowQuotientTower_transition (p m : ℕ) : (pPowQuotientTower A p).transition m =
    pPowQuotientReduce A p (Nat.le_succ m) := by
  rw [ModuleTower.transition_def]
  rfl

/-- Every transition map of `pPowQuotientTower A p` is surjective. -/
theorem pPowQuotientTower_transition_surjective (p m : ℕ) : Function.Surjective
    ((pPowQuotientTower A p).transition m) := by
  rw [pPowQuotientTower_transition]
  exact pPowQuotientReduce_surjective A p (Nat.le_succ m)

/-- Mittag-Leffler property of `(A / p^m A)` (`\label{prop:ak_ppow_quotient_mittag_leffler}`). -/
theorem isMittagLeffler_pPowQuotientTower (p : ℕ) : (pPowQuotientTower A p).IsMittagLeffler :=
  (pPowQuotientTower A p).isMittagLeffler_of_surjective
    (pPowQuotientTower_transition_surjective A p)

/-- Vanishing of `lim¹ (A / p^m A)` (`\label{prop:ak_ppow_quotient_mittag_leffler}`). -/
theorem pPowQuotientTower_subsingleton_limOne (p : ℕ) : Subsingleton (pPowQuotientTower A
    p).limOne :=
  (pPowQuotientTower A p).subsingleton_limOne_of_isMittagLeffler
    (isMittagLeffler_pPowQuotientTower A p)

/-- Canonical completion map `A →ₗ[ℤ] lim (A / p^m A)` (`\label{def:ak_ppow_quotient}`). -/
noncomputable def bocksteinToLimPPowQuotient (p : ℕ) : A →ₗ[ℤ] (pPowQuotientTower A p).lim :=
  (pPowQuotientTower A p).limLift (fun m ↦ pPowQuotientMk A p m) fun m ↦ by
    rw [pPowQuotientTower_transition]
    exact LinearMap.ext (pPowQuotientReduce_mk A p (Nat.le_succ m))

/-- Kernel of `A → lim (A / p^m A)` (`\label{prop:ak_ppow_quotient_mittag_leffler}`). -/
theorem bocksteinToLimPPowQuotient_ker (p : ℕ) : LinearMap.ker (bocksteinToLimPPowQuotient A p) =
    ⨅ m : ℕ, bocksteinPPowSubmodule A p m :=
  (ModuleTower.ker_limLift (pPowQuotientTower A p) (fun m ↦ pPowQuotientMk A p m) _).trans
    (iInf_congr (pPowQuotientMk_ker A p))

end PPowQuotient

/-! ### 2. The $p^m$-torsion filtration and multiplication tower -/

section PPowTorsion

variable (B : Type u) [AddCommGroup B]

/-- The `p^m`-torsion submodule `B[p^m]` (`\label{def:ak_ppow_torsion}`). -/
def pPowTorsion (p m : ℕ) : Submodule ℤ B := LinearMap.ker ((p ^ m) • (LinearMap.id : B →ₗ[ℤ] B))

/-- Criterion `b ∈ B[p^m] ↔ p^m • b = 0` (`\label{lem:ak_ppow_torsion_properties}`). -/
theorem pPowTorsion_mem_iff {p m : ℕ} {b : B} : b ∈ pPowTorsion B p m ↔ (p ^ m) • b = 0 := by
  rw [pPowTorsion, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]

/-- At level `0`, `pPowTorsion B p 0` is `⊥` (`\label{lem:ak_ppow_torsion_properties}`). -/
@[scoped simp]
theorem pPowTorsion_zero (p : ℕ) : pPowTorsion B p 0 = ⊥ := by
  ext b
  rw [pPowTorsion_mem_iff, pow_zero, one_smul, Submodule.mem_bot]

/-- Monotonicity of `m ↦ pPowTorsion B p m` (`\label{lem:ak_ppow_torsion_properties}`). -/
theorem pPowTorsion_monotone (p : ℕ) : Monotone (pPowTorsion B p) := by
  intro m m' h b hb
  rw [pPowTorsion_mem_iff] at hb ⊢
  have hpow : p ^ m' = p ^ (m' - m) * p ^ m := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hpow, mul_smul, hb, smul_zero]

/-- Period-`p^m` annihilation on `pPowTorsion` (`\label{lem:ak_ppow_torsion_properties}`). -/
theorem pPowTorsion_nsmul_eq_zero (p m : ℕ) (x : pPowTorsion B p m) : (p ^ m) • x = 0 := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero]
  exact (pPowTorsion_mem_iff B).mp x.2

/-- Transition map `× p^(m' - m) : B[p^m'] →ₗ[ℤ] B[p^m]` (`\label{def:ak_ppow_torsion}`). -/
def pPowTorsionMul (p : ℕ) {m m' : ℕ} (h : m ≤ m') : pPowTorsion B p m' →ₗ[ℤ] pPowTorsion B p m
    where
  toFun x := ⟨(p ^ (m' - m)) • x.1, by
    rw [pPowTorsion_mem_iff, ← mul_smul, ← pow_add, Nat.add_sub_of_le h]
    exact (pPowTorsion_mem_iff B).mp x.2⟩
  map_add' x y := Subtype.ext (smul_add (p ^ (m' - m)) x.1 y.1)
  map_smul' r x := Subtype.ext (smul_comm (p ^ (m' - m)) r x.1)

/-- Coercion formula for `pPowTorsionMul` (`\label{lem:ak_ppow_torsion_properties}`). -/
theorem pPowTorsionMul_coe_apply (p : ℕ) {m m' : ℕ} (h : m ≤ m') (x : pPowTorsion B p m') :
    (pPowTorsionMul B p h x : B) = (p ^ (m' - m)) • (x : B) := rfl

/-- Single-step formula for `pPowTorsionMul`: multiplication by `p` on underlying elements. -/
theorem pPowTorsionMul_succ_coe_apply (p m : ℕ) (x : pPowTorsion B p (m + 1)) : (pPowTorsionMul B
    p (Nat.le_succ m) x : B) = p • (x : B) := by
  have hsub : m + 1 - m = 1 := by omega
  rw [pPowTorsionMul_coe_apply, hsub, pow_one]

/-- Reflexivity `pPowTorsionMul = id` (`\label{lem:ak_ppow_torsion_properties}`). -/
@[scoped simp]
theorem pPowTorsionMul_refl (p m : ℕ) : pPowTorsionMul B p (le_refl m) = LinearMap.id := by
  ext x
  rw [pPowTorsionMul_coe_apply, Nat.sub_self, pow_zero, one_smul, LinearMap.id_apply]

/-- Composition law for `pPowTorsionMul` (`\label{lem:ak_ppow_torsion_properties}`). -/
theorem pPowTorsionMul_comp (p : ℕ) {m m' m'' : ℕ} (h₁ : m ≤ m') (h₂ : m' ≤ m'') : pPowTorsionMul
    B p h₁ ∘ₗ pPowTorsionMul B p h₂ = pPowTorsionMul B p (h₁.trans h₂) := by
  ext x
  rw [LinearMap.comp_apply, pPowTorsionMul_coe_apply, pPowTorsionMul_coe_apply,
    pPowTorsionMul_coe_apply, ← mul_smul, ← pow_add]
  have hsub : (m' - m) + (m'' - m') = m'' - m := by omega
  rw [hsub]

/-- Torsion `ℤ`-module tower `(B[p^m], × p)` (`\label{def:ak_ppow_torsion}`). -/
def pPowTorsionTower (p : ℕ) : ModuleTower.{u} ℤ where
  obj n := ModuleCat.of ℤ (pPowTorsion B p n.unop)
  map f := ModuleCat.ofHom (pPowTorsionMul B p (leOfHom f.unop))
  map_id n := ModuleCat.hom_ext (pPowTorsionMul_refl B p n.unop)
  map_comp f g := ModuleCat.hom_ext (pPowTorsionMul_comp B p (leOfHom g.unop) (leOfHom f.unop)).symm

/-- Composite transition identification of `pPowTorsionTower B p` with `pPowTorsionMul`. -/
theorem pPowTorsionTower_transitionOfLE (p : ℕ) {m m' : ℕ} (h : m ≤ m') : (pPowTorsionTower B
    p).transitionOfLE h = pPowTorsionMul B p h := by
  rw [ModuleTower.transitionOfLE_def]
  rfl

/-- Single-step transition identification of `pPowTorsionTower B p`. -/
theorem pPowTorsionTower_transition (p m : ℕ) : (pPowTorsionTower B p).transition m =
    pPowTorsionMul B p (Nat.le_succ m) := by
  rw [ModuleTower.transition_def]
  rfl

/-- Thread criterion in `lim B[p^m]` (`\label{lem:ak_ppow_torsion_properties}`). -/
theorem pTorsionTower_mem_lim_iff {p : ℕ} {x : (pPowTorsionTower B p).Product} : x ∈
    (pPowTorsionTower B p).lim ↔ ∀ m : ℕ, p • (x (m + 1)).1 = (x m).1 := by
  rw [ModuleTower.mem_lim]
  refine forall_congr' fun m ↦ ?_
  have htr : (pPowTorsionTower B p).transition m (x (m + 1)) =
      pPowTorsionMul B p (Nat.le_succ m) (x (m + 1)) :=
    LinearMap.congr_fun (pPowTorsionTower_transition B p m) (x (m + 1))
  rw [htr]
  let xm1 : pPowTorsion B p (m + 1) := x (m + 1)
  let xm : pPowTorsion B p m := x m
  change pPowTorsionMul B p (Nat.le_succ m) xm1 = xm ↔ p • xm1.1 = xm.1
  rw [Subtype.ext_iff, pPowTorsionMul_succ_coe_apply]

end PPowTorsion

/-! ### 3. Universal-coefficient Bockstein extensions and inverse systems -/

section BocksteinStructures

/-- A universal-coefficient Bockstein short exact sequence at prime-power level `p ^ m`:
`0 → A / p^m A → E → B[p^m] → 0` with `p ^ m • e = 0` on `E`
(`\label{def:ak_bockstein_extension}`). -/
structure BocksteinExtension (A B : Type u) [AddCommGroup A] [AddCommGroup B] (p m : ℕ) where
  /-- Middle abelian group `E`, modeling $K_{2i-1}(\mathcal{O}_F, \mathbb{Z}/p^m\mathbb{Z})$. -/
  carrier : Type u
  /-- Additive commutative group structure on `carrier`. -/
  [instAddCommGroup : AddCommGroup carrier]
  /-- Injection `A / p^m A →ₗ[ℤ] E` from the mod-$p^m$ quotient of `A`. -/
  iota : pPowQuotient A p m →ₗ[ℤ] carrier
  /-- Bockstein boundary homomorphism `E →ₗ[ℤ] B[p^m]` onto the $p^m$-torsion of `B`. -/
  beta : carrier →ₗ[ℤ] pPowTorsion B p m
  /-- Left exactness: `iota` is injective. -/
  iota_injective : Function.Injective iota
  /-- Middle exactness: `ker beta = range iota`. -/
  exact_iota_beta : Function.Exact iota beta
  /-- Right exactness: `beta` is surjective. -/
  beta_surjective : Function.Surjective beta
  /-- Period-$p^m$ annihilation of the middle group. -/
  nsmul_eq_zero : ∀ e : carrier, (p ^ m) • e = 0

/-- Registered `AddCommGroup` instance on `(E : BocksteinExtension A B p m).carrier`. -/
scoped instance instAddCommGroupBocksteinExtension {A B : Type u} [AddCommGroup A]
    [AddCommGroup B] {p m : ℕ} (E : BocksteinExtension A B p m) : AddCommGroup E.carrier :=
  E.instAddCommGroup

namespace BocksteinExtension

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {p m : ℕ}
  (E : BocksteinExtension A B p m)

/-- Applying `beta` after `iota` yields `0`. -/
theorem beta_iota_apply (x : pPowQuotient A p m) : E.beta (E.iota x) = 0 :=
  E.exact_iota_beta.apply_apply_eq_zero x

/-- Submodule equality `ker E.beta = range E.iota` (`\label{def:ak_bockstein_extension}`). -/
theorem ker_beta_eq_range_iota : LinearMap.ker E.beta = LinearMap.range E.iota :=
  E.exact_iota_beta.linearMap_ker_eq

/-- Unique `iota`-preimage when `beta e = 0` (`\label{def:ak_bockstein_extension}`). -/
theorem existsUnique_iota_eq_of_beta_eq_zero {e : E.carrier} (he : E.beta e = 0) : ∃! x :
    pPowQuotient A p m, E.iota x = e := by
  obtain ⟨x, hx⟩ := (E.exact_iota_beta e).mp he
  exact ⟨x, hx, fun y hy ↦ E.iota_injective (hy.trans hx.symm)⟩

/-- Canonical lift when `beta e = 0` (`\label{def:ak_bockstein_extension}`). -/
noncomputable def liftOfBetaEqZero (e : E.carrier) (he : E.beta e = 0) : pPowQuotient A p m :=
  (E.existsUnique_iota_eq_of_beta_eq_zero he).choose

/-- Defining specification `E.iota (E.liftOfBetaEqZero e he) = e`. -/
theorem iota_liftOfBetaEqZero (e : E.carrier) (he : E.beta e = 0) : E.iota (E.liftOfBetaEqZero e
    he) = e :=
  (E.existsUnique_iota_eq_of_beta_eq_zero he).choose_spec.1

/-- Equivalence `(E ⧸ range iota) ≃ₗ[ℤ] B[p^m]` (`\label{def:ak_bockstein_extension}`). -/
noncomputable def quotientRangeIotaLinearEquiv : (E.carrier ⧸ LinearMap.range E.iota) ≃ₗ[ℤ]
    pPowTorsion B p m :=
  (Submodule.quotEquivOfEq (LinearMap.range E.iota) (LinearMap.ker E.beta)
    E.ker_beta_eq_range_iota.symm).trans
    (E.beta.quotKerEquivOfSurjective E.beta_surjective)

end BocksteinExtension

/-- A projective system of universal-coefficient Bockstein short exact sequences across `m : ℕ`,
commuting with `pPowQuotientReduce` on the left and `pPowTorsionMul` on the right
(`\label{def:ak_bockstein_tower}`). -/
structure BocksteinTower (A B : Type u) [AddCommGroup A] [AddCommGroup B] (p : ℕ) where
  /-- Level-$m$ Bockstein short exact sequence. -/
  level : ∀ m : ℕ, BocksteinExtension A B p m
  /-- Single-step transition homomorphism `E_{m+1} →ₗ[ℤ] E_m` of the middle groups. -/
  transition : ∀ m : ℕ, (level (m + 1)).carrier →ₗ[ℤ] (level m).carrier
  /-- Left square commutativity with `pPowQuotientReduce`. -/
  comm_iota : ∀ (m : ℕ) (x : pPowQuotient A p (m + 1)),
    transition m ((level (m + 1)).iota x) =
      (level m).iota (pPowQuotientReduce A p (Nat.le_succ m) x)
  /-- Right square commutativity with `pPowTorsionMul`. -/
  comm_beta : ∀ (m : ℕ) (e : (level (m + 1)).carrier),
    (level m).beta (transition m e) = pPowTorsionMul B p (Nat.le_succ m) ((level (m + 1)).beta e)

namespace BocksteinTower

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {p : ℕ}
  (T : BocksteinTower A B p)

/-- The middle `ℤ`-module tower `E₀ ← E₁ ← E₂ ← ⋯` of `T` (`\label{def:ak_bockstein_tower}`). -/
noncomputable def middleTower : ModuleTower.{u} ℤ :=
  Functor.ofOpSequence (X := fun m ↦ ModuleCat.of ℤ (T.level m).carrier)
    fun m ↦ ModuleCat.ofHom (T.transition m)

/-- Single-step transition identification of `T.middleTower` with `T.transition m`. -/
theorem middleTower_transition (m : ℕ) : T.middleTower.transition m = T.transition m := by
  simp only [middleTower, ModuleTower.transition_def, Functor.ofOpSequence_map_homOfLE_succ]
  rfl

/-- Composite transition `E_{m'} →ₗ[ℤ] E_m` (`\label{def:ak_bockstein_tower}`). -/
noncomputable def transitionOfLE {m m' : ℕ} (h : m ≤ m') :
    (T.level m').carrier →ₗ[ℤ] (T.level m).carrier := T.middleTower.transitionOfLE h

/-- At `m = m'`, `T.transitionOfLE` is the identity map. -/
theorem transitionOfLE_refl (m : ℕ) : T.transitionOfLE (le_refl m) = LinearMap.id :=
  T.middleTower.transitionOfLE_refl m

/-- Single-step specialization of `T.transitionOfLE`. -/
theorem transitionOfLE_succ (m : ℕ) : T.transitionOfLE (Nat.le_succ m) = T.transition m := by
  rw [transitionOfLE, ModuleTower.transitionOfLE_succ]
  exact T.middleTower_transition m

/-- Composition law for `T.transitionOfLE` across `m ≤ m' ≤ m''`. -/
theorem transitionOfLE_comp {m m' m'' : ℕ} (h₁ : m ≤ m') (h₂ : m' ≤ m'') : T.transitionOfLE h₁ ∘ₗ
    T.transitionOfLE h₂ = T.transitionOfLE (h₁.trans h₂) :=
  T.middleTower.transitionOfLE_comp_transitionOfLE h₁ h₂

/-- Left-square commutativity across `m ≤ m'` (`\label{prop:ak_bockstein_tower_exact_lim}`). -/
theorem comm_iota_of_le {m m' : ℕ} (h : m ≤ m') (x : pPowQuotient A p m') : T.transitionOfLE h
    ((T.level m').iota x) = (T.level m).iota (pPowQuotientReduce A p h x) := by
  induction m', h using Nat.le_induction with
  | base =>
    rw [T.transitionOfLE_refl, pPowQuotientReduce_refl, LinearMap.id_apply, LinearMap.id_apply]
  | succ k hk ih =>
    have hstep : T.transitionOfLE (hk.trans (Nat.le_succ k)) ((T.level (k + 1)).iota x) =
        T.transitionOfLE hk (T.transition k ((T.level (k + 1)).iota x)) := by
      rw [← T.transitionOfLE_comp hk (Nat.le_succ k), T.transitionOfLE_succ, LinearMap.comp_apply]
    rw [hstep, T.comm_iota k x, ih, ← LinearMap.comp_apply (pPowQuotientReduce A p hk)
        (pPowQuotientReduce A p (Nat.le_succ k)),
      pPowQuotientReduce_comp]

/-- Right-square commutativity across `m ≤ m'` (`\label{prop:ak_bockstein_tower_exact_lim}`). -/
theorem comm_beta_of_le {m m' : ℕ} (h : m ≤ m') (e : (T.level m').carrier) : (T.level m).beta
    (T.transitionOfLE h e) = pPowTorsionMul B p h ((T.level m').beta e) := by
  induction m', h using Nat.le_induction with
  | base =>
    rw [T.transitionOfLE_refl, pPowTorsionMul_refl, LinearMap.id_apply, LinearMap.id_apply]
  | succ k hk ih =>
    have hstep : T.transitionOfLE (hk.trans (Nat.le_succ k)) e =
        T.transitionOfLE hk (T.transition k e) := by
      rw [← T.transitionOfLE_comp hk (Nat.le_succ k), T.transitionOfLE_succ, LinearMap.comp_apply]
    rw [hstep, ih, T.comm_beta k e,
      ← LinearMap.comp_apply (pPowTorsionMul B p hk) (pPowTorsionMul B p (Nat.le_succ k)),
      pPowTorsionMul_comp]

/-- Tower morphism `(A / p^m A) ⟶ (E_m)` (`\label{def:ak_bockstein_tower}`). -/
noncomputable def iotaTowerHom : pPowQuotientTower A p ⟶ T.middleTower :=
  NatTrans.ofOpSequence (fun m ↦ ModuleCat.ofHom (T.level m).iota) fun m ↦ by
    ext x
    simp only [middleTower, pPowQuotientTower, Functor.ofOpSequence_map_homOfLE_succ]
    exact (T.comm_iota m x).symm

/-- Tower morphism `(E_m) ⟶ (B[p^m])` (`\label{def:ak_bockstein_tower}`). -/
noncomputable def betaTowerHom : T.middleTower ⟶ pPowTorsionTower B p :=
  NatTrans.ofOpSequence (fun m ↦ ModuleCat.ofHom (T.level m).beta) fun m ↦ by
    ext e
    simp only [middleTower, pPowTorsionTower, Functor.ofOpSequence_map_homOfLE_succ]
    exact T.comm_beta m e

/-- Levelwise injectivity of `T.iotaTowerHom`. -/
theorem iotaTowerHom_app_injective (m : ℕ) : Function.Injective (T.iotaTowerHom.app (op m)).hom :=
  (T.level m).iota_injective

/-- Levelwise exactness of `(T.iotaTowerHom, T.betaTowerHom)`. -/
theorem exact_iotaTowerHom_betaTowerHom (m : ℕ) : Function.Exact (T.iotaTowerHom.app (op m)).hom
    (T.betaTowerHom.app (op m)).hom :=
  (T.level m).exact_iota_beta

/-- Levelwise surjectivity of `T.betaTowerHom`. -/
theorem betaTowerHom_app_surjective (m : ℕ) : Function.Surjective (T.betaTowerHom.app (op m)).hom :=
  (T.level m).beta_surjective

/-- Injectivity of `lim (A / p^m) →ₗ[ℤ] lim E_m` (`\label{prop:ak_bockstein_tower_exact_lim}`). -/
theorem iotaLimMap_injective : Function.Injective (ModuleTower.limMap T.iotaTowerHom) :=
  ModuleTower.limMap_injective T.iotaTowerHom_app_injective

/-- Exactness on `lim` across a Bockstein tower (`\label{prop:ak_bockstein_tower_exact_lim}`). -/
theorem exact_iotaLimMap_betaLimMap : Function.Exact (ModuleTower.limMap T.iotaTowerHom)
    (ModuleTower.limMap T.betaTowerHom) :=
  ModuleTower.exact_limMap T.iotaTowerHom_app_injective T.exact_iotaTowerHom_betaTowerHom

/-- Surjectivity of `lim E_m →ₗ[ℤ] lim B[p^m]` (`\label{prop:ak_bockstein_tower_exact_lim}`). -/
theorem betaLimMap_surjective : Function.Surjective (ModuleTower.limMap T.betaTowerHom) := by
  have _ : Subsingleton (pPowQuotientTower A p).limOne := pPowQuotientTower_subsingleton_limOne A p
  exact ModuleTower.limMap_surjective_of_subsingleton_limOne
    T.exact_iotaTowerHom_betaTowerHom T.betaTowerHom_app_surjective

/-- Equivalence `lim¹ E_m ≃ₗ[ℤ] lim¹ B[p^m]` (`\label{prop:ak_bockstein_tower_exact_lim}`). -/
noncomputable def middleLimOneLinearEquiv : T.middleTower.limOne ≃ₗ[ℤ] (pPowTorsionTower B
    p).limOne := by
  refine LinearEquiv.ofBijective (ModuleTower.limOneMap T.betaTowerHom) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hexact := ModuleTower.exact_limOneMap T.exact_iotaTowerHom_betaTowerHom
      T.betaTowerHom_app_surjective
    obtain ⟨y, rfl⟩ := (hexact x).mp hx
    have hsub : Subsingleton (pPowQuotientTower A p).limOne :=
      pPowQuotientTower_subsingleton_limOne A p
    rw [hsub.elim y 0, map_zero]
  · exact ModuleTower.limOneMap_surjective T.betaTowerHom_app_surjective

end BocksteinTower

/-- Canonical comparison homomorphism `A →ₗ[ℤ] lim E_m` (`\label{def:ak_bockstein_tower}`). -/
noncomputable def bocksteinToMiddleLim {A B : Type u} [AddCommGroup A] [AddCommGroup B] {p : ℕ} (T
    : BocksteinTower A B p) : A →ₗ[ℤ] T.middleTower.lim :=
  ModuleTower.limMap T.iotaTowerHom ∘ₗ bocksteinToLimPPowQuotient A p

/-- Kernel `ker (A → lim E_m) = ⨅ m, p^m A` (`\label{prop:ak_bockstein_tower_exact_lim}`). -/
theorem bocksteinToMiddleLim_ker {A B : Type u} [AddCommGroup A] [AddCommGroup B] {p : ℕ} (T :
    BocksteinTower A B p) : LinearMap.ker (bocksteinToMiddleLim T) = ⨅ m : ℕ,
    bocksteinPPowSubmodule A p m := by
  rw [← bocksteinToLimPPowQuotient_ker]
  ext a
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  refine ⟨fun ha ↦ T.iotaLimMap_injective ?_, fun ha ↦ ?_⟩
  · have ha' : ModuleTower.limMap T.iotaTowerHom (bocksteinToLimPPowQuotient A p a) = 0 := ha
    exact ha'.trans (map_zero (ModuleTower.limMap T.iotaTowerHom)).symm
  · change ModuleTower.limMap T.iotaTowerHom (bocksteinToLimPPowQuotient A p a) = 0
    rw [ha, map_zero]

end BocksteinStructures

/-! ### 4. Bounded $p$-primary torsion, Quillen finite generation, and pro-zero vanishing -/

section ProZeroTorsion

/-- Order homomorphism `m ↦ B[p^m]` (`\label{lem:ak_module_finite_bounded_ptorsion}`). -/
def pPowTorsionOrderHom (B : Type u) [AddCommGroup B] (p : ℕ) : ℕ →o Submodule ℤ B where
  toFun := pPowTorsion B p
  monotone' := pPowTorsion_monotone B p

/-- Noetherian uniform $p$-torsion exponent (`\label{lem:ak_module_finite_bounded_ptorsion}`). -/
theorem bockstein_exists_pPowTorsion_exponent_of_isNoetherian (B : Type u) [AddCommGroup B]
    [IsNoetherian ℤ B] (p : ℕ) : ∃ e₀ : ℕ, ∀ b : B, (∃ k : ℕ, (p ^ k) • b = 0) → (p ^ e₀) • b = 0
    := by
  obtain ⟨e₀, he₀⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherian ℤ B›
    (pPowTorsionOrderHom B p)
  refine ⟨e₀, fun b ⟨k, hk⟩ ↦ ?_⟩
  have hmem : b ∈ pPowTorsion B p k := (pPowTorsion_mem_iff B).mpr hk
  rcases le_total k e₀ with hle | hge
  · exact (pPowTorsion_mem_iff B).mp (pPowTorsion_monotone B p hle hmem)
  · have heq : pPowTorsion B p e₀ = pPowTorsion B p k := he₀ k hge
    rw [← heq] at hmem
    exact (pPowTorsion_mem_iff B).mp hmem

/-- `[Module.Finite ℤ B]` bounds $p$-torsion (`\label{lem:ak_module_finite_bounded_ptorsion}`). -/
theorem bockstein_exists_pPowTorsion_exponent_of_moduleFinite (B : Type u) [AddCommGroup B]
    [Module.Finite ℤ B] (p : ℕ) : ∃ e₀ : ℕ, ∀ b : B, (∃ k : ℕ, (p ^ k) • b = 0) → (p ^ e₀) • b = 0
    := by
  have hfg : (⊤ : Submodule ℤ B).FG := Module.Finite.fg_top
  have _ : IsNoetherian ℤ B := isNoetherian_top_iff.mp (isNoetherian_of_fg_of_noetherian ⊤ hfg)
  exact bockstein_exists_pPowTorsion_exponent_of_isNoetherian B p

/-- Vanishing of `B[p^(m + e₀)] →ₗ[ℤ] B[p^m]` (`\label{thm:ak_ptorsion_tower_prozero}`). -/
theorem pPowTorsionMul_eq_zero_of_exponent {B : Type u} [AddCommGroup B] {p e₀ : ℕ} (he₀ : ∀ b :
    B, (∃ k : ℕ, (p ^ k) • b = 0) → (p ^ e₀) • b = 0) (m : ℕ) : pPowTorsionMul B p
    (Nat.le_add_right m e₀) = 0 := by
  ext x
  rw [pPowTorsionMul_coe_apply, Nat.add_sub_cancel_left, LinearMap.zero_apply,
    ZeroMemClass.coe_zero]
  exact he₀ x.1 ⟨m + e₀, (pPowTorsion_mem_iff B).mp x.2⟩

/-- Bounded $p$-torsion implies `IsProZero` (`\label{thm:ak_ptorsion_tower_prozero}`). -/
theorem isProZero_pPowTorsionTower_of_bounded {B : Type u} [AddCommGroup B] {p : ℕ} (hB : ∃ e₀ :
    ℕ, ∀ b : B, (∃ k : ℕ, (p ^ k) • b = 0) → (p ^ e₀) • b = 0) : (pPowTorsionTower B p).IsProZero
    := by
  obtain ⟨e₀, he₀⟩ := hB
  rw [ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero]
  refine fun m ↦ ⟨m + e₀, Nat.le_add_right m e₀, ?_⟩
  rw [pPowTorsionTower_transitionOfLE]
  exact pPowTorsionMul_eq_zero_of_exponent he₀ m

/-- Bounded $p$-torsion gives `lim B[p^m] = ⊥` (`\label{thm:ak_ptorsion_tower_prozero}`). -/
theorem pTorsionTower_lim_eq_bot_of_bounded {B : Type u} [AddCommGroup B] {p : ℕ} (hB : ∃ e₀ : ℕ,
    ∀ b : B, (∃ k : ℕ, (p ^ k) • b = 0) → (p ^ e₀) • b = 0) : (pPowTorsionTower B p).lim = ⊥ :=
  ModuleTower.lim_eq_bot_of_isProZero (isProZero_pPowTorsionTower_of_bounded hB)

/-- Bounded $p$-torsion kills `lim¹ B[p^m]` (`\label{thm:ak_ptorsion_tower_prozero}`). -/
theorem pTorsionTower_subsingleton_limOne_of_bounded {B : Type u} [AddCommGroup B] {p : ℕ} (hB : ∃
    e₀ : ℕ, ∀ b : B, (∃ k : ℕ, (p ^ k) • b = 0) → (p ^ e₀) • b = 0) : Subsingleton
    (pPowTorsionTower B p).limOne :=
  ModuleTower.subsingleton_limOne_of_isProZero (isProZero_pPowTorsionTower_of_bounded hB)

/-- `[Module.Finite ℤ B]` implies `IsProZero` (`\label{thm:ak_ptorsion_tower_prozero}`). -/
theorem isProZero_pPowTorsionTower (B : Type u) [AddCommGroup B] [Module.Finite ℤ B] (p : ℕ) :
    (pPowTorsionTower B p).IsProZero :=
  isProZero_pPowTorsionTower_of_bounded (bockstein_exists_pPowTorsion_exponent_of_moduleFinite B p)

/-- For `[Module.Finite ℤ B]`, `lim B[p^m] = ⊥` (`\label{thm:ak_ptorsion_tower_prozero}`). -/
theorem pTorsionTower_lim_eq_bot (B : Type u) [AddCommGroup B] [Module.Finite ℤ B] (p : ℕ) :
    (pPowTorsionTower B p).lim = ⊥ :=
  ModuleTower.lim_eq_bot_of_isProZero (isProZero_pPowTorsionTower B p)

/-- For `[Module.Finite ℤ B]`, `lim¹ B[p^m]` vanishes (`\label{thm:ak_ptorsion_tower_prozero}`). -/
theorem pTorsionTower_subsingleton_limOne (B : Type u) [AddCommGroup B] [Module.Finite ℤ B] (p :
    ℕ) : Subsingleton (pPowTorsionTower B p).limOne :=
  ModuleTower.subsingleton_limOne_of_isProZero (isProZero_pPowTorsionTower B p)

end ProZeroTorsion

/-! ### 5. Projective-limit isomorphism across Bockstein towers -/

section BocksteinLimitIso

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {p : ℕ}

/-- Explicit thread annihilation along a `BocksteinTower`: if `e₀` bounds the $p$-primary torsion
exponent of `B`, then for every compatible thread `e ∈ T.middleTower.lim` and level `m`,
`beta_m(e_m) = p ^ e₀ • beta_{m + e₀}(e_{m + e₀}) = 0`
(`\label{thm:ak_bockstein_lim_equiv_bounded}`). -/
theorem BocksteinTower.beta_coord_eq_zero_of_exponent (T : BocksteinTower A B p) {e₀ : ℕ} (he₀ : ∀
    b : B, (∃ k : ℕ, (p ^ k) • b = 0) → (p ^ e₀) • b = 0) (e : T.middleTower.lim) (m : ℕ) :
    (T.level m).beta ((e : T.middleTower.Product) m) = 0 := by
  let em : (T.level m).carrier := (e : T.middleTower.Product) m
  let em' : (T.level (m + e₀)).carrier := (e : T.middleTower.Product) (m + e₀)
  have hcompat : T.transitionOfLE (Nat.le_add_right m e₀) em' = em :=
    T.middleTower.transitionOfLE_coe_lim e (Nat.le_add_right m e₀)
  change (T.level m).beta em = 0
  rw [← hcompat, T.comm_beta_of_le (Nat.le_add_right m e₀) em',
    pPowTorsionMul_eq_zero_of_exponent he₀ m, LinearMap.zero_apply]

/-- Bijectivity of `limMap T.iotaTowerHom : lim (A / p^m A) →ₗ[ℤ] lim E_m` under bounded
$p$-primary torsion exponent on `B`: injectivity holds levelwise, and surjectivity lifts each
thread `(e_m)` compatibly once `beta_m(e_m) = 0` (`\label{thm:ak_bockstein_lim_equiv_bounded}`).
-/
theorem BocksteinTower.limMap_iota_bijective_of_bounded (T : BocksteinTower A B p) (hB : ∃ e₀ : ℕ,
    ∀ b : B, (∃ k : ℕ, (p ^ k) • b = 0) → (p ^ e₀) • b = 0) : Function.Bijective
    (ModuleTower.limMap T.iotaTowerHom) := by
  refine ⟨T.iotaLimMap_injective, fun e ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := hB
  let eFn (m : ℕ) : (T.level m).carrier := (e : T.middleTower.Product) m
  have hzero (m : ℕ) : (T.level m).beta (eFn m) = 0 := T.beta_coord_eq_zero_of_exponent he₀ e m
  let aFn (m : ℕ) : pPowQuotient A p m := (T.level m).liftOfBetaEqZero (eFn m) (hzero m)
  let a : (pPowQuotientTower A p).Product := aFn
  have ha_lim : a ∈ (pPowQuotientTower A p).lim := by
    rw [ModuleTower.mem_lim]
    intro m
    refine (T.level m).iota_injective ?_
    have htr : (pPowQuotientTower A p).transition m (a (m + 1)) =
        pPowQuotientReduce A p (Nat.le_succ m) (aFn (m + 1)) :=
      LinearMap.congr_fun (pPowQuotientTower_transition A p m) (a (m + 1))
    rw [htr]
    change (T.level m).iota (pPowQuotientReduce A p (Nat.le_succ m) (aFn (m + 1))) =
      (T.level m).iota (aFn m)
    rw [← T.comm_iota m (aFn (m + 1))]
    dsimp only [aFn]
    rw [(T.level (m + 1)).iota_liftOfBetaEqZero, (T.level m).iota_liftOfBetaEqZero]
    have hstep : T.middleTower.transition m ((e : T.middleTower.Product) (m + 1)) =
        (e : T.middleTower.Product) m :=
      T.middleTower.transition_coe_lim_succ e m
    have htr_mid : T.transition m (eFn (m + 1)) =
        T.middleTower.transition m ((e : T.middleTower.Product) (m + 1)) :=
      (LinearMap.congr_fun (T.middleTower_transition m) (eFn (m + 1))).symm
    exact htr_mid.trans hstep
  refine ⟨⟨a, ha_lim⟩, Subtype.ext (funext fun m ↦ ?_)⟩
  rw [ModuleTower.coe_limMap_apply, ModuleTower.productMap_apply]
  exact (T.level m).iota_liftOfBetaEqZero (eFn m) (hzero m)

/-- Bounded-torsion `lim (A / p^m) ≃ₗ[ℤ] lim E_m` (`\label{thm:ak_bockstein_lim_equiv_bounded}`). -/
noncomputable def bocksteinLimLinearEquivOfBounded (T : BocksteinTower A B p) (hB : ∃ e₀ : ℕ, ∀ b
    : B, (∃ k : ℕ, (p ^ k) • b = 0) → (p ^ e₀) • b = 0) : (pPowQuotientTower A p).lim ≃ₗ[ℤ]
    T.middleTower.lim :=
  LinearEquiv.ofBijective (ModuleTower.limMap T.iotaTowerHom)
    (T.limMap_iota_bijective_of_bounded hB)

/-- Bounded-torsion `lim (A / p^m) ≃+ lim E_m` (`\label{thm:ak_bockstein_lim_equiv_bounded}`). -/
noncomputable def bocksteinLimAddEquivOfBounded (T : BocksteinTower A B p) (hB : ∃ e₀ : ℕ, ∀ b :
    B, (∃ k : ℕ, (p ^ k) • b = 0) → (p ^ e₀) • b = 0) : (pPowQuotientTower A p).lim ≃+
    T.middleTower.lim :=
  (bocksteinLimLinearEquivOfBounded T hB).toAddEquiv

/-- Bounded-torsion vanishing of `lim¹ E_m` (`\label{thm:ak_bockstein_lim_equiv_bounded}`). -/
theorem bockstein_subsingleton_limOne_middleTower_of_bounded (T : BocksteinTower A B p) (hB : ∃ e₀
    : ℕ, ∀ b : B, (∃ k : ℕ, (p ^ k) • b = 0) → (p ^ e₀) • b = 0) : Subsingleton
    T.middleTower.limOne := by
  have _ : Subsingleton (pPowTorsionTower B p).limOne :=
    pTorsionTower_subsingleton_limOne_of_bounded hB
  exact T.middleLimOneLinearEquiv.toEquiv.subsingleton

/-- Equivalence `lim (A / p^m) ≃ₗ[ℤ] lim E_m` (`\label{cor:ak_bockstein_lim_equiv_finite}`). -/
noncomputable def bocksteinLimLinearEquiv [Module.Finite ℤ B] (T : BocksteinTower A B p) :
    (pPowQuotientTower A p).lim ≃ₗ[ℤ] T.middleTower.lim :=
  bocksteinLimLinearEquivOfBounded T
    (bockstein_exists_pPowTorsion_exponent_of_moduleFinite B p)

/-- Quillen–Bockstein `lim (A / p^m) ≃+ lim E_m` (`\label{cor:ak_bockstein_lim_equiv_finite}`). -/
noncomputable def bocksteinLimAddEquiv [Module.Finite ℤ B] (T : BocksteinTower A B p) :
    (pPowQuotientTower A p).lim ≃+ T.middleTower.lim := (bocksteinLimLinearEquiv T).toAddEquiv

/-- Forward evaluation of `bocksteinLimAddEquiv T` agrees with `limMap T.iotaTowerHom`. -/
theorem bocksteinLimAddEquiv_apply [Module.Finite ℤ B] (T : BocksteinTower A B p) (x :
    (pPowQuotientTower A p).lim) : bocksteinLimAddEquiv T x = ModuleTower.limMap T.iotaTowerHom x
    :=
  LinearEquiv.ofBijective_apply (f := ModuleTower.limMap T.iotaTowerHom)
    (hf := T.limMap_iota_bijective_of_bounded
      (bockstein_exists_pPowTorsion_exponent_of_moduleFinite B p)) x

/-- `lim¹ E_m` vanishes for `[Module.Finite ℤ B]` (`\label{cor:ak_bockstein_lim_equiv_finite}`). -/
theorem bockstein_subsingleton_limOne_middleTower [Module.Finite ℤ B] (T : BocksteinTower A B p) :
    Subsingleton T.middleTower.limOne :=
  bockstein_subsingleton_limOne_middleTower_of_bounded T
    (bockstein_exists_pPowTorsion_exponent_of_moduleFinite B p)

end BocksteinLimitIso

/-! ### 6. Concrete ground producers: split, prime-power, coprime mixed, and non-split -/

section GroundProducers

/-- Split `BocksteinExtension` `(A / p^m) × B[p^m]` (`\label{def:ak_split_bockstein_producer}`). -/
def BocksteinExtension.split (A B : Type u) [AddCommGroup A] [AddCommGroup B] (p m : ℕ) :
    BocksteinExtension A B p m where
  carrier := pPowQuotient A p m × pPowTorsion B p m
  iota := LinearMap.inl ℤ (pPowQuotient A p m) (pPowTorsion B p m)
  beta := LinearMap.snd ℤ (pPowQuotient A p m) (pPowTorsion B p m)
  iota_injective _ _ h := congrArg Prod.fst h
  exact_iota_beta z := by
    refine ⟨fun hz ↦ ⟨z.1, Prod.ext rfl hz.symm⟩, ?_⟩
    rintro ⟨x, rfl⟩
    rfl
  beta_surjective y := ⟨(0, y), rfl⟩
  nsmul_eq_zero z :=
    Prod.ext (pPowQuotient_nsmul_eq_zero A p m z.1) (pPowTorsion_nsmul_eq_zero B p m z.2)

/-- Canonical split `BocksteinTower` across `m : ℕ` (`\label{def:ak_split_bockstein_producer}`). -/
def BocksteinTower.split (A B : Type u) [AddCommGroup A] [AddCommGroup B] (p : ℕ) : BocksteinTower
    A B p where
  level m := BocksteinExtension.split A B p m
  transition m :=
    LinearMap.prodMap (pPowQuotientReduce A p (Nat.le_succ m))
      (pPowTorsionMul B p (Nat.le_succ m))
  comm_iota m _ := Prod.ext rfl (map_zero (pPowTorsionMul B p (Nat.le_succ m)))
  comm_beta _ _ := rfl

/-! #### Producer 1: Rank-one torsion-free pair `(A = ℤ, B = PUnit)` -/

/-- Producer 1 (level `m`) on `(ℤ, PUnit)` (`\label{prop:ak_ground_producers}`). -/
def bocksteinIntZeroExtension (p m : ℕ) : BocksteinExtension ℤ PUnit p m :=
  BocksteinExtension.split ℤ PUnit p m

/-- Producer 1 (tower) on `(ℤ, PUnit)` (`\label{prop:ak_ground_producers}`). -/
def bocksteinIntZeroTower (p : ℕ) : BocksteinTower ℤ PUnit p := BocksteinTower.split ℤ PUnit p

/-- Projective-limit additive equivalence for `bocksteinIntZeroTower p`. -/
noncomputable def bocksteinIntZeroLimAddEquiv (p : ℕ) : (pPowQuotientTower ℤ p).lim ≃+
    (bocksteinIntZeroTower p).middleTower.lim :=
  bocksteinLimAddEquiv (bocksteinIntZeroTower p)

/-- Trivial kernel of `ℤ → lim E_m` for `1 < p` (`\label{prop:ak_ground_producers}`). -/
theorem bocksteinIntZero_ker_toMiddleLim {p : ℕ} (hp : 1 < p) : LinearMap.ker
    (bocksteinToMiddleLim (bocksteinIntZeroTower p)) = ⊥ := by
  rw [bocksteinToMiddleLim_ker, eq_bot_iff]
  intro n hn
  rw [Submodule.mem_bot]
  by_contra hn0
  have hp_not_unit : ¬ IsUnit (p : ℤ) := by
    intro hu
    have htabs : (p : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hu
    omega
  obtain ⟨k, hk⟩ :=
    Int.finiteMultiplicity_iff.mpr ⟨mt Int.isUnit_iff_natAbs_eq.mpr hp_not_unit, hn0⟩
  have hmem : n ∈ bocksteinPPowSubmodule ℤ p (k + 1) :=
    (Submodule.mem_iInf (bocksteinPPowSubmodule ℤ p)).mp hn (k + 1)
  obtain ⟨x, hx⟩ := (bocksteinPPowSubmodule_mem_iff ℤ).mp hmem
  have hdvd : (p : ℤ) ^ (k + 1) ∣ n := ⟨x, by
    have hx' : ((p ^ (k + 1) : ℕ) : ℤ) * x = n := by simpa [nsmul_eq_mul] using hx
    rw [Nat.cast_pow] at hx'
    exact hx'.symm⟩
  exact hk hdvd

/-! #### Producer 2: Finite prime-power torsion pair `(A = ℤ, B = ZMod (p ^ k))` -/

/-- Producer 2 (level `m`) on `(ℤ, ZMod (p^k))` (`\label{prop:ak_ground_producers}`). -/
def bocksteinIntZModPowExtension (p k m : ℕ) : BocksteinExtension ℤ (ZMod (p ^ k)) p m :=
  BocksteinExtension.split ℤ (ZMod (p ^ k)) p m

/-- Producer 2 (tower) on `(ℤ, ZMod (p^k))` (`\label{prop:ak_ground_producers}`). -/
def bocksteinIntZModPowTower (p k : ℕ) : BocksteinTower ℤ (ZMod (p ^ k)) p :=
  BocksteinTower.split ℤ (ZMod (p ^ k)) p

/-- Every element of `ZMod (p ^ k)` is killed by `p ^ k`. -/
theorem pPowTorsion_zmodPow_self (p k : ℕ) : pPowTorsion (ZMod (p ^ k)) p k = ⊤ := by
  ext x
  rw [pPowTorsion_mem_iff]
  refine ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ ?_⟩
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Nonzero 1-step torsion map on `ZMod (p^2)` (`\label{prop:ak_ground_producers}`). -/
theorem pPowTorsionMul_zmodSq_ne_zero {p : ℕ} (hp : 1 < p) : pPowTorsionMul (ZMod (p ^ 2)) p
    (Nat.le_succ 1) ≠ 0 := by
  intro hzero
  let u : pPowTorsion (ZMod (p ^ 2)) p 2 :=
    ⟨(1 : ZMod (p ^ 2)), by
      rw [pPowTorsion_zmodPow_self]
      exact Submodule.mem_top⟩
  have hu : pPowTorsionMul (ZMod (p ^ 2)) p (Nat.le_succ 1) u = 0 := by
    rw [hzero, LinearMap.zero_apply]
  have hval : ((p : ℕ) : ZMod (p ^ 2)) = 0 := by
    have hcoe := congrArg Subtype.val hu
    rw [pPowTorsionMul_succ_coe_apply, nsmul_eq_mul, mul_one, ZeroMemClass.coe_zero] at hcoe
    exact hcoe
  have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hval
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one hp) hdvd
  have hlt : p < p ^ 2 := by
    simpa [pow_one] using Nat.pow_lt_pow_right hp (by decide : 1 < 2)
  exact Nat.lt_irrefl p (Nat.lt_of_lt_of_le hlt hle)

/-- Every `k`-step torsion map on `ZMod (p^k)` vanishes (`\label{prop:ak_ground_producers}`). -/
theorem pPowTorsionMul_zmodPow_eq_zero_add (p k m : ℕ) : pPowTorsionMul (ZMod (p ^ k)) p
    (Nat.le_add_right m k) = 0 := by
  refine pPowTorsionMul_eq_zero_of_exponent (fun b _ ↦ ?_) m
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Projective-limit additive isomorphism killing the finite `ZMod (p ^ k)`-torsion in
`bocksteinIntZModPowTower p k`. -/
noncomputable def bocksteinIntZModPowLimAddEquiv (p k : ℕ) : (pPowQuotientTower ℤ p).lim ≃+
    (bocksteinIntZModPowTower p k).middleTower.lim :=
  let _ : Module.Finite ℤ (ZMod (p ^ k)) :=
    Module.Finite.of_surjective (Algebra.linearMap ℤ (ZMod (p ^ k))) ZMod.intCast_surjective
  bocksteinLimAddEquiv (bocksteinIntZModPowTower p k)

/-! #### Producer 3: Mixed finitely generated pair `(A = ℤ × ZMod q, B = ℤ × ZMod p)` -/

/-- Producer 3 (level `m`) on `(ℤ × ZMod q, ℤ × ZMod p)` (`\label{prop:ak_ground_producers}`). -/
def bocksteinCoprimeMixedExtension (p q m : ℕ) : BocksteinExtension (ℤ × ZMod q) (ℤ × ZMod p) p m :=
  BocksteinExtension.split (ℤ × ZMod q) (ℤ × ZMod p) p m

/-- Producer 3 (tower) on `(ℤ × ZMod q, ℤ × ZMod p)` (`\label{prop:ak_ground_producers}`). -/
def bocksteinCoprimeMixedTower (p q : ℕ) : BocksteinTower (ℤ × ZMod q) (ℤ × ZMod p) p :=
  BocksteinTower.split (ℤ × ZMod q) (ℤ × ZMod p) p

/-- Projective-limit additive isomorphism for `bocksteinCoprimeMixedTower p q`. -/
noncomputable def bocksteinCoprimeMixedLimAddEquiv (p q : ℕ) : (pPowQuotientTower (ℤ × ZMod q)
    p).lim ≃+ (bocksteinCoprimeMixedTower p q).middleTower.lim :=
  let _ : Module.Finite ℤ (ZMod p) :=
    Module.Finite.of_surjective (Algebra.linearMap ℤ (ZMod p)) ZMod.intCast_surjective
  bocksteinLimAddEquiv (bocksteinCoprimeMixedTower p q)

/-- **Prime-to-$p$ torsion annihilation in the $p$-adic Bockstein limit**: for distinct primes `p`
and `q`, every prime-to-$p$ torsion element `(0, y) : ℤ × ZMod q` lies in
`ker (bocksteinToMiddleLim (bocksteinCoprimeMixedTower p q))`, whereas `(1, 0)` does not
(`\label{prop:ak_ground_producers}`). -/
theorem bocksteinCoprimeMixed_torsion_mem_ker {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠
    q) (y : ZMod q) : ((0 : ℤ), y) ∈ LinearMap.ker (bocksteinToMiddleLim
    (bocksteinCoprimeMixedTower p q)) ∧ ((1 : ℤ), (0 : ZMod q)) ∉ LinearMap.ker
    (bocksteinToMiddleLim (bocksteinCoprimeMixedTower p q)) := by
  have _ : NeZero q := ⟨hq.ne_zero⟩
  rw [bocksteinToMiddleLim_ker]
  refine ⟨(Submodule.mem_iInf (bocksteinPPowSubmodule (ℤ × ZMod q) p)).mpr fun m ↦ ?_, fun h1 ↦ ?_⟩
  · rw [bocksteinPPowSubmodule_mem_iff]
    have hcop : Nat.Coprime (p ^ m) q := ((Nat.coprime_primes hp hq).mpr hpq).pow_left m
    let u : (ZMod q)ˣ := ZMod.unitOfCoprime (p ^ m) hcop
    refine ⟨(0, (↑u⁻¹ : ZMod q) * y), Prod.ext (nsmul_zero (p ^ m)) ?_⟩
    change (p ^ m) • ((↑u⁻¹ : ZMod q) * y) = y
    rw [nsmul_eq_mul, ← ZMod.coe_unitOfCoprime (p ^ m) hcop]
    change (u : ZMod q) * ((↑u⁻¹ : ZMod q) * y) = y
    rw [← mul_assoc, Units.mul_inv, one_mul]
  · have hmem1 : ((1 : ℤ), (0 : ZMod q)) ∈ bocksteinPPowSubmodule (ℤ × ZMod q) p 1 :=
      (Submodule.mem_iInf (bocksteinPPowSubmodule (ℤ × ZMod q) p)).mp h1 1
    obtain ⟨⟨z, _⟩, hz⟩ := (bocksteinPPowSubmodule_mem_iff (ℤ × ZMod q)).mp hmem1
    have hz1 : (p : ℤ) * z = 1 := by
      have hfst := congrArg Prod.fst hz
      simpa [pow_one, nsmul_eq_mul] using hfst
    have hunit : IsUnit (p : ℤ) := isUnit_of_dvd_one ⟨z, hz1.symm⟩
    have htabs : (p : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hunit
    have hp1 : 1 < p := hp.one_lt
    omega

/-! #### Producer 4: Genuinely non-split Bockstein extension `ZMod (p ^ 2)` at level `2` -/

/-- Multiplication-by-`p` linear map `ZMod p →ₗ[ℤ] ZMod (p ^ 2)` for `0 < p`, sending `x` to
`x.val * p`. -/
def bocksteinZModMulPMap (p : ℕ) (hp : 0 < p) : ZMod p →ₗ[ℤ] ZMod (p ^ 2) :=
  AddMonoidHom.toIntLinearMap
    { toFun x := ((x.val * p : ℕ) : ZMod (p ^ 2))
      map_zero' := by
        have _ : NeZero p := ⟨Nat.ne_of_gt hp⟩
        rw [ZMod.val_zero, Nat.zero_mul, Nat.cast_zero]
      map_add' x y := by
        have _ : NeZero p := ⟨Nat.ne_of_gt hp⟩
        have hdiv : p * ((x.val + y.val) / p) + (x.val + y.val) % p = x.val + y.val :=
          Nat.div_add_mod (x.val + y.val) p
        have hmul : (x.val + y.val) * p =
            p ^ 2 * ((x.val + y.val) / p) + ((x + y).val * p) := by
          rw [ZMod.val_add]
          calc
            (x.val + y.val) * p
              = (p * ((x.val + y.val) / p) + (x.val + y.val) % p) * p := by rw [hdiv]
            _ = p ^ 2 * ((x.val + y.val) / p) + (x.val + y.val) % p * p := by ring
        have hcast : (((x.val + y.val) * p : ℕ) : ZMod (p ^ 2)) =
            (((x + y).val * p : ℕ) : ZMod (p ^ 2)) := by
          rw [hmul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        rw [← hcast, Nat.add_mul, Nat.cast_add] }

/-- Ground producer 4: genuinely **non-split** `BocksteinExtension` on `(A = ZMod p, B = ZMod p)`
at level `2` with middle carrier `ZMod (p ^ 2)` (`\label{prop:ak_ground_producers}`). -/
def bocksteinNonSplitZModSqExtension (p : ℕ) (hp : 0 < p) : BocksteinExtension (ZMod p) (ZMod p) p
    2 where
  carrier := ZMod (p ^ 2)
  iota :=
    Submodule.liftQ (bocksteinPPowSubmodule (ZMod p) p 2) (bocksteinZModMulPMap p hp) <| by
      intro x hx
      obtain ⟨y, rfl⟩ := (bocksteinPPowSubmodule_mem_iff (ZMod p)).mp hx
      have hy0 : (p ^ 2) • y = 0 := by
        rw [nsmul_eq_mul, sq, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
      rw [hy0, LinearMap.mem_ker, map_zero]
  beta :=
    { toFun z := ⟨ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) z, by
        rw [pPowTorsion_mem_iff, nsmul_eq_mul]
        have hcast0 : ((p ^ 2 : ℕ) : ZMod p) = 0 := by
          rw [sq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
        rw [hcast0, zero_mul]⟩
      map_add' x y := Subtype.ext (map_add _ x y)
      map_smul' r x := Subtype.ext (map_zsmul _ r x) }
  iota_injective := by
    have _ : NeZero p := ⟨Nat.ne_of_gt hp⟩
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨x, rfl⟩ := pPowQuotientMk_surjective (ZMod p) p 2 q
    change bocksteinZModMulPMap p hp x = 0 at hq
    have hdvd : p ^ 2 ∣ x.val * p := (ZMod.natCast_eq_zero_iff (x.val * p) (p ^ 2)).mp hq
    have hdvd' : p * p ∣ x.val * p := by rwa [sq] at hdvd
    have hpdvd : p ∣ x.val := (Nat.mul_dvd_mul_iff_right hp).mp hdvd'
    have hval0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hpdvd (ZMod.val_lt x)
    rw [(ZMod.val_eq_zero x).mp hval0, map_zero]
  exact_iota_beta z := by
    have _ : NeZero p := ⟨Nat.ne_of_gt hp⟩
    have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Nat.ne_of_gt hp)⟩
    refine ⟨fun hz ↦ ?_, ?_⟩
    · have hcast : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) z = 0 :=
        congrArg Subtype.val hz
      have hz_eq : ((z.val : ℕ) : ZMod (p ^ 2)) = z := ZMod.natCast_zmod_val z
      rw [← hz_eq, ZMod.castHom_apply,
        ZMod.cast_natCast (dvd_pow_self p (by decide : 2 ≠ 0))] at hcast
      obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff z.val p).mp hcast
      have hklt : k < p := by
        have hzlt : z.val < p * p := by simpa [sq] using ZMod.val_lt z
        rw [hk] at hzlt
        exact Nat.lt_of_mul_lt_mul_left hzlt
      refine ⟨pPowQuotientMk (ZMod p) p 2 (k : ZMod p), ?_⟩
      change (((k : ZMod p).val * p : ℕ) : ZMod (p ^ 2)) = z
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hklt, mul_comm k p, ← hk, hz_eq]
    · rintro ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := pPowQuotientMk_surjective (ZMod p) p 2 q
      apply Subtype.ext
      change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
        (((x.val * p : ℕ) : ZMod (p ^ 2))) = 0
      rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self p (by decide : 2 ≠ 0)),
        Nat.cast_mul, ZMod.natCast_self, mul_zero]
  beta_surjective y := by
    have _ : NeZero p := ⟨Nat.ne_of_gt hp⟩
    refine ⟨((y.1.val : ℕ) : ZMod (p ^ 2)), Subtype.ext ?_⟩
    change ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      (((y.1.val : ℕ) : ZMod (p ^ 2))) = y.1
    rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self p (by decide : 2 ≠ 0)),
      ZMod.natCast_zmod_val]
  nsmul_eq_zero z := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- **Non-splitting theorem**: for `1 < p`, `bocksteinNonSplitZModSqExtension` is NOT additively
isomorphic to the split extension `(ZMod p / p^2) × (ZMod p)[p^2]`
(`\label{prop:ak_ground_producers}`). -/
theorem bocksteinNonSplitZModSq_not_split {p : ℕ} (hp : 1 < p) : ¬ Nonempty
    ((bocksteinNonSplitZModSqExtension p (Nat.lt_trans Nat.zero_lt_one hp)).carrier ≃+
    (BocksteinExtension.split (ZMod p) (ZMod p) p 2).carrier) := by
  change ¬ Nonempty (ZMod (p ^ 2) ≃+ (pPowQuotient (ZMod p) p 2 × pPowTorsion (ZMod p) p 2))
  rintro ⟨e⟩
  rcases hpair : e (1 : ZMod (p ^ 2)) with ⟨u, v⟩
  have hu0 : p • u = 0 := by
    obtain ⟨a, rfl⟩ := pPowQuotientMk_surjective (ZMod p) p 2 u
    rw [← map_nsmul]
    have ha : p • a = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [ha, map_zero]
  have hv0 : p • v = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul]
  have hkill : p • e (1 : ZMod (p ^ 2)) = 0 := by
    rw [hpair]
    exact Prod.ext hu0 hv0
  have hz1 : p • (1 : ZMod (p ^ 2)) = 0 :=
    e.injective ((map_nsmul e p 1).trans (hkill.trans (map_zero e).symm))
  have hp0 : ((p : ℕ) : ZMod (p ^ 2)) = 0 := by simpa [nsmul_eq_mul] using hz1
  have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp0
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one hp) hdvd
  have hlt : p < p ^ 2 := by
    simpa [pow_one] using Nat.pow_lt_pow_right hp (by decide : 1 < 2)
  exact Nat.lt_irrefl p (Nat.lt_of_lt_of_le hlt hle)

end GroundProducers

/-! ### 7. Sharpness counterexamples: unbounded direct sums and divisible Prüfer threads -/

section SharpnessCounterexamples

/-! #### Counterexample 1: Unbounded pure $p$-torsion direct sum `⨁_{k : ℕ} ZMod (p ^ (k + 1))` -/

/-- Direct sum `Π₀ k : ℕ, ZMod (p ^ (k + 1))` of cyclic $p$-groups of unbounded exponent
(`\label{thm:ak_sharpness_direct_sum}`). -/
abbrev bocksteinUnboundedDirectSum (p : ℕ) : Type := Π₀ k : ℕ, ZMod (p ^ (k + 1))

/-- Every element of `bocksteinUnboundedDirectSum p` is $p$-primary torsion
(`\label{thm:ak_sharpness_direct_sum}`). -/
theorem bocksteinUnboundedDirectSum_is_ptorsion (p : ℕ) (b : bocksteinUnboundedDirectSum p) : ∃ k
    : ℕ, (p ^ k) • b = 0 := by
  classical
  let K : ℕ := b.support.sup fun i ↦ i + 1
  refine ⟨K, DFinsupp.ext fun i ↦ ?_⟩
  rw [DFinsupp.smul_apply, DFinsupp.zero_apply]
  by_cases hi : i ∈ b.support
  · have hle : i + 1 ≤ K := Finset.le_sup (f := fun j ↦ j + 1) hi
    have hpow : p ^ K = p ^ (K - (i + 1)) * p ^ (i + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_smul]
    have hkill : (p ^ (i + 1)) • (b i) = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hkill, smul_zero]
  · rw [DFinsupp.notMem_support_iff.mp hi, smul_zero]

/-- Helper: in `ZMod (p ^ (k + 1))` with `1 < p`, `(p ^ k) • (1 : ZMod (p ^ (k + 1))) ≠ 0`. -/
private theorem zmodPowSucc_nsmul_one_ne_zero {p : ℕ} (hp : 1 < p) (k : ℕ) : (p ^ k) • (1 : ZMod
    (p ^ (k + 1))) ≠ 0 := by
  intro h0
  have hcast : ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) = 0 := by simpa [nsmul_eq_mul] using h0
  have hdvd : p ^ (k + 1) ∣ p ^ k := (ZMod.natCast_eq_zero_iff (p ^ k) (p ^ (k + 1))).mp hcast
  have hle : p ^ (k + 1) ≤ p ^ k := Nat.le_of_dvd (pow_pos (Nat.lt_trans Nat.zero_lt_one hp) k) hdvd
  have hlt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp (Nat.lt_succ_self k)
  exact Nat.lt_irrefl (p ^ k) (Nat.lt_of_lt_of_le hlt hle)

/-- For `1 < p`, `bocksteinUnboundedDirectSum p` has NO uniform $p$-primary torsion exponent `e₀`
(`\label{thm:ak_sharpness_direct_sum}`). -/
theorem bocksteinUnboundedDirectSum_not_bounded_exponent {p : ℕ} (hp : 1 < p) : ¬ ∃ e₀ : ℕ, ∀ b :
    bocksteinUnboundedDirectSum p, (∃ k : ℕ, (p ^ k) • b = 0) → (p ^ e₀) • b = 0 := by
  rintro ⟨e₀, he₀⟩
  classical
  let b : bocksteinUnboundedDirectSum p := DFinsupp.single (β := fun i ↦ ZMod (p ^ (i + 1))) e₀ 1
  have hb_kill : (p ^ e₀) • b = 0 := he₀ b (bocksteinUnboundedDirectSum_is_ptorsion p b)
  have hcoord : ((p ^ e₀) • b) e₀ = 0 := by
    rw [hb_kill, DFinsupp.zero_apply]
  dsimp only [b] at hcoord
  rw [DFinsupp.smul_apply, DFinsupp.single_eq_same] at hcoord
  exact zmodPowSucc_nsmul_one_ne_zero hp e₀ hcoord

/-- For `1 < p`, `bocksteinUnboundedDirectSum p` is NOT finitely generated over `ℤ`
(`\label{thm:ak_sharpness_direct_sum}`). -/
theorem bocksteinUnboundedDirectSum_not_moduleFinite {p : ℕ} (hp : 1 < p) :
    ¬ Module.Finite ℤ (bocksteinUnboundedDirectSum p) := fun hfin ↦
  bocksteinUnboundedDirectSum_not_bounded_exponent hp
    (@bockstein_exists_pPowTorsion_exponent_of_moduleFinite
      (bocksteinUnboundedDirectSum p) _ hfin p)

/-- For `1 < p`, `1 ≤ m`, and `h : m ≤ m'`, `pPowTorsionMul (bocksteinUnboundedDirectSum p) p h`
is nonzero (`\label{thm:ak_sharpness_direct_sum}`). -/
theorem pPowTorsionMul_unboundedDirectSum_ne_zero {p : ℕ} (hp : 1 < p) {m m' : ℕ} (hm : 1 ≤ m) (h
    : m ≤ m') : pPowTorsionMul (bocksteinUnboundedDirectSum p) p h ≠ 0 := by
  intro hzero
  classical
  let k : ℕ := m' - 1
  have hk_succ : k + 1 = m' := Nat.sub_add_cancel (hm.trans h)
  let b : bocksteinUnboundedDirectSum p := DFinsupp.single (β := fun i ↦ ZMod (p ^ (i + 1))) k 1
  have hb_mem : b ∈ pPowTorsion (bocksteinUnboundedDirectSum p) p m' := by
    rw [pPowTorsion_mem_iff]
    refine DFinsupp.ext fun i ↦ ?_
    rw [DFinsupp.smul_apply, DFinsupp.zero_apply]
    dsimp only [b]
    by_cases hik : i = k
    · subst hik
      rw [DFinsupp.single_eq_same, ← hk_succ, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · rw [DFinsupp.single_eq_of_ne hik, smul_zero]
  let u : pPowTorsion (bocksteinUnboundedDirectSum p) p m' := ⟨b, hb_mem⟩
  have himg : pPowTorsionMul (bocksteinUnboundedDirectSum p) p h u = 0 := by
    rw [hzero, LinearMap.zero_apply]
  have hcoord : ((pPowTorsionMul (bocksteinUnboundedDirectSum p) p h u :
      bocksteinUnboundedDirectSum p) k) = 0 := by
    rw [himg, ZeroMemClass.coe_zero, DFinsupp.zero_apply]
  rw [pPowTorsionMul_coe_apply, DFinsupp.smul_apply] at hcoord
  dsimp only [u, b] at hcoord
  rw [DFinsupp.single_eq_same] at hcoord
  have hcast : ((p ^ (m' - m) : ℕ) : ZMod (p ^ (k + 1))) = 0 := by simpa [nsmul_eq_mul] using hcoord
  have hdvd : p ^ (k + 1) ∣ p ^ (m' - m) :=
    (ZMod.natCast_eq_zero_iff (p ^ (m' - m)) (p ^ (k + 1))).mp hcast
  rw [hk_succ] at hdvd
  have hle : p ^ m' ≤ p ^ (m' - m) :=
    Nat.le_of_dvd (pow_pos (Nat.lt_trans Nat.zero_lt_one hp) (m' - m)) hdvd
  have hexp_lt : m' - m < m' := by omega
  have hlt : p ^ (m' - m) < p ^ m' := Nat.pow_lt_pow_right hp hexp_lt
  exact Nat.lt_irrefl (p ^ m') (Nat.lt_of_le_of_lt hle hlt)

/-- **Sharpness of `isProZero_pPowTorsionTower`**: for `1 < p`, the $p$-torsion tower of
`bocksteinUnboundedDirectSum p` is NOT pro-zero (`\label{thm:ak_sharpness_direct_sum}`). -/
theorem pTorsionTower_not_isProZero_unboundedDirectSum {p : ℕ} (hp : 1 < p) : ¬ (pPowTorsionTower
    (bocksteinUnboundedDirectSum p) p).IsProZero := by
  intro hpro
  rw [ModuleTower.isProZero_iff_exists_transitionOfLE_eq_zero] at hpro
  obtain ⟨m', hm', hzero⟩ := hpro 1
  rw [pPowTorsionTower_transitionOfLE] at hzero
  exact pPowTorsionMul_unboundedDirectSum_ne_zero hp le_rfl hm' hzero

/-! #### Counterexample 2: Divisible Prüfer thread in `ℚ / ℤ` breaking limit surjectivity -/

/-- The divisible torsion group `ℚ ⧸ ℤ`, defined as the quotient of `ℚ` by the `ℤ`-submodule image
of `ℤ ↪ ℚ` (`\label{thm:ak_sharpness_divisible_thread}`). -/
abbrev bocksteinRatModInt : Type := ℚ ⧸ LinearMap.range (Algebra.linearMap ℤ ℚ)

/-- Underlying product sequence `m ↦ [((p : ℚ) ^ m)⁻¹]` in `(ℚ ⧸ ℤ)[p ^ m]` for `1 < p`. -/
noncomputable def bocksteinPrueferSeq {p : ℕ} (hp : 1 < p) : (pPowTorsionTower bocksteinRatModInt
    p).Product :=
  fun m ↦ ⟨Submodule.Quotient.mk (((p : ℚ) ^ m)⁻¹), by
    have hpq : (p : ℚ) ^ m ≠ 0 :=
      pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hp)))
    rw [pPowTorsion_mem_iff, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range]
    exact ⟨1, by simp [nsmul_eq_mul, mul_inv_cancel₀ hpq]⟩⟩

/-- Canonical Prüfer-type compatible thread `m ↦ [((p : ℚ) ^ m)⁻¹]` in `lim (ℚ ⧸ ℤ)[p ^ m]` for
`1 < p` (`\label{thm:ak_sharpness_divisible_thread}`). -/
noncomputable def bocksteinPrueferThread {p : ℕ} (hp : 1 < p) : (pPowTorsionTower
    bocksteinRatModInt p).lim :=
  ⟨bocksteinPrueferSeq hp, by
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hp))
    rw [pTorsionTower_mem_lim_iff]
    intro m
    change p • Submodule.Quotient.mk (((p : ℚ) ^ (m + 1))⁻¹) =
      Submodule.Quotient.mk (((p : ℚ) ^ m)⁻¹)
    rw [← Submodule.Quotient.mk_smul]
    congr 1
    rw [nsmul_eq_mul, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hpq, one_mul]⟩

/-- For `1 < p`, `bocksteinPrueferThread hp ≠ 0` (`\label{thm:ak_sharpness_divisible_thread}`). -/
theorem bocksteinPrueferThread_ne_zero {p : ℕ} (hp : 1 < p) : bocksteinPrueferThread hp ≠ 0 := by
  intro h0
  have hcoord1 : ((bocksteinPrueferThread hp :
      (pPowTorsionTower bocksteinRatModInt p).Product) 1).1 = 0 := by
    rw [h0]
    rfl
  change Submodule.Quotient.mk (((p : ℚ) ^ 1)⁻¹) = 0 at hcoord1
  rw [pow_one, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hcoord1
  obtain ⟨z, hz⟩ := hcoord1
  have hzp : (z : ℚ) * (p : ℚ) = 1 := by
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hp))
    have hz' : (z : ℚ) = (p : ℚ)⁻¹ := by simpa using hz
    rw [hz', inv_mul_cancel₀ hpq]
  have hzp_int : z * (p : ℤ) = 1 := by exact_mod_cast hzp
  have htabs : (p : ℤ).natAbs = 1 :=
    Int.isUnit_iff_natAbs_eq.mp (isUnit_of_dvd_one ⟨z, by linarith⟩)
  omega

/-- Nontrivial `lim (ℚ ⧸ ℤ)[p^m]` (`\label{thm:ak_sharpness_divisible_thread}`). -/
theorem pTorsionTower_nontrivial_lim_ratModInt {p : ℕ} (hp : 1 < p) : Nontrivial (pPowTorsionTower
    bocksteinRatModInt p).lim :=
  ⟨bocksteinPrueferThread hp, 0, bocksteinPrueferThread_ne_zero hp⟩

/-- For `1 < p`, `(pPowTorsionTower bocksteinRatModInt p)` is NOT pro-zero
(`\label{thm:ak_sharpness_divisible_thread}`). -/
theorem pTorsionTower_not_isProZero_ratModInt {p : ℕ} (hp : 1 < p) : ¬ (pPowTorsionTower
    bocksteinRatModInt p).IsProZero := by
  intro hpro
  have hbot := ModuleTower.lim_eq_bot_of_isProZero hpro
  have hmem : (bocksteinPrueferThread hp :
      (pPowTorsionTower bocksteinRatModInt p).Product) ∈
      (⊥ : Submodule ℤ (pPowTorsionTower bocksteinRatModInt p).Product) :=
    hbot ▸ (bocksteinPrueferThread hp).2
  exact bocksteinPrueferThread_ne_zero hp (Subtype.ext ((Submodule.mem_bot ℤ).mp hmem))

/-- **Sharpness of `bocksteinLimAddEquiv`**: for `1 < p`, `B = ℚ ⧸ ℤ`, and `A = PUnit`, the
induced projective-limit map `lim (A / p^m A) →ₗ[ℤ] lim E_m` across `BocksteinTower.split` is
**not surjective** (`\label{thm:ak_sharpness_divisible_thread}`). -/
theorem bockstein_not_surjective_limMap_iota_ratModInt {p : ℕ} (hp : 1 < p) : ¬
    Function.Surjective (ModuleTower.limMap (BocksteinTower.split PUnit bocksteinRatModInt
    p).iotaTowerHom) := by
  intro hsurj
  set T := BocksteinTower.split PUnit bocksteinRatModInt p
  obtain ⟨e, he⟩ := T.betaLimMap_surjective (bocksteinPrueferThread hp)
  obtain ⟨a, rfl⟩ := hsurj e
  have hzero : ModuleTower.limMap T.betaTowerHom (ModuleTower.limMap T.iotaTowerHom a) = 0 :=
    T.exact_iotaLimMap_betaLimMap.apply_apply_eq_zero a
  rw [he] at hzero
  exact bocksteinPrueferThread_ne_zero hp hzero

end SharpnessCounterexamples

end AlgebraicKTheory
