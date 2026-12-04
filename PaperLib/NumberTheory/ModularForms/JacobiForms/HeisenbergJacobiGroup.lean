module

public import PaperLib.NumberTheory.ModularForms.SiegelGSp4
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Polarized Heisenberg Group, Full Jacobi Group, and Klingen Embedding

Following Eichler and Zagier (1985, *The Theory of Jacobi Forms*, Chapter I §1 and Chapter II §6),
this module develops the algebraic and geometric group-theoretic foundations of degree-1 Jacobi
forms over commutative rings and on the Siegel-Jacobi domain $\mathbb{H} \times \mathbb{C}$.

## Main declarations

* `JacobiForm.PolarizedHeisenberg`, `JacobiForm.PolarizedHeisenberg.centerEmb`,
  `JacobiForm.PolarizedHeisenberg.ofHeisenbergGroup`,
  `JacobiForm.PolarizedHeisenberg.equivHeisenbergGroup`: the Eichler–Zagier polarized Heisenberg
  group $H^{\mathrm{pol}}(R)$ with multiplication
  $(\lambda_1, \mu_1, \kappa_1) \cdot (\lambda_2, \mu_2, \kappa_2) =
  (\lambda_1 + \lambda_2, \mu_1 + \mu_2, \kappa_1 + \kappa_2 + \lambda_1 \mu_2 - \lambda_2 \mu_1)$,
  its commutator formula, exact characterization of its center over characteristic-zero domains
  (including $\mathbb{Z}$ and $\mathbb{R}$), and its isomorphism with `TauCeti.HeisenbergGroup R`
  when $2$ is invertible.
* `JacobiForm.JacobiGroup`, `JacobiForm.JacobiGroup.ofSL2`,
  `JacobiForm.JacobiGroup.ofHeisenberg`, `JacobiForm.JacobiGroup.projSL2`: the full semidirect
  Jacobi group $\Gamma^J(R) = \mathrm{SL}_2(R) \ltimes H^{\mathrm{pol}}(R)$, its split short exact
  sequence $\ker(\pi_{\mathrm{SL}_2}) = \mathrm{im}(\iota_H)$, normality of the Heisenberg
  subgroup, conjugation formula, and both canonical semidirect factorizations.
* `JacobiForm.jacobiToGSp4`, `JacobiForm.similitude_jacobiToGSp4`,
  `JacobiForm.jacobiToGSp4_injective`, `JacobiForm.exists_notMem_range_jacobiToGSp4_rat`: the
  faithful Klingen symplectic embedding $\Gamma^J(R) \hookrightarrow \mathrm{GSp}_4(R)$ with
  similitude $1$ and proper-subgroup witnesses in $\mathrm{GSp}_4(\mathbb{Q})$ and
  $\mathrm{Sp}_4(\mathbb{Z})$.
* `JacobiForm.jacobiDomAct`, `JacobiForm.jacobiDomAct_mul`,
  `JacobiForm.jacobiDomAct_fix_all_iff`: the left holomorphic action of $\Gamma^J(\mathbb{R})$ on
  $\mathbb{H} \times \mathbb{C}$, its `MulAction` and transitivity instances, and characterization
  of its ineffective kernel as the central subgroup $\{(I_2, 0, 0, \kappa)\}$.
-/

@[expose] public section

open Matrix Matrix.SpecialLinearGroup Subgroup
open scoped commutatorElement MatrixGroups UpperHalfPlane

namespace JacobiForm

/-! ### 1. The Polarized Heisenberg Group -/

/-- The Eichler–Zagier polarized Heisenberg group $H^{\mathrm{pol}}(R)$ over a commutative ring $R$,
consisting of triples $(\lambda, \mu, \kappa) \in R^3$ with multiplication polarized by the
determinant form $\lambda_1 \mu_2 - \lambda_2 \mu_1$
(`\label{def:jacobi-polarized-heisenberg}`). -/
@[ext]
structure PolarizedHeisenberg (R : Type*) where
  /-- First elliptic lattice coordinate $\lambda$. -/
  lam : R
  /-- Second elliptic lattice coordinate $\mu$. -/
  mu : R
  /-- Central phase coordinate $\kappa$. -/
  kap : R
  deriving DecidableEq

namespace PolarizedHeisenberg

section GroupStructure

variable {R : Type*} [CommRing R]

instance : One (PolarizedHeisenberg R) :=
  ⟨⟨0, 0, 0⟩⟩

instance : Inhabited (PolarizedHeisenberg R) :=
  ⟨1⟩

instance : Mul (PolarizedHeisenberg R) :=
  ⟨fun g₁ g₂ ↦
    ⟨g₁.lam + g₂.lam, g₁.mu + g₂.mu,
      g₁.kap + g₂.kap + g₁.lam * g₂.mu - g₂.lam * g₁.mu⟩⟩

instance : Inv (PolarizedHeisenberg R) :=
  ⟨fun g ↦ ⟨-g.lam, -g.mu, -g.kap⟩⟩

@[simp]
theorem one_lam : (1 : PolarizedHeisenberg R).lam = 0 := rfl

@[simp]
theorem one_mu : (1 : PolarizedHeisenberg R).mu = 0 := rfl

@[simp]
theorem one_kap : (1 : PolarizedHeisenberg R).kap = 0 := rfl

@[simp]
theorem mul_lam (g₁ g₂ : PolarizedHeisenberg R) : (g₁ * g₂).lam = g₁.lam + g₂.lam := rfl

@[simp]
theorem mul_mu (g₁ g₂ : PolarizedHeisenberg R) : (g₁ * g₂).mu = g₁.mu + g₂.mu := rfl

@[simp]
theorem mul_kap (g₁ g₂ : PolarizedHeisenberg R) :
    (g₁ * g₂).kap = g₁.kap + g₂.kap + g₁.lam * g₂.mu - g₂.lam * g₁.mu := rfl

@[simp]
theorem inv_lam (g : PolarizedHeisenberg R) : g⁻¹.lam = -g.lam := rfl

@[simp]
theorem inv_mu (g : PolarizedHeisenberg R) : g⁻¹.mu = -g.mu := rfl

@[simp]
theorem inv_kap (g : PolarizedHeisenberg R) : g⁻¹.kap = -g.kap := rfl

/-- Group structure on `PolarizedHeisenberg R` under the Eichler–Zagier polarized group law
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
instance : Group (PolarizedHeisenberg R) where
  mul_assoc g₁ g₂ g₃ := by
    ext
    · exact add_assoc g₁.lam g₂.lam g₃.lam
    · exact add_assoc g₁.mu g₂.mu g₃.mu
    · simp only [mul_kap, mul_lam, mul_mu]
      ring
  one_mul g := by
    ext
    · simp
    · simp
    · simp
  mul_one g := by
    ext
    · simp
    · simp
    · simp
  inv_mul_cancel g := by
    ext
    · simp
    · simp
    · simp only [mul_kap, inv_kap, inv_lam, inv_mu, one_kap]
      ring

/-- Functoriality of `PolarizedHeisenberg` along a ring homomorphism $f : R \to S$
(`\label{def:jacobi-polarized-heisenberg}`). -/
def map {S : Type*} [CommRing S] (f : R →+* S) :
    PolarizedHeisenberg R →* PolarizedHeisenberg S where
  toFun g := ⟨f g.lam, f g.mu, f g.kap⟩
  map_one' := by
    ext
    · simp
    · simp
    · simp
  map_mul' g₁ g₂ := by
    ext
    · simp
    · simp
    · simp

@[simp]
theorem map_lam {S : Type*} [CommRing S] (f : R →+* S) (g : PolarizedHeisenberg R) :
    (map f g).lam = f g.lam := rfl

@[simp]
theorem map_mu {S : Type*} [CommRing S] (f : R →+* S) (g : PolarizedHeisenberg R) :
    (map f g).mu = f g.mu := rfl

@[simp]
theorem map_kap {S : Type*} [CommRing S] (f : R →+* S) (g : PolarizedHeisenberg R) :
    (map f g).kap = f g.kap := rfl

/-- Identity functoriality for `PolarizedHeisenberg.map`
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (PolarizedHeisenberg R) := by
  ext g
  · rfl
  · rfl
  · rfl

/-- Composition functoriality for `PolarizedHeisenberg.map`
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
@[simp]
theorem map_comp {S T : Type*} [CommRing S] [CommRing T] (h : S →+* T) (f : R →+* S) :
    map (h.comp f) = (map h).comp (map f) := by
  ext g
  · rfl
  · rfl
  · rfl

/-- An injective ring homomorphism induces an injective homomorphism on `PolarizedHeisenberg`
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
theorem map_injective {S : Type*} [CommRing S] {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro g₁ g₂ h
  ext
  · exact hf (congrArg lam h)
  · exact hf (congrArg mu h)
  · exact hf (congrArg kap h)

/-- Commutator formula in `PolarizedHeisenberg R`:
$[(\lambda_1, \mu_1, \kappa_1), (\lambda_2, \mu_2, \kappa_2)] =
(0, 0, 2(\lambda_1 \mu_2 - \lambda_2 \mu_1))$
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
theorem commutatorElement_eq (g₁ g₂ : PolarizedHeisenberg R) :
    ⁅g₁, g₂⁆ = ⟨0, 0, 2 * (g₁.lam * g₂.mu - g₂.lam * g₁.mu)⟩ := by
  rw [commutatorElement_def]
  ext
  · simp only [mul_lam, inv_lam]
    ring
  · simp only [mul_mu, inv_mu]
    ring
  · simp only [mul_kap, mul_lam, mul_mu, inv_kap, inv_lam, inv_mu]
    ring

/-- Central embedding $\iota_Z : R \to H^{\mathrm{pol}}(R)$ sending $x \mapsto (0, 0, x)$
(`\label{def:jacobi-polarized-heisenberg}`). -/
def centerEmb : Multiplicative R →* PolarizedHeisenberg R where
  toFun x := ⟨0, 0, Multiplicative.toAdd x⟩
  map_one' := by
    ext
    · rfl
    · rfl
    · simp
  map_mul' x y := by
    ext
    · simp
    · simp
    · simp [toAdd_mul]

@[simp]
theorem centerEmb_lam (x : Multiplicative R) : (centerEmb x).lam = 0 := rfl

@[simp]
theorem centerEmb_mu (x : Multiplicative R) : (centerEmb x).mu = 0 := rfl

@[simp]
theorem centerEmb_kap (x : Multiplicative R) : (centerEmb x).kap = Multiplicative.toAdd x := rfl

/-- `centerEmb` is injective over every commutative ring $R$
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
theorem centerEmb_injective : Function.Injective (centerEmb (R := R)) := by
  intro x y h
  exact Multiplicative.toAdd.injective (congrArg kap h)

/-- Every image element of `centerEmb` lies in the center of `PolarizedHeisenberg R`
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
theorem centerEmb_mem_center (x : Multiplicative R) :
    centerEmb x ∈ Subgroup.center (PolarizedHeisenberg R) := by
  rw [Subgroup.mem_center_iff]
  intro g
  ext
  · simp
  · simp
  · simp only [mul_kap, centerEmb_lam, centerEmb_mu, centerEmb_kap]
    ring

/-- Over any characteristic-zero domain $R$, an element $g \in H^{\mathrm{pol}}(R)$ is central if
and only if $\lambda = 0$ and $\mu = 0$
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
theorem mem_center_iff [NoZeroDivisors R] [CharZero R] {g : PolarizedHeisenberg R} :
    g ∈ Subgroup.center (PolarizedHeisenberg R) ↔ g.lam = 0 ∧ g.mu = 0 := by
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff] at hg
    have h₁ := congrArg kap (hg ⟨0, 1, 0⟩)
    have h₂ := congrArg kap (hg ⟨1, 0, 0⟩)
    simp only [mul_kap] at h₁ h₂
    have hlam2 : (2 : R) * g.lam = 0 := by linear_combination -h₁
    have hmu2 : (2 : R) * g.mu = 0 := by linear_combination h₂
    have htwo : (2 : R) ≠ 0 := two_ne_zero
    exact ⟨(mul_eq_zero.mp hlam2).resolve_left htwo, (mul_eq_zero.mp hmu2).resolve_left htwo⟩
  · rintro ⟨hlam, hmu⟩
    have heq : g = centerEmb (Multiplicative.ofAdd g.kap) := by
      ext
      · exact hlam
      · exact hmu
      · rfl
    rw [heq]
    exact centerEmb_mem_center (Multiplicative.ofAdd g.kap)

/-- Over any characteristic-zero domain $R$, the range of `centerEmb` equals the center of
`PolarizedHeisenberg R` (`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
theorem range_centerEmb_eq_center [NoZeroDivisors R] [CharZero R] :
    (centerEmb (R := R)).range = Subgroup.center (PolarizedHeisenberg R) := by
  ext g
  rw [MonoidHom.mem_range, mem_center_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨hlam, hmu⟩
    refine ⟨Multiplicative.ofAdd g.kap, ?_⟩
    ext
    · exact hlam.symm
    · exact hmu.symm
    · rfl

/-- Universal polarization homomorphism $\psi_R : H(R) \to H^{\mathrm{pol}}(R)$ from
`TauCeti.HeisenbergGroup R`, sending $(x, y, z) \mapsto (x, y, 2 z - x y)$
(`\label{def:jacobi-polarized-heisenberg}`). -/
def ofHeisenbergGroup : TauCeti.HeisenbergGroup R →* PolarizedHeisenberg R where
  toFun a := ⟨a.x, a.y, 2 * a.z - a.x * a.y⟩
  map_one' := by
    ext
    · simp
    · simp
    · simp
  map_mul' a b := by
    ext
    · simp
    · simp
    · simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
        TauCeti.HeisenbergGroup.mul_z, mul_kap]
      ring

@[simp]
theorem ofHeisenbergGroup_lam (a : TauCeti.HeisenbergGroup R) :
    (ofHeisenbergGroup a).lam = a.x := rfl

@[simp]
theorem ofHeisenbergGroup_mu (a : TauCeti.HeisenbergGroup R) :
    (ofHeisenbergGroup a).mu = a.y := rfl

@[simp]
theorem ofHeisenbergGroup_kap (a : TauCeti.HeisenbergGroup R) :
    (ofHeisenbergGroup a).kap = 2 * a.z - a.x * a.y := rfl

/-- Over any characteristic-zero domain $R$, `ofHeisenbergGroup` is injective
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
theorem ofHeisenbergGroup_injective [NoZeroDivisors R] [CharZero R] :
    Function.Injective (ofHeisenbergGroup (R := R)) := by
  intro a b h
  have hx : a.x = b.x := congrArg lam h
  have hy : a.y = b.y := congrArg mu h
  have hk : 2 * a.z - a.x * a.y = 2 * b.z - b.x * b.y := congrArg kap h
  rw [hx, hy, sub_left_inj] at hk
  have hz : a.z = b.z := mul_left_cancel₀ (two_ne_zero : (2 : R) ≠ 0) hk
  ext
  · exact hx
  · exact hy
  · exact hz

/-- `ofHeisenbergGroup` carries the central $z$-axis of `TauCeti.HeisenbergGroup R` into `centerEmb`
via doubling (`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
theorem ofHeisenbergGroup_zAxis {a : TauCeti.HeisenbergGroup R}
    (ha : a ∈ TauCeti.HeisenbergGroup.zAxis) :
    ofHeisenbergGroup a = centerEmb (Multiplicative.ofAdd (2 * a.z)) := by
  obtain ⟨hx, hy⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp ha
  ext
  · exact hx
  · exact hy
  · simp [hx, hy]

/-- When $2$ is invertible in $R$, `PolarizedHeisenberg R` is canonically isomorphic to
`TauCeti.HeisenbergGroup R` via $(\lambda, \mu, \kappa) \mapsto
(\lambda, \mu, 2^{-1}(\kappa + \lambda \mu))$
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
def equivHeisenbergGroup [Invertible (2 : R)] :
    PolarizedHeisenberg R ≃* TauCeti.HeisenbergGroup R where
  toFun g := ⟨g.lam, g.mu, ⅟(2 : R) * (g.kap + g.lam * g.mu)⟩
  invFun a := ofHeisenbergGroup a
  left_inv g := by
    ext
    · rfl
    · rfl
    · simp only [ofHeisenbergGroup_kap]
      calc 2 * (⅟(2 : R) * (g.kap + g.lam * g.mu)) - g.lam * g.mu
          = (2 * ⅟(2 : R)) * (g.kap + g.lam * g.mu) - g.lam * g.mu := by ring
        _ = g.kap := by
          rw [mul_invOf_self]
          ring
  right_inv a := by
    ext
    · rfl
    · rfl
    · simp only [ofHeisenbergGroup_lam, ofHeisenbergGroup_mu, ofHeisenbergGroup_kap]
      calc ⅟(2 : R) * (2 * a.z - a.x * a.y + a.x * a.y)
          = (⅟(2 : R) * 2) * a.z := by ring
        _ = a.z := by rw [invOf_mul_self, one_mul]
  map_mul' g₁ g₂ := by
    ext
    · rfl
    · rfl
    · simp only [TauCeti.HeisenbergGroup.mul_z, mul_lam, mul_mu, mul_kap]
      calc ⅟(2 : R) *
            (g₁.kap + g₂.kap + g₁.lam * g₂.mu - g₂.lam * g₁.mu +
              (g₁.lam + g₂.lam) * (g₁.mu + g₂.mu))
          = ⅟(2 : R) * (g₁.kap + g₁.lam * g₁.mu) +
              ⅟(2 : R) * (g₂.kap + g₂.lam * g₂.mu) +
              (⅟(2 : R) * 2) * (g₁.lam * g₂.mu) := by ring
        _ = ⅟(2 : R) * (g₁.kap + g₁.lam * g₁.mu) +
              ⅟(2 : R) * (g₂.kap + g₂.lam * g₂.mu) + g₁.lam * g₂.mu := by
          rw [invOf_mul_self, one_mul]

@[simp]
theorem equivHeisenbergGroup_x [Invertible (2 : R)] (g : PolarizedHeisenberg R) :
    (equivHeisenbergGroup g).x = g.lam := rfl

@[simp]
theorem equivHeisenbergGroup_y [Invertible (2 : R)] (g : PolarizedHeisenberg R) :
    (equivHeisenbergGroup g).y = g.mu := rfl

@[simp]
theorem equivHeisenbergGroup_z [Invertible (2 : R)] (g : PolarizedHeisenberg R) :
    (equivHeisenbergGroup g).z = ⅟(2 : R) * (g.kap + g.lam * g.mu) := rfl

/-- The inverse of `equivHeisenbergGroup` as a group homomorphism is `ofHeisenbergGroup`
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
theorem equivHeisenbergGroup_symm_toMonoidHom [Invertible (2 : R)] :
    (equivHeisenbergGroup (R := R)).symm.toMonoidHom = ofHeisenbergGroup := by
  ext a
  · rfl
  · rfl
  · rfl

/-- `equivHeisenbergGroup` maps `centerEmb x` onto the central $z$-axis scaled by $2^{-1}$
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
theorem equivHeisenbergGroup_centerEmb [Invertible (2 : R)] (x : Multiplicative R) :
    equivHeisenbergGroup (centerEmb x) = ⟨0, 0, ⅟(2 : R) * Multiplicative.toAdd x⟩ := by
  ext
  · rfl
  · rfl
  · simp

end GroupStructure

/-- Exact characterization of the center of the integral polarized Heisenberg group
$H^{\mathrm{pol}}(\mathbb{Z})$ (`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
@[simp]
theorem mem_center_int_iff {g : PolarizedHeisenberg ℤ} :
    g ∈ Subgroup.center (PolarizedHeisenberg ℤ) ↔ g.lam = 0 ∧ g.mu = 0 :=
  mem_center_iff

/-- Exact characterization of the center of the real polarized Heisenberg group
$H^{\mathrm{pol}}(\mathbb{R})$ (`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
@[simp]
theorem mem_center_real_iff {g : PolarizedHeisenberg ℝ} :
    g ∈ Subgroup.center (PolarizedHeisenberg ℝ) ↔ g.lam = 0 ∧ g.mu = 0 :=
  mem_center_iff

/-- Horizontal integer Heisenberg generator $(1, 0, 0) \in H^{\mathrm{pol}}(\mathbb{Z})$
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
def genLam : PolarizedHeisenberg ℤ := ⟨1, 0, 0⟩

/-- Vertical integer Heisenberg generator $(0, 1, 0) \in H^{\mathrm{pol}}(\mathbb{Z})$
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
def genMu : PolarizedHeisenberg ℤ := ⟨0, 1, 0⟩

/-- Non-abelian witness for `PolarizedHeisenberg ℤ`: $(1, 0, 0)$ and $(0, 1, 0)$ do not commute
(`\label{prop:jacobi-polarized-heisenberg-structure}`). -/
theorem exists_mul_ne_comm_int :
    ∃ g₁ g₂ : PolarizedHeisenberg ℤ, g₁ * g₂ ≠ g₂ * g₁ := by
  refine ⟨genLam, genMu, ?_⟩
  intro h
  have hkap := congrArg kap h
  norm_num [genLam, genMu] at hkap

end PolarizedHeisenberg

/-! ### 2. The Full Semidirect Jacobi Group -/

private lemma sl2_det_eq {R : Type*} [CommRing R] (M : SpecialLinearGroup (Fin 2) R) :
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  have h := M.2
  rwa [Matrix.det_fin_two] at h

private lemma sl2_inv_entries {R : Type*} [CommRing R] (M : SpecialLinearGroup (Fin 2) R) :
    M⁻¹ 0 0 = M 1 1 ∧ M⁻¹ 0 1 = -M 0 1 ∧ M⁻¹ 1 0 = -M 1 0 ∧ M⁻¹ 1 1 = M 0 0 := by
  have hadj := Matrix.adjugate_fin_two (M : Matrix (Fin 2) (Fin 2) R)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using congrFun (congrFun hadj 0) 0
  · simpa using congrFun (congrFun hadj 0) 1
  · simpa using congrFun (congrFun hadj 1) 0
  · simpa using congrFun (congrFun hadj 1) 1

/-- The full semidirect Jacobi group $\Gamma^J(R) = \mathrm{SL}_2(R) \ltimes H^{\mathrm{pol}}(R)$
over a commutative ring $R$, consisting of quadruples $(M, \lambda, \mu, \kappa)$ with
$M \in \mathrm{SL}_2(R)$ and $\lambda, \mu, \kappa \in R$
(`\label{def:jacobi-semidirect-group}`). -/
@[ext]
structure JacobiGroup (R : Type*) [CommRing R] where
  /-- Modular $\mathrm{SL}_2(R)$ matrix component $M$. -/
  mat : SpecialLinearGroup (Fin 2) R
  /-- First elliptic lattice coordinate $\lambda$. -/
  lam : R
  /-- Second elliptic lattice coordinate $\mu$. -/
  mu : R
  /-- Central phase coordinate $\kappa$. -/
  kap : R
  deriving DecidableEq

namespace JacobiGroup

variable {R : Type*} [CommRing R]

instance : One (JacobiGroup R) :=
  ⟨⟨1, 0, 0, 0⟩⟩

instance : Inhabited (JacobiGroup R) :=
  ⟨1⟩

instance : Mul (JacobiGroup R) :=
  ⟨fun g g' ↦
    ⟨g.mat * g'.mat,
      (g.lam * g'.mat 0 0 + g.mu * g'.mat 1 0) + g'.lam,
      (g.lam * g'.mat 0 1 + g.mu * g'.mat 1 1) + g'.mu,
      g.kap + g'.kap +
        (g.lam * g'.mat 0 0 + g.mu * g'.mat 1 0) * g'.mu -
        g'.lam * (g.lam * g'.mat 0 1 + g.mu * g'.mat 1 1)⟩⟩

instance : Inv (JacobiGroup R) :=
  ⟨fun g ↦
    ⟨g.mat⁻¹,
      -(g.lam * g.mat⁻¹ 0 0 + g.mu * g.mat⁻¹ 1 0),
      -(g.lam * g.mat⁻¹ 0 1 + g.mu * g.mat⁻¹ 1 1),
      -g.kap⟩⟩

@[simp]
theorem one_mat : (1 : JacobiGroup R).mat = 1 := rfl

@[simp]
theorem one_lam : (1 : JacobiGroup R).lam = 0 := rfl

@[simp]
theorem one_mu : (1 : JacobiGroup R).mu = 0 := rfl

@[simp]
theorem one_kap : (1 : JacobiGroup R).kap = 0 := rfl

@[simp]
theorem mul_mat (g g' : JacobiGroup R) : (g * g').mat = g.mat * g'.mat := rfl

@[simp]
theorem mul_lam (g g' : JacobiGroup R) :
    (g * g').lam = (g.lam * g'.mat 0 0 + g.mu * g'.mat 1 0) + g'.lam := rfl

@[simp]
theorem mul_mu (g g' : JacobiGroup R) :
    (g * g').mu = (g.lam * g'.mat 0 1 + g.mu * g'.mat 1 1) + g'.mu := rfl

@[simp]
theorem mul_kap (g g' : JacobiGroup R) :
    (g * g').kap =
      g.kap + g'.kap +
        (g.lam * g'.mat 0 0 + g.mu * g'.mat 1 0) * g'.mu -
        g'.lam * (g.lam * g'.mat 0 1 + g.mu * g'.mat 1 1) := rfl

@[simp]
theorem inv_mat (g : JacobiGroup R) : g⁻¹.mat = g.mat⁻¹ := rfl

@[simp]
theorem inv_lam (g : JacobiGroup R) :
    g⁻¹.lam = -(g.lam * g.mat⁻¹ 0 0 + g.mu * g.mat⁻¹ 1 0) := rfl

@[simp]
theorem inv_mu (g : JacobiGroup R) :
    g⁻¹.mu = -(g.lam * g.mat⁻¹ 0 1 + g.mu * g.mat⁻¹ 1 1) := rfl

@[simp]
theorem inv_kap (g : JacobiGroup R) : g⁻¹.kap = -g.kap := rfl

/-- Group structure on `JacobiGroup R` under the Eichler–Zagier semidirect multiplication law
(`\label{thm:jacobi-semidirect-exact}`). -/
instance : Group (JacobiGroup R) where
  mul_assoc g₁ g₂ g₃ := by
    have hdet₃ := sl2_det_eq g₃.mat
    refine JacobiGroup.ext (mul_assoc g₁.mat g₂.mat g₃.mat) ?_ ?_ ?_
    · simp only [mul_lam, mul_mu, mul_mat, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.isValue]
      ring
    · simp only [mul_lam, mul_mu, mul_mat, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.isValue]
      ring
    · simp only [mul_kap, mul_lam, mul_mu, mul_mat, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply,
        Fin.sum_univ_two, Fin.isValue]
      linear_combination
        -((g₁.lam * g₂.mat 0 0 + g₁.mu * g₂.mat 1 0) * g₂.mu -
          g₂.lam * (g₁.lam * g₂.mat 0 1 + g₁.mu * g₂.mat 1 1)) * hdet₃
  one_mul g := by
    refine JacobiGroup.ext (one_mul g.mat) ?_ ?_ ?_
    · simp
    · simp
    · simp
  mul_one g := by
    refine JacobiGroup.ext (mul_one g.mat) ?_ ?_ ?_
    · simp
    · simp
    · simp
  inv_mul_cancel g := by
    have hdet := sl2_det_eq g.mat
    obtain ⟨hi00, hi01, hi10, hi11⟩ := sl2_inv_entries g.mat
    refine JacobiGroup.ext (inv_mul_cancel g.mat) ?_ ?_ ?_
    · simp only [mul_lam, inv_lam, inv_mu, one_lam, hi00, hi01, hi10, hi11]
      linear_combination -g.lam * hdet
    · simp only [mul_mu, inv_lam, inv_mu, one_mu, hi00, hi01, hi10, hi11]
      linear_combination -g.mu * hdet
    · simp only [mul_kap, inv_kap, inv_lam, inv_mu, one_kap, hi00, hi01, hi10, hi11]
      ring

/-- Canonical section embedding $\iota_{\mathrm{SL}_2} : \mathrm{SL}_2(R) \to \Gamma^J(R)$ sending
$M \mapsto (M, 0, 0, 0)$ (`\label{def:jacobi-semidirect-group}`). -/
def ofSL2 : SpecialLinearGroup (Fin 2) R →* JacobiGroup R where
  toFun M := ⟨M, 0, 0, 0⟩
  map_one' := rfl
  map_mul' M M' := by
    refine JacobiGroup.ext rfl ?_ ?_ ?_
    · simp
    · simp
    · simp

@[simp]
theorem ofSL2_mat (M : SpecialLinearGroup (Fin 2) R) : (ofSL2 M).mat = M := rfl

@[simp]
theorem ofSL2_lam (M : SpecialLinearGroup (Fin 2) R) : (ofSL2 M).lam = 0 := rfl

@[simp]
theorem ofSL2_mu (M : SpecialLinearGroup (Fin 2) R) : (ofSL2 M).mu = 0 := rfl

@[simp]
theorem ofSL2_kap (M : SpecialLinearGroup (Fin 2) R) : (ofSL2 M).kap = 0 := rfl

/-- Canonical subgroup embedding $\iota_H : H^{\mathrm{pol}}(R) \to \Gamma^J(R)$ sending
$(\lambda, \mu, \kappa) \mapsto (I_2, \lambda, \mu, \kappa)$
(`\label{def:jacobi-semidirect-group}`). -/
def ofHeisenberg : PolarizedHeisenberg R →* JacobiGroup R where
  toFun h := ⟨1, h.lam, h.mu, h.kap⟩
  map_one' := rfl
  map_mul' h₁ h₂ := by
    refine JacobiGroup.ext (one_mul (1 : SpecialLinearGroup (Fin 2) R)).symm ?_ ?_ ?_
    · simp
    · simp
    · simp

@[simp]
theorem ofHeisenberg_mat (h : PolarizedHeisenberg R) : (ofHeisenberg h).mat = 1 := rfl

@[simp]
theorem ofHeisenberg_lam (h : PolarizedHeisenberg R) : (ofHeisenberg h).lam = h.lam := rfl

@[simp]
theorem ofHeisenberg_mu (h : PolarizedHeisenberg R) : (ofHeisenberg h).mu = h.mu := rfl

@[simp]
theorem ofHeisenberg_kap (h : PolarizedHeisenberg R) : (ofHeisenberg h).kap = h.kap := rfl

/-- Embedded horizontal lattice translation $\iota_H(1, 0, 0) \in \Gamma^J(\mathbb{Z})$
(`\label{def:jacobi-semidirect-group}`). -/
def transLamOne : JacobiGroup ℤ := ofHeisenberg PolarizedHeisenberg.genLam

/-- Embedded vertical lattice translation $\iota_H(0, 1, 0) \in \Gamma^J(\mathbb{Z})$
(`\label{def:jacobi-semidirect-group}`). -/
def transMuOne : JacobiGroup ℤ := ofHeisenberg PolarizedHeisenberg.genMu

/-- Canonical projection $\pi_{\mathrm{SL}_2} : \Gamma^J(R) \to \mathrm{SL}_2(R)$ forgetting the
Heisenberg coordinates (`\label{def:jacobi-semidirect-group}`). -/
def projSL2 : JacobiGroup R →* SpecialLinearGroup (Fin 2) R where
  toFun g := g.mat
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem projSL2_apply (g : JacobiGroup R) : projSL2 g = g.mat := rfl

/-- `ofSL2` is injective (`\label{thm:jacobi-semidirect-exact}`). -/
theorem ofSL2_injective : Function.Injective (ofSL2 (R := R)) := by
  intro M₁ M₂ h
  exact congrArg mat h

/-- `ofHeisenberg` is injective (`\label{thm:jacobi-semidirect-exact}`). -/
theorem ofHeisenberg_injective : Function.Injective (ofHeisenberg (R := R)) := by
  intro h₁ h₂ h
  ext
  · exact congrArg lam h
  · exact congrArg mu h
  · exact congrArg kap h

/-- Splitting identity $\pi_{\mathrm{SL}_2} \circ \iota_{\mathrm{SL}_2} = \mathrm{id}$
(`\label{thm:jacobi-semidirect-exact}`). -/
@[simp]
theorem projSL2_comp_ofSL2 :
    (projSL2 (R := R)).comp ofSL2 = MonoidHom.id (SpecialLinearGroup (Fin 2) R) := by
  ext M i j
  rfl

/-- `projSL2` is surjective (`\label{thm:jacobi-semidirect-exact}`). -/
theorem projSL2_surjective : Function.Surjective (projSL2 (R := R)) := by
  intro M
  exact ⟨ofSL2 M, rfl⟩

/-- Exactness at $\Gamma^J(R)$: $\ker(\pi_{\mathrm{SL}_2}) = \mathrm{im}(\iota_H)$
(`\label{thm:jacobi-semidirect-exact}`). -/
theorem ker_projSL2_eq_range_ofHeisenberg :
    (projSL2 (R := R)).ker = (ofHeisenberg (R := R)).range := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_range, projSL2_apply]
  constructor
  · intro hg
    exact ⟨⟨g.lam, g.mu, g.kap⟩, JacobiGroup.ext hg.symm rfl rfl rfl⟩
  · rintro ⟨h, rfl⟩
    rfl

/-- The embedded polarized Heisenberg subgroup $\mathrm{im}(\iota_H)$ is normal in `JacobiGroup R`
(`\label{thm:jacobi-semidirect-exact}`). -/
theorem normal_range_ofHeisenberg : Subgroup.Normal (ofHeisenberg (R := R)).range := by
  rw [← ker_projSL2_eq_range_ofHeisenberg]
  infer_instance

/-- Right-action conjugation formula:
$\iota_{\mathrm{SL}_2}(M)^{-1} \iota_H(\lambda, \mu, \kappa) \iota_{\mathrm{SL}_2}(M) =
\iota_H((\lambda, \mu) M, \kappa)$ (`\label{thm:jacobi-semidirect-exact}`). -/
theorem conj_ofHeisenberg (M : SpecialLinearGroup (Fin 2) R) (h : PolarizedHeisenberg R) :
    (ofSL2 M)⁻¹ * ofHeisenberg h * ofSL2 M =
      ofHeisenberg ⟨h.lam * M 0 0 + h.mu * M 1 0, h.lam * M 0 1 + h.mu * M 1 1, h.kap⟩ := by
  refine JacobiGroup.ext ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

/-- Right semidirect factorization
$g = \iota_{\mathrm{SL}_2}(M) \cdot \iota_H(\lambda, \mu, \kappa)$
(`\label{thm:jacobi-semidirect-exact}`). -/
theorem eq_ofSL2_mul_ofHeisenberg (g : JacobiGroup R) :
    g = ofSL2 g.mat * ofHeisenberg ⟨g.lam, g.mu, g.kap⟩ := by
  refine JacobiGroup.ext (mul_one g.mat).symm ?_ ?_ ?_
  · simp
  · simp
  · simp

/-- Left semidirect factorization $g = \iota_H((\lambda, \mu) M^{-1}, \kappa) \cdot
\iota_{\mathrm{SL}_2}(M)$ (`\label{thm:jacobi-semidirect-exact}`). -/
theorem eq_ofHeisenberg_mul_ofSL2 (g : JacobiGroup R) :
    g =
      ofHeisenberg
          ⟨g.lam * g.mat⁻¹ 0 0 + g.mu * g.mat⁻¹ 1 0,
            g.lam * g.mat⁻¹ 0 1 + g.mu * g.mat⁻¹ 1 1,
            g.kap⟩ *
        ofSL2 g.mat := by
  have hdet := sl2_det_eq g.mat
  obtain ⟨hi00, hi01, hi10, hi11⟩ := sl2_inv_entries g.mat
  refine JacobiGroup.ext (one_mul g.mat).symm ?_ ?_ ?_
  · simp only [mul_lam, ofHeisenberg_lam, ofHeisenberg_mu, ofSL2_mat, ofSL2_lam,
      hi00, hi01, hi10, hi11]
    linear_combination -g.lam * hdet
  · simp only [mul_mu, ofHeisenberg_lam, ofHeisenberg_mu, ofSL2_mat, ofSL2_mu,
      hi00, hi01, hi10, hi11]
    linear_combination -g.mu * hdet
  · simp

/-- Ring functoriality $\Gamma^J(f) : \Gamma^J(R) \to \Gamma^J(S)$ along $f : R \to S$
(`\label{def:jacobi-semidirect-group}`). -/
def map {S : Type*} [CommRing S] (f : R →+* S) : JacobiGroup R →* JacobiGroup S where
  toFun g := ⟨SpecialLinearGroup.map f g.mat, f g.lam, f g.mu, f g.kap⟩
  map_one' := by
    refine JacobiGroup.ext (SpecialLinearGroup.map f).map_one ?_ ?_ ?_
    · simp
    · simp
    · simp
  map_mul' g g' := by
    refine JacobiGroup.ext ((SpecialLinearGroup.map f).map_mul g.mat g'.mat) ?_ ?_ ?_
    · simp
    · simp
    · simp

@[simp]
theorem map_mat {S : Type*} [CommRing S] (f : R →+* S) (g : JacobiGroup R) :
    (map f g).mat = SpecialLinearGroup.map f g.mat := rfl

@[simp]
theorem map_lam {S : Type*} [CommRing S] (f : R →+* S) (g : JacobiGroup R) :
    (map f g).lam = f g.lam := rfl

@[simp]
theorem map_mu {S : Type*} [CommRing S] (f : R →+* S) (g : JacobiGroup R) :
    (map f g).mu = f g.mu := rfl

@[simp]
theorem map_kap {S : Type*} [CommRing S] (f : R →+* S) (g : JacobiGroup R) :
    (map f g).kap = f g.kap := rfl

/-- Identity functoriality for `JacobiGroup.map` (`\label{thm:jacobi-semidirect-exact}`). -/
@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (JacobiGroup R) := by
  refine MonoidHom.ext fun g ↦ JacobiGroup.ext ?_ rfl rfl rfl
  ext i j
  simp

/-- Composition functoriality for `JacobiGroup.map` (`\label{thm:jacobi-semidirect-exact}`). -/
@[simp]
theorem map_comp {S T : Type*} [CommRing S] [CommRing T] (h : S →+* T) (f : R →+* S) :
    map (h.comp f) = (map h).comp (map f) := by
  refine MonoidHom.ext fun g ↦ JacobiGroup.ext ?_ rfl rfl rfl
  ext i j
  simp

/-- An injective ring homomorphism induces an injective homomorphism on `JacobiGroup`
(`\label{thm:jacobi-semidirect-exact}`). -/
theorem map_injective {S : Type*} [CommRing S] {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map f) := by
  intro g₁ g₂ h
  have hm := congrArg mat h
  refine JacobiGroup.ext ?_ (hf (congrArg lam h)) (hf (congrArg mu h)) (hf (congrArg kap h))
  ext i j
  exact hf (by simpa using congrFun (congrFun (congrArg Subtype.val hm) i) j)

end JacobiGroup

/-! ### 3. Faithful Klingen Symplectic Embedding into $\mathrm{GSp}_4$ -/

section KlingenEmbedding

variable {R : Type*} [CommRing R]

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2

/-- The $4 \times 4$ Klingen symplectic matrix associated to $g \in \Gamma^J(R)$
(`\label{def:jacobi-klingen-embedding}`). -/
def jacobiKlingenMatrix (g : JacobiGroup R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of
    ![![g.mat 0 0, 0, g.mat 0 1, g.mat 0 0 * g.mu - g.mat 0 1 * g.lam],
      ![g.lam, 1, g.mu, g.kap],
      ![g.mat 1 0, 0, g.mat 1 1, g.mat 1 0 * g.mu - g.mat 1 1 * g.lam],
      ![0, 0, 0, 1]]

/-- `jacobiKlingenMatrix` maps the identity of `JacobiGroup R` to $I_4$
(`\label{thm:jacobi-klingen-embedding}`). -/
@[simp]
theorem jacobiKlingenMatrix_one : jacobiKlingenMatrix (1 : JacobiGroup R) = 1 := by
  rw [← Matrix.ext_iff, forall_fin_four]
  simp [forall_fin_four, jacobiKlingenMatrix]

/-- `jacobiKlingenMatrix` preserves multiplication (`\label{thm:jacobi-klingen-embedding}`). -/
@[simp]
theorem jacobiKlingenMatrix_mul (g h : JacobiGroup R) :
    jacobiKlingenMatrix (g * h) = jacobiKlingenMatrix g * jacobiKlingenMatrix h := by
  have hdet := sl2_det_eq h.mat
  rw [← Matrix.ext_iff, forall_fin_four]
  simp only [forall_fin_four, jacobiKlingenMatrix, Matrix.mul_apply, Fin.sum_univ_four,
    JacobiGroup.mul_mat, JacobiGroup.mul_lam, JacobiGroup.mul_mu, JacobiGroup.mul_kap,
    Matrix.SpecialLinearGroup.coe_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, -eq_self]
  refine ⟨⟨by ring1, by ring1, by ring1, ?_⟩, ⟨by ring1, by ring1, by ring1, by ring1⟩,
    ⟨by ring1, by ring1, by ring1, ?_⟩, ⟨by ring1, by ring1, by ring1, by ring1⟩⟩
  · linear_combination (g.mat 0 0 * g.mu - g.mat 0 1 * g.lam) * hdet
  · linear_combination (g.mat 1 0 * g.mu - g.mat 1 1 * g.lam) * hdet

/-- Every `jacobiKlingenMatrix g` preserves `TauCeti.JFin 2 R` with similitude $1$
(`\label{thm:jacobi-klingen-embedding}`). -/
theorem jacobiKlingenMatrix_symplectic (g : JacobiGroup R) :
    jacobiKlingenMatrix g * TauCeti.JFin 2 R * (jacobiKlingenMatrix g)ᵀ =
      ((1 : Rˣ) : R) • TauCeti.JFin 2 R := by
  have hdet := sl2_det_eq g.mat
  rw [Units.val_one, one_smul]
  let J : Matrix (Fin 4) (Fin 4) R := TauCeti.JFin 2 R
  change jacobiKlingenMatrix g * J * (jacobiKlingenMatrix g)ᵀ = J
  rw [← Matrix.ext_iff, forall_fin_four]
  simp only [forall_fin_four, J, jacobiKlingenMatrix, Matrix.mul_apply,
    Fin.sum_univ_four, Matrix.transpose_apply, SiegelGSp4.JFin_two_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq,
    or_false, false_or, true_and, false_and, ite_true, ite_false, -eq_self]
  refine ⟨⟨by ring1, by ring1, ?_, by ring1⟩, ⟨by ring1, by ring1, by ring1, by ring1⟩,
    ⟨?_, by ring1, by ring1, by ring1⟩, ⟨by ring1, by ring1, by ring1, by ring1⟩⟩
  · linear_combination -hdet
  · linear_combination hdet

/-- Base-change naturality of `jacobiKlingenMatrix` (`\label{thm:jacobi-klingen-embedding}`). -/
@[simp]
theorem map_jacobiKlingenMatrix {S : Type*} [CommRing S] (f : R →+* S) (g : JacobiGroup R) :
    (jacobiKlingenMatrix g).map f = jacobiKlingenMatrix (JacobiGroup.map f g) := by
  rw [← Matrix.ext_iff, forall_fin_four]
  simp [forall_fin_four, jacobiKlingenMatrix]

/-- The faithful Klingen symplectic embedding $\iota_{\mathrm{GSp}_4} : \Gamma^J(R) \to
\mathrm{GSp}_4(R)$ sending $(M, \lambda, \mu, \kappa)$ into $\mathrm{Sp}_4(R) \le
\mathrm{GSp}_4(R)$ (`\label{def:jacobi-klingen-embedding}`). -/
def jacobiToGSp4 : JacobiGroup R →* SiegelGSp4.GSp4 R where
  toFun g :=
    ⟨⟨jacobiKlingenMatrix g, jacobiKlingenMatrix g⁻¹,
        by rw [← jacobiKlingenMatrix_mul, mul_inv_cancel, jacobiKlingenMatrix_one],
        by rw [← jacobiKlingenMatrix_mul, inv_mul_cancel, jacobiKlingenMatrix_one]⟩,
      SiegelGSp4.mem_GSp4_iff.mpr ⟨1, jacobiKlingenMatrix_symplectic g⟩⟩
  map_one' := Subtype.ext (Units.ext jacobiKlingenMatrix_one)
  map_mul' g h := Subtype.ext (Units.ext (jacobiKlingenMatrix_mul g h))

/-- Underlying $4 \times 4$ matrix of `jacobiToGSp4 g`
(`\label{def:jacobi-klingen-embedding}`). -/
@[simp]
theorem coe_jacobiToGSp4 (g : JacobiGroup R) :
    (jacobiToGSp4 g).1.val = jacobiKlingenMatrix g := rfl

/-- Every element in the image of `jacobiToGSp4` has symplectic similitude $1$
(`\label{thm:jacobi-klingen-embedding}`). -/
@[simp]
theorem similitude_jacobiToGSp4 (g : JacobiGroup R) :
    SiegelGSp4.similitude (jacobiToGSp4 g) = 1 :=
  (SiegelGSp4.similitude_eq_iff _ 1).mpr (jacobiKlingenMatrix_symplectic g)

/-- Every element in the image of `jacobiToGSp4` lies in $\mathrm{Sp}_4(R) =
\mathrm{TauCeti.GLSymplecticFin}\;2\;R$ (`\label{thm:jacobi-klingen-embedding}`). -/
theorem jacobiToGSp4_mem_glSymplecticFin (g : JacobiGroup R) :
    (jacobiToGSp4 g).1 ∈ TauCeti.GLSymplecticFin 2 R :=
  (SiegelGSp4.mem_glSymplecticFin_iff_similitude_eq_one _).mpr (similitude_jacobiToGSp4 g)

/-- `jacobiToGSp4` commutes with ring base change along any ring homomorphism $f : R \to S$
(`\label{thm:jacobi-klingen-embedding}`). -/
@[simp]
theorem map_jacobiToGSp4 {S : Type*} [CommRing S] (f : R →+* S) (g : JacobiGroup R) :
    SiegelGSp4.GSp4.map f (jacobiToGSp4 g) = jacobiToGSp4 (JacobiGroup.map f g) := by
  apply Subtype.ext
  apply Units.ext
  rw [SiegelGSp4.GSp4.coe_map, coe_jacobiToGSp4, coe_jacobiToGSp4, map_jacobiKlingenMatrix]

/-- `jacobiToGSp4` is injective over every commutative ring $R$
(`\label{thm:jacobi-klingen-embedding}`). -/
theorem jacobiToGSp4_injective : Function.Injective (jacobiToGSp4 (R := R)) := by
  intro g₁ g₂ h
  have hm : jacobiKlingenMatrix g₁ = jacobiKlingenMatrix g₂ :=
    congrArg (fun x : SiegelGSp4.GSp4 R ↦ x.1.val) h
  have h00 : g₁.mat 0 0 = g₂.mat 0 0 := by
    simpa [jacobiKlingenMatrix] using congrFun (congrFun hm 0) 0
  have h01 : g₁.mat 0 1 = g₂.mat 0 1 := by
    simpa [jacobiKlingenMatrix] using congrFun (congrFun hm 0) 2
  have h10 : g₁.mat 1 0 = g₂.mat 1 0 := by
    simpa [jacobiKlingenMatrix] using congrFun (congrFun hm 2) 0
  have h11 : g₁.mat 1 1 = g₂.mat 1 1 := by
    simpa [jacobiKlingenMatrix] using congrFun (congrFun hm 2) 2
  refine JacobiGroup.ext ?_ ?_ ?_ ?_
  · ext i j
    fin_cases i
    · fin_cases j
      · exact h00
      · exact h01
    · fin_cases j
      · exact h10
      · exact h11
  · simpa [jacobiKlingenMatrix] using congrFun (congrFun hm 1) 0
  · simpa [jacobiKlingenMatrix] using congrFun (congrFun hm 1) 2
  · simpa [jacobiKlingenMatrix] using congrFun (congrFun hm 1) 3

/-- The kernel of `jacobiToGSp4` is trivial (`\label{thm:jacobi-klingen-embedding}`). -/
@[simp]
theorem ker_jacobiToGSp4 : (jacobiToGSp4 (R := R)).ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff _).mpr jacobiToGSp4_injective

/-- Proper-subgroup witness in $\mathrm{GSp}_4(\mathbb{Q})$: there exists $h \in
\mathrm{GSp}_4(\mathbb{Q})$ outside the range of `jacobiToGSp4`
(`\label{thm:jacobi-klingen-embedding}`). -/
theorem exists_notMem_range_jacobiToGSp4_rat :
    ∃ h : SiegelGSp4.GSp4 ℚ, h ∉ (jacobiToGSp4 (R := ℚ)).range := by
  refine ⟨SiegelGSp4.diagTorus (1, 1, Units.mk0 2 (by norm_num)), ?_⟩
  rintro ⟨g, hg⟩
  have hsim := congrArg (fun u : ℚˣ ↦ (u : ℚ)) (congrArg SiegelGSp4.similitude hg)
  rw [similitude_jacobiToGSp4, SiegelGSp4.similitude_diagTorus] at hsim
  norm_num at hsim

/-- Stronger proper-subgroup witness inside $\mathrm{Sp}_4(\mathbb{Z})$: the symplectic inversion
$J_4 \in \mathrm{GSp}_4(\mathbb{Z})$ has similitude $1$ yet lies outside the Klingen subgroup
`\mathrm{im}(jacobiToGSp4)` (`\label{thm:jacobi-klingen-embedding}`). -/
theorem exists_sp4_notMem_range_jacobiToGSp4_int :
    ∃ h : SiegelGSp4.GSp4 ℤ,
      SiegelGSp4.similitude h = 1 ∧ h ∉ (jacobiToGSp4 (R := ℤ)).range := by
  let jGL : GL (Fin 4) ℤ :=
    ⟨TauCeti.JFin 2 ℤ, -TauCeti.JFin 2 ℤ,
      by rw [Matrix.mul_neg, TauCeti.JFin_mul_self, neg_neg],
      by rw [Matrix.neg_mul, TauCeti.JFin_mul_self, neg_neg]⟩
  have hj_symp :
      jGL.val * TauCeti.JFin 2 ℤ * jGL.valᵀ = ((1 : ℤˣ) : ℤ) • TauCeti.JFin 2 ℤ := by
    change TauCeti.JFin 2 ℤ * TauCeti.JFin 2 ℤ * (TauCeti.JFin 2 ℤ)ᵀ = (1 : ℤ) • TauCeti.JFin 2 ℤ
    rw [TauCeti.JFin_mul_self, TauCeti.JFin_transpose]
    simp
  let jGSp : SiegelGSp4.GSp4 ℤ := ⟨jGL, SiegelGSp4.mem_GSp4_iff.mpr ⟨1, hj_symp⟩⟩
  refine ⟨jGSp, (SiegelGSp4.similitude_eq_iff jGSp 1).mpr hj_symp, ?_⟩
  rintro ⟨g, hg⟩
  have h33 := congrFun (congrFun (congrArg (fun x : SiegelGSp4.GSp4 ℤ ↦ x.1.val) hg) 3) 3
  simp [jGSp, jGL, jacobiKlingenMatrix, SiegelGSp4.JFin_two_apply] at h33

end KlingenEmbedding

/-! ### 4. Holomorphic Domain Action on $\mathbb{H} \times \mathbb{C}$ -/

section DomainAction

private lemma denom_sl2_apply (M : SpecialLinearGroup (Fin 2) ℝ) (z : ℂ) :
    UpperHalfPlane.denom (M : GL (Fin 2) ℝ) z = (M 1 0 : ℂ) * z + (M 1 1 : ℂ) := rfl

/-- The left holomorphic domain action of `JacobiGroup ℝ` on $\mathbb{H} \times \mathbb{C}$,
sending $(g, (\tau, z)) \mapsto (M \cdot \tau, (z + \lambda \tau + \mu)/(c \tau + d))$
(`\label{def:jacobi-domain-action}`). -/
noncomputable def jacobiDomAct (g : JacobiGroup ℝ) (p : ℍ × ℂ) : ℍ × ℂ :=
  (g.mat • p.1,
    (p.2 + (g.lam : ℂ) * (p.1 : ℂ) + (g.mu : ℂ)) /
      UpperHalfPlane.denom (g.mat : GL (Fin 2) ℝ) p.1)

@[simp]
theorem jacobiDomAct_fst (g : JacobiGroup ℝ) (p : ℍ × ℂ) :
    (jacobiDomAct g p).1 = g.mat • p.1 := rfl

@[simp]
theorem jacobiDomAct_snd (g : JacobiGroup ℝ) (p : ℍ × ℂ) :
    (jacobiDomAct g p).2 =
      (p.2 + (g.lam : ℂ) * (p.1 : ℂ) + (g.mu : ℂ)) /
        UpperHalfPlane.denom (g.mat : GL (Fin 2) ℝ) p.1 := rfl

/-- Identity action law `jacobiDomAct 1 p = p` (`\label{thm:jacobi-domain-action}`). -/
@[simp]
theorem jacobiDomAct_one (p : ℍ × ℂ) : jacobiDomAct 1 p = p := by
  ext
  · exact congrArg UpperHalfPlane.coe (one_smul (SpecialLinearGroup (Fin 2) ℝ) p.1)
  · simp [jacobiDomAct]

/-- Exact left-action composition law `(g₁ * g₂) • p = g₁ • (g₂ • p)` on $\mathbb{H} \times
\mathbb{C}$ (`\label{thm:jacobi-domain-action}`). -/
theorem jacobiDomAct_mul (g₁ g₂ : JacobiGroup ℝ) (p : ℍ × ℂ) :
    jacobiDomAct (g₁ * g₂) p = jacobiDomAct g₁ (jacobiDomAct g₂ p) := by
  have hd₂ := UpperHalfPlane.denom_ne_zero (g₂.mat : GL (Fin 2) ℝ) p.1
  have hd₁ := UpperHalfPlane.denom_ne_zero (g₁.mat : GL (Fin 2) ℝ) (g₂.mat • p.1)
  have hd₁₂ := UpperHalfPlane.denom_ne_zero
    ((g₁.mat * g₂.mat : SpecialLinearGroup (Fin 2) ℝ) : GL (Fin 2) ℝ) p.1
  refine Prod.ext (mul_smul g₁.mat g₂.mat p.1) ?_
  simp only [jacobiDomAct_fst, jacobiDomAct_snd, JacobiGroup.mul_mat, JacobiGroup.mul_lam,
    JacobiGroup.mul_mu]
  rw [UpperHalfPlane.coe_specialLinearGroup_apply] at hd₁ ⊢
  simp only [Algebra.algebraMap_self, RingHom.id_apply, denom_sl2_apply,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    Complex.ofReal_add, Complex.ofReal_mul] at hd₂ hd₁ hd₁₂ ⊢
  field_simp [hd₂, hd₁, hd₁₂]
  ring

/-- Left `MulAction` of `JacobiGroup ℝ` on $\mathbb{H} \times \mathbb{C}$ via `jacobiDomAct`
(`\label{thm:jacobi-domain-action}`). -/
noncomputable instance : MulAction (JacobiGroup ℝ) (ℍ × ℂ) where
  smul := jacobiDomAct
  one_smul := jacobiDomAct_one
  mul_smul := jacobiDomAct_mul

theorem smul_def (g : JacobiGroup ℝ) (p : ℍ × ℂ) : g • p = jacobiDomAct g p := rfl

/-- Pure modular action of `JacobiGroup.ofSL2 M` on $\mathbb{H} \times \mathbb{C}$
(`\label{thm:jacobi-domain-action}`). -/
@[simp]
theorem jacobiDomAct_ofSL2 (M : SpecialLinearGroup (Fin 2) ℝ) (p : ℍ × ℂ) :
    jacobiDomAct (JacobiGroup.ofSL2 M) p =
      (M • p.1, p.2 / UpperHalfPlane.denom (M : GL (Fin 2) ℝ) p.1) := by
  ext
  · rfl
  · simp [jacobiDomAct]

/-- Pure elliptic lattice translation of `JacobiGroup.ofHeisenberg h` on $\mathbb{H} \times
\mathbb{C}$ (`\label{thm:jacobi-domain-action}`). -/
@[simp]
theorem jacobiDomAct_ofHeisenberg (h : PolarizedHeisenberg ℝ) (p : ℍ × ℂ) :
    jacobiDomAct (JacobiGroup.ofHeisenberg h) p =
      (p.1, p.2 + (h.lam : ℂ) * (p.1 : ℂ) + (h.mu : ℂ)) := by
  ext
  · exact congrArg UpperHalfPlane.coe (one_smul (SpecialLinearGroup (Fin 2) ℝ) p.1)
  · simp [jacobiDomAct]

/-- `JacobiGroup ℝ` acts transitively on $\mathbb{H} \times \mathbb{C}$
(`\label{thm:jacobi-domain-action}`). -/
instance isPretransitive_jacobiGroup_dom : MulAction.IsPretransitive (JacobiGroup ℝ) (ℍ × ℂ) := by
  refine MulAction.IsPretransitive.of_orbit (x₀ := (UpperHalfPlane.I, 0)) fun p ↦ ?_
  let M : SpecialLinearGroup (Fin 2) ℝ := p.1.toSL2R
  let d : ℂ := UpperHalfPlane.denom (M : GL (Fin 2) ℝ) UpperHalfPlane.I
  have hd : d ≠ 0 := UpperHalfPlane.denom_ne_zero (M : GL (Fin 2) ℝ) UpperHalfPlane.I
  let w : ℂ := p.2 * d
  refine ⟨JacobiGroup.ofSL2 M * JacobiGroup.ofHeisenberg ⟨w.im, w.re, 0⟩, ?_⟩
  rw [smul_def, jacobiDomAct_mul, jacobiDomAct_ofHeisenberg, jacobiDomAct_ofSL2]
  refine Prod.ext (UpperHalfPlane.toSL2R_smul_I p.1) ?_
  have hw : (0 : ℂ) + (w.im : ℂ) * (UpperHalfPlane.I : ℂ) + (w.re : ℂ) = w := by
    rw [UpperHalfPlane.coe_I, zero_add, add_comm]
    exact Complex.re_add_im w
  rw [hw]
  exact mul_div_cancel_right₀ p.2 hd

/-- An element $g \in \Gamma^J(\mathbb{R})$ fixes every point of $\mathbb{H} \times \mathbb{C}$ if
and only if $g.mat = 1$, $g.lam = 0$, and $g.mu = 0$ (its ineffective kernel is the central
subgroup) (`\label{thm:jacobi-domain-action}`). -/
theorem jacobiDomAct_fix_all_iff (g : JacobiGroup ℝ) :
    (∀ p : ℍ × ℂ, jacobiDomAct g p = p) ↔ g.mat = 1 ∧ g.lam = 0 ∧ g.mu = 0 := by
  constructor
  · intro hfix
    have hdI : UpperHalfPlane.denom (g.mat : GL (Fin 2) ℝ) UpperHalfPlane.I ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (g.mat : GL (Fin 2) ℝ) UpperHalfPlane.I
    have hz0 := congrArg Prod.snd (hfix (UpperHalfPlane.I, 0))
    simp only [jacobiDomAct_snd, zero_add, div_eq_zero_iff] at hz0
    have hlI : (g.lam : ℂ) * Complex.I + (g.mu : ℂ) = 0 := by
      simpa [UpperHalfPlane.coe_I] using hz0.resolve_right hdI
    have hlam : g.lam = 0 := by
      simpa using congrArg Complex.im hlI
    have hmu : g.mu = 0 := by
      simpa using congrArg Complex.re hlI
    have hz1 := congrArg Prod.snd (hfix (UpperHalfPlane.I, 1))
    simp only [jacobiDomAct_snd, hlam, hmu, Complex.ofReal_zero, zero_mul, add_zero] at hz1
    have hd1 : UpperHalfPlane.denom (g.mat : GL (Fin 2) ℝ) UpperHalfPlane.I = 1 :=
      ((div_eq_one_iff_eq hdI).mp hz1).symm
    rw [denom_sl2_apply, UpperHalfPlane.coe_I] at hd1
    have hc : g.mat 1 0 = 0 := by
      simpa using congrArg Complex.im hd1
    have hd : g.mat 1 1 = 1 := by
      simpa using congrArg Complex.re hd1
    have hdet := sl2_det_eq g.mat
    rw [hc, hd, mul_one, mul_zero, sub_zero] at hdet
    have hτ := congrArg (UpperHalfPlane.coe ∘ Prod.fst) (hfix (UpperHalfPlane.I, 0))
    simp only [Function.comp_apply, jacobiDomAct_fst, UpperHalfPlane.coe_specialLinearGroup_apply,
      Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I, hdet, hc, hd,
      Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, zero_add, div_one] at hτ
    have hb : g.mat 0 1 = 0 := by
      simpa using congrArg Complex.re hτ
    refine ⟨?_, hlam, hmu⟩
    ext i j
    fin_cases i
    · fin_cases j
      · exact hdet
      · exact hb
    · fin_cases j
      · exact hc
      · exact hd
  · rintro ⟨hM, hlam, hmu⟩ p
    have hg : g = JacobiGroup.ofHeisenberg ⟨0, 0, g.kap⟩ :=
      JacobiGroup.ext hM hlam hmu rfl
    rw [hg, jacobiDomAct_ofHeisenberg]
    simp

end DomainAction

end JacobiForm
