module

public import PaperLib.KnotTheory.TorusSkein.GL2Algebra
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The Queffelec–Wedrich $\mathfrak{gl}_2$-Skein Algebra of the Solid Torus

This module formalizes the commutative Queffelec–Wedrich $\mathfrak{gl}_2$-skein algebra
$G_t(S^1 \times \mathbb{D}) \cong R[u, w, w^{-1}]$ of the thickened solid torus over an arbitrary
commutative ring $R$, together with its canonical left $G_t(\mathbb{T})$-module structure at any
unit $t \in R^\times$, the projection map $\pi : G_t(\mathbb{T}) \to G_t(S^1 \times \mathbb{D})$,
and the orientation-reversing right-module twist $G_t(S^1 \times \mathbb{D})_\gamma$ for any
integer matrix $\gamma \in M_2(\mathbb{Z})$ with $\det(\gamma) = -1$.

The left torus action is constructed via the two-variable $\mathfrak{gl}_2$ quantum-torus Laurent
module $R[\mathbb{Z}^2]$ and the Weyl denominator embedding
$\iota : G_t(S^1 \times \mathbb{D}) \hookrightarrow R[\mathbb{Z}^2]$ with retraction
$r : R[\mathbb{Z}^2] \to G_t(S^1 \times \mathbb{D})$, establishing antisymmetric invariance
uniformly over every commutative ring $R$ (including rings of characteristic $2$).

## Main declarations

- `KnotTheory.GL2SolidTorusSkein`, `KnotTheory.GL2SolidTorusSkein.ofAddMonoidAlgebra`,
  `KnotTheory.GL2SolidTorusSkein.monomial`, `KnotTheory.GL2SolidTorusSkein.basis`,
  `KnotTheory.GL2SolidTorusSkein.wedge`, `KnotTheory.GL2SolidTorusSkein.core`,
  `KnotTheory.GL2SolidTorusSkein.schur`, `KnotTheory.GL2SolidTorusSkein.mem_span_schur_wedge`,
  `KnotTheory.GL2SolidTorusSkein.chebCore`, `KnotTheory.GL2SolidTorusSkein.chebCore_add_two`,
  `KnotTheory.GL2SolidTorusSkein.chebCore_mul_chebCore`
- `KnotTheory.GL2LaurentModule`, `KnotTheory.GL2LaurentModule.basisE`,
  `KnotTheory.GL2LaurentModule.delta`, `KnotTheory.GL2LaurentModule.laurentE1`,
  `KnotTheory.GL2LaurentModule.laurentE2`, `KnotTheory.GL2LaurentModule.laurentWedgeOp`,
  `KnotTheory.GL2LaurentModule.laurentCurveOp`,
  `KnotTheory.GL2LaurentModule.laurentLeftActAlgHom`
- `KnotTheory.GL2SolidTorusSkein.weylEmbed`, `KnotTheory.GL2SolidTorusSkein.weylRetract`,
  `KnotTheory.GL2SolidTorusSkein.weylRetract_weylEmbed`,
  `KnotTheory.GL2SolidTorusSkein.weylEmbed_injective`,
  `KnotTheory.GL2SolidTorusSkein.weylEmbed_weylRetract_laurentAct`
- `KnotTheory.GL2SolidTorusSkein.torusAct`,
  `KnotTheory.GL2SolidTorusSkein.instModuleGL2TorusSkein`,
  `KnotTheory.GL2SolidTorusSkein.weylEmbed_smul`,
  `KnotTheory.GL2SolidTorusSkein.proj`, `KnotTheory.GL2SolidTorusSkein.curve_zero_smul`,
  `KnotTheory.GL2SolidTorusSkein.wedge_zero_smul`,
  `KnotTheory.GL2SolidTorusRight`, `KnotTheory.GL2SolidTorusRight.equivSkein`,
  `KnotTheory.GL2SolidTorusRight.instRightModuleGL2TorusSkein`
-/

public section

namespace KnotTheory

/-! ### 1. The Commutative Solid Torus Skein Algebra -/

/-- The commutative Queffelec–Wedrich $\mathfrak{gl}_2$-skein algebra
$G_t(S^1 \times \mathbb{D}) \cong R[u, w, w^{-1}]$ of the thickened solid torus over a
commutative ring `R`, realized as a wrapper around `AddMonoidAlgebra R (ℕ × ℤ)`. -/
@[ext]
structure GL2SolidTorusSkein (R : Type*) [CommRing R] where
  /-- Underlying monoid-algebra coordinate representation in `AddMonoidAlgebra R (ℕ × ℤ)`. -/
  toAddMonoidAlgebra : AddMonoidAlgebra R (ℕ × ℤ)

namespace GL2SolidTorusSkein

section AlgebraCarrier
variable (R : Type*) [CommRing R]

/-- Zero element of `GL2SolidTorusSkein R`. -/
noncomputable instance instZero : Zero (GL2SolidTorusSkein R) := ⟨⟨0⟩⟩

/-- Multiplicative identity of `GL2SolidTorusSkein R`. -/
noncomputable instance instOne : One (GL2SolidTorusSkein R) := ⟨⟨1⟩⟩

/-- Addition on `GL2SolidTorusSkein R`. -/
noncomputable instance instAdd : Add (GL2SolidTorusSkein R) :=
  ⟨fun x y ↦ ⟨x.toAddMonoidAlgebra + y.toAddMonoidAlgebra⟩⟩

/-- Negation on `GL2SolidTorusSkein R`. -/
noncomputable instance instNeg : Neg (GL2SolidTorusSkein R) := ⟨fun x ↦ ⟨-x.toAddMonoidAlgebra⟩⟩

/-- Subtraction on `GL2SolidTorusSkein R`. -/
noncomputable instance instSub : Sub (GL2SolidTorusSkein R) :=
  ⟨fun x y ↦ ⟨x.toAddMonoidAlgebra - y.toAddMonoidAlgebra⟩⟩

/-- Multiplication on `GL2SolidTorusSkein R`. -/
noncomputable instance instMul : Mul (GL2SolidTorusSkein R) :=
  ⟨fun x y ↦ ⟨x.toAddMonoidAlgebra * y.toAddMonoidAlgebra⟩⟩

/-- Scalar multiplication on `GL2SolidTorusSkein R` inherited from `AddMonoidAlgebra R (ℕ × ℤ)`. -/
noncomputable instance instSMul {S : Type*} [SMul S (AddMonoidAlgebra R (ℕ × ℤ))] :
    SMul S (GL2SolidTorusSkein R) := ⟨fun s x ↦ ⟨s • x.toAddMonoidAlgebra⟩⟩

/-- Natural-number power on `GL2SolidTorusSkein R`. -/
noncomputable instance instPow : Pow (GL2SolidTorusSkein R) ℕ :=
  ⟨fun x n ↦ ⟨x.toAddMonoidAlgebra ^ n⟩⟩

/-- Natural-number cast into `GL2SolidTorusSkein R`. -/
noncomputable instance instNatCast : NatCast (GL2SolidTorusSkein R) := ⟨fun n ↦ ⟨(n : _)⟩⟩

/-- Integer cast into `GL2SolidTorusSkein R`. -/
noncomputable instance instIntCast : IntCast (GL2SolidTorusSkein R) := ⟨fun n ↦ ⟨(n : _)⟩⟩

@[simp, grind =] theorem toAddMonoidAlgebra_zero :
    (0 : GL2SolidTorusSkein R).toAddMonoidAlgebra = 0 := rfl

@[simp, grind =] theorem toAddMonoidAlgebra_one :
    (1 : GL2SolidTorusSkein R).toAddMonoidAlgebra = 1 := rfl

@[simp, grind =] theorem toAddMonoidAlgebra_add (x y : GL2SolidTorusSkein R) :
    (x + y).toAddMonoidAlgebra = x.toAddMonoidAlgebra + y.toAddMonoidAlgebra := rfl

@[simp, grind =] theorem toAddMonoidAlgebra_neg (x : GL2SolidTorusSkein R) :
    (-x).toAddMonoidAlgebra = -x.toAddMonoidAlgebra := rfl

@[simp, grind =] theorem toAddMonoidAlgebra_sub (x y : GL2SolidTorusSkein R) :
    (x - y).toAddMonoidAlgebra = x.toAddMonoidAlgebra - y.toAddMonoidAlgebra := rfl

@[simp, grind =] theorem toAddMonoidAlgebra_mul (x y : GL2SolidTorusSkein R) :
    (x * y).toAddMonoidAlgebra = x.toAddMonoidAlgebra * y.toAddMonoidAlgebra := rfl

@[simp, grind =] theorem toAddMonoidAlgebra_smul {S : Type*}
    [SMul S (AddMonoidAlgebra R (ℕ × ℤ))] (s : S) (x : GL2SolidTorusSkein R) :
    (s • x).toAddMonoidAlgebra = s • x.toAddMonoidAlgebra := rfl

/-- Additive abelian group structure on `GL2SolidTorusSkein R`. -/
noncomputable instance instAddCommGroup : AddCommGroup (GL2SolidTorusSkein R) :=
  Function.Injective.addCommGroup toAddMonoidAlgebra (fun _ _ ↦ GL2SolidTorusSkein.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Commutative ring structure on `GL2SolidTorusSkein R`. -/
noncomputable instance instCommRing : CommRing (GL2SolidTorusSkein R) :=
  Function.Injective.commRing toAddMonoidAlgebra (fun _ _ ↦ GL2SolidTorusSkein.ext)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `R`-module structure on `GL2SolidTorusSkein R`. -/
noncomputable instance instModule : Module R (GL2SolidTorusSkein R) :=
  Function.Injective.module R ⟨⟨toAddMonoidAlgebra, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ GL2SolidTorusSkein.ext) (fun _ _ ↦ rfl)

/-- Commutative `R`-algebra structure on `GL2SolidTorusSkein R`. -/
noncomputable instance instAlgebra : Algebra R (GL2SolidTorusSkein R) :=
  Algebra.ofModule
    (fun r x y ↦ GL2SolidTorusSkein.ext <|
      Algebra.smul_mul_assoc r x.toAddMonoidAlgebra y.toAddMonoidAlgebra)
    (fun r x y ↦ GL2SolidTorusSkein.ext <|
      Algebra.mul_smul_comm r x.toAddMonoidAlgebra y.toAddMonoidAlgebra)

/-- Canonical `R`-algebra isomorphism `AddMonoidAlgebra R (ℕ × ℤ) ≃ₐ[R] GL2SolidTorusSkein R`. -/
noncomputable def ofAddMonoidAlgebra : AddMonoidAlgebra R (ℕ × ℤ) ≃ₐ[R] GL2SolidTorusSkein R where
  toFun f := ⟨f⟩
  invFun x := x.toAddMonoidAlgebra
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' r := by
    apply GL2SolidTorusSkein.ext
    change algebraMap R (AddMonoidAlgebra R (ℕ × ℤ)) r =
      (algebraMap R (GL2SolidTorusSkein R) r).toAddMonoidAlgebra
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl

/-- Definitional formula for `GL2SolidTorusSkein.ofAddMonoidAlgebra`. -/
theorem ofAddMonoidAlgebra_def (f : AddMonoidAlgebra R (ℕ × ℤ)) :
    ofAddMonoidAlgebra R f = ⟨f⟩ := by rfl

@[simp, grind =] theorem toAddMonoidAlgebra_ofAddMonoidAlgebra (f : AddMonoidAlgebra R (ℕ × ℤ)) :
    (ofAddMonoidAlgebra R f).toAddMonoidAlgebra = f := by rfl

@[simp, grind =] theorem ofAddMonoidAlgebra_symm_apply (x : GL2SolidTorusSkein R) :
    (ofAddMonoidAlgebra R).symm x = x.toAddMonoidAlgebra := by rfl

/-- Over any nontrivial commutative ring `R`, `GL2SolidTorusSkein R` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (GL2SolidTorusSkein R) :=
  (ofAddMonoidAlgebra R).symm.toEquiv.nontrivial

/-- The monomial basis element $u^d w^l \in G_t(S^1 \times \mathbb{D})$ for $d \in \mathbb{N}$
and $l \in \mathbb{Z}$. -/
noncomputable def monomial (d : ℕ) (l : ℤ) : GL2SolidTorusSkein R :=
  ofAddMonoidAlgebra R (AddMonoidAlgebra.single (d, l) (1 : R))

/-- Definitional formula for `GL2SolidTorusSkein.monomial`. -/
theorem monomial_def (d : ℕ) (l : ℤ) :
    monomial R d l = ofAddMonoidAlgebra R (AddMonoidAlgebra.single (d, l) (1 : R)) := by rfl

@[simp, grind =] theorem toAddMonoidAlgebra_monomial (d : ℕ) (l : ℤ) :
    (monomial R d l).toAddMonoidAlgebra = AddMonoidAlgebra.single (d, l) (1 : R) := by
  rw [monomial_def, toAddMonoidAlgebra_ofAddMonoidAlgebra]

private noncomputable def toFinsuppEquiv : GL2SolidTorusSkein R ≃ₗ[R] ((ℕ × ℤ) →₀ R) where
  toFun x := x.toAddMonoidAlgebra.coeff
  invFun f := ⟨AddMonoidAlgebra.ofCoeff f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `R`-module basis $\{u^d w^l \mid (d, l) \in \mathbb{N} \times \mathbb{Z}\}$ of
`GL2SolidTorusSkein R`. -/
noncomputable def basis : Module.Basis (ℕ × ℤ) R (GL2SolidTorusSkein R) :=
  Module.Basis.ofRepr (toFinsuppEquiv R)

@[simp, grind =] theorem basis_apply (p : ℕ × ℤ) : basis R p = monomial R p.1 p.2 := by
  apply GL2SolidTorusSkein.ext
  change AddMonoidAlgebra.ofCoeff (Finsupp.single p (1 : R)) =
    AddMonoidAlgebra.single (p.1, p.2) 1
  rfl

@[simp, grind =] theorem basis_repr (x : GL2SolidTorusSkein R) :
    (basis R).repr x = x.toAddMonoidAlgebra.coeff := by rfl

@[simp, grind =] theorem monomial_zero_zero : monomial R 0 0 = 1 :=
  GL2SolidTorusSkein.ext rfl

@[simp, grind =] theorem monomial_mul_monomial (d₁ : ℕ) (l₁ : ℤ) (d₂ : ℕ) (l₂ : ℤ) :
    monomial R d₁ l₁ * monomial R d₂ l₂ = monomial R (d₁ + d₂) (l₁ + l₂) := by
  apply GL2SolidTorusSkein.ext
  rw [toAddMonoidAlgebra_mul, toAddMonoidAlgebra_monomial, toAddMonoidAlgebra_monomial,
    toAddMonoidAlgebra_monomial, AddMonoidAlgebra.single_mul_single, one_mul]; rfl

variable {R} in
/-- Two `R`-linear maps out of `GL2SolidTorusSkein R` agree whenever they agree on every
monomial `monomial R d l`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : GL2SolidTorusSkein R →ₗ[R] M}
    (h : ∀ (d : ℕ) (l : ℤ), f (monomial R d l) = g (monomial R d l)) : f = g :=
  (basis R).ext fun p ↦ by simpa [basis_apply] using h p.1 p.2

/-- The exterior (2-labeled) solid-torus core generator $w^l \in G_t(S^1 \times \mathbb{D})$. -/
noncomputable def wedge (l : ℤ) : GL2SolidTorusSkein R := monomial R 0 l

/-- Definitional formula for `GL2SolidTorusSkein.wedge`. -/
theorem wedge_def (l : ℤ) : wedge R l = monomial R 0 l := by rfl

@[simp, grind =] theorem wedge_zero : wedge R 0 = 1 := monomial_zero_zero R

@[simp, grind =] theorem wedge_mul_wedge (l₁ l₂ : ℤ) :
    wedge R l₁ * wedge R l₂ = wedge R (l₁ + l₂) := by
  rw [wedge_def, wedge_def, wedge_def, monomial_mul_monomial, zero_add]

/-- Right inverse identity $w^l \cdot w^{-l} = 1$ in `GL2SolidTorusSkein R`. -/
theorem wedge_mul_wedge_neg (l : ℤ) : wedge R l * wedge R (-l) = 1 := by
  rw [wedge_mul_wedge, add_neg_cancel, wedge_zero]

/-- Left inverse identity $w^{-l} \cdot w^l = 1$ in `GL2SolidTorusSkein R`. -/
theorem wedge_neg_mul_wedge (l : ℤ) : wedge R (-l) * wedge R l = 1 := by
  rw [mul_comm, wedge_mul_wedge_neg]

/-- Every exterior solid-torus generator $w^l$ is a unit with inverse $w^{-l}$. -/
theorem wedge_isUnit (l : ℤ) : IsUnit (wedge R l) :=
  ⟨⟨wedge R l, wedge R (-l), wedge_mul_wedge_neg R l, wedge_neg_mul_wedge R l⟩, rfl⟩

/-- The oriented parallel-cabled core curve $c_n \in G_t(S^1 \times \mathbb{D})$: for $n \ge 0$ it
equals $u^n$, and for $n < 0$ it equals $u^{-n} w^n$. -/
noncomputable def core (n : ℤ) : GL2SolidTorusSkein R :=
  if 0 ≤ n then monomial R n.toNat 0 else monomial R (-n).toNat n

/-- Definitional formula for `GL2SolidTorusSkein.core`. -/
theorem core_def (n : ℤ) :
    core R n = if 0 ≤ n then monomial R n.toNat 0 else monomial R (-n).toNat n := by rfl

@[simp, grind =] theorem core_zero : core R 0 = 1 := by simp [core_def]

/-- Positive unit core curve: $c_1 = u = u^1 w^0$. -/
theorem core_one : core R 1 = monomial R 1 0 := by simp [core_def]

/-- Negative unit core curve: $c_{-1} = u w^{-1}$. -/
theorem core_neg_one : core R (-1) = monomial R 1 (-1) := by simp [core_def]

/-- Nonnegative integer core curve: $c_n = u^n$ for $n \in \mathbb{N}$. -/
theorem core_natCast (n : ℕ) : core R (n : ℤ) = monomial R n 0 := by simp [core_def]

/-- Factorization of a monomial $u^d w^l = c_d \cdot w^l$. -/
theorem monomial_eq_core_mul_wedge (d : ℕ) (l : ℤ) :
    monomial R d l = core R d * wedge R l := by
  rw [core_natCast, wedge_def, monomial_mul_monomial, add_zero, zero_add]

/-- Orientation-reversal identity for core curves: $c_n \cdot w^{-n} = c_{-n}$. -/
theorem core_mul_wedge_neg (n : ℤ) : core R n * wedge R (-n) = core R (-n) := by
  rw [core_def, core_def, wedge_def]
  split_ifs
  · have hn : n = 0 := by omega
    subst hn; simp
  · simp [monomial_mul_monomial]
  · simp [monomial_mul_monomial]
  · omega

/-- Product of two nonnegative core curves: $c_m c_n = c_{m + n}$ for $m, n \ge 0$. -/
theorem core_mul_core_of_nonneg {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    core R m * core R n = core R (m + n) := by
  have hmn : 0 ≤ m + n := add_nonneg hm hn
  simp [core_def, hm, hn, hmn, Int.toNat_add hm hn]

/-- Product of two nonpositive core curves: $c_m c_n = c_{m + n}$ for $m, n \le 0$. -/
theorem core_mul_core_of_nonpos {m n : ℤ} (hm : m ≤ 0) (hn : n ≤ 0) :
    core R m * core R n = core R (m + n) := by
  rcases eq_or_lt_of_le hm with rfl | hm'
  · simp
  · rcases eq_or_lt_of_le hn with rfl | hn'
    · simp
    · have hmn : m + n < 0 := add_neg hm' hn'
      rw [core_def, core_def, core_def]
      split_ifs <;> try omega
      rw [monomial_mul_monomial, neg_add,
        Int.toNat_add (le_of_lt (neg_pos.mpr hm')) (le_of_lt (neg_pos.mpr hn'))]

/-- Product of two same-sign core curves: $c_m c_n = c_{m + n}$ whenever $mn \ge 0$. -/
theorem core_mul_core_of_mul_nonneg {m n : ℤ} (h : 0 ≤ m * n) :
    core R m * core R n = core R (m + n) := by
  rcases mul_nonneg_iff.mp h with ⟨hm, hn⟩ | ⟨hm, hn⟩
  · exact core_mul_core_of_nonneg R hm hn
  · exact core_mul_core_of_nonpos R hm hn

/-- Oppositely oriented core curves multiply as $c_1 \cdot c_{-1} = c_2 \cdot w^{-1}$. -/
theorem core_one_mul_core_neg_one : core R 1 * core R (-1) = core R 2 * wedge R (-1) := by
  rw [core_one, core_neg_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, core_natCast, wedge_def,
    monomial_mul_monomial, monomial_mul_monomial]

/-- Over any nontrivial ring `R`, $c_1 \cdot c_{-1} \neq c_{1 + (-1)} = 1$. -/
theorem core_one_mul_core_neg_one_ne_one [Nontrivial R] :
    core R 1 * core R (-1) ≠ core R (1 + (-1)) := by
  intro h
  have h0 := congrArg (fun x : GL2SolidTorusSkein R ↦ x.toAddMonoidAlgebra.coeff (0 : ℕ × ℤ)) h
  rw [core_one, core_neg_one, monomial_mul_monomial, add_neg_cancel, core_zero,
    toAddMonoidAlgebra_monomial, toAddMonoidAlgebra_one,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_one_zero] at h0
  simp [Prod.zero_eq_mk] at h0

/-! ### 2. Schur and Chebyshev Elements of the Solid Torus -/

/-- The $d$-th Schur polynomial element $S_d(u, w) \in G_t(S^1 \times \mathbb{D})$, defined by
$S_0 = 1$, $S_1 = c_1$, and $S_{d + 2} = c_1 S_{d + 1} - w S_d$. -/
noncomputable def schur : ℕ → GL2SolidTorusSkein R
  | 0 => 1
  | 1 => core R 1
  | d + 2 => core R 1 * schur (d + 1) - wedge R 1 * schur d

@[simp, grind =] theorem schur_zero : schur R 0 = 1 := by rfl

@[simp, grind =] theorem schur_one : schur R 1 = core R 1 := by rfl

/-- Three-term recurrence for Schur elements: $S_{d + 2} = c_1 S_{d + 1} - w S_d$. -/
theorem schur_add_two (d : ℕ) :
    schur R (d + 2) = core R 1 * schur R (d + 1) - wedge R 1 * schur R d := by rfl

/-- The elements $S_d \cdot w^l$ ($d \in \mathbb{N}$, $l \in \mathbb{Z}$) span
`GL2SolidTorusSkein R` as an `R`-module. -/
theorem mem_span_schur_wedge (f : GL2SolidTorusSkein R) :
    f ∈ Submodule.span R {x | ∃ (d : ℕ) (l : ℤ), x = schur R d * wedge R l} := by
  set S : Submodule R (GL2SolidTorusSkein R) :=
    Submodule.span R {x | ∃ (d : ℕ) (l : ℤ), x = schur R d * wedge R l}
  have hgen : ∀ (d : ℕ) (l : ℤ), schur R d * wedge R l ∈ S :=
    fun d l ↦ Submodule.subset_span ⟨d, l, rfl⟩
  have hmul : ∀ x ∈ S, core R 1 * x ∈ S := fun x hx ↦
    Submodule.span_induction
      (fun y ⟨d, l, hy⟩ ↦ by
        subst hy
        cases d with
        | zero => rw [schur_zero, one_mul, ← schur_one]; exact hgen 1 l
        | succ d =>
          have h1 : core R 1 * schur R (d + 1) = schur R (d + 2) + wedge R 1 * schur R d :=
            eq_add_of_sub_eq (schur_add_two R d).symm
          rw [← mul_assoc, h1, add_mul, mul_comm (wedge R 1) (schur R d), mul_assoc,
            wedge_mul_wedge, add_comm (1 : ℤ) l]
          exact S.add_mem (hgen (d + 2) l) (hgen d (l + 1)))
      (by rw [mul_zero]; exact S.zero_mem)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact S.add_mem ha hb)
      (fun r _ _ ha ↦ by rw [Algebra.mul_smul_comm]; exact S.smul_mem r ha) hx
  have hmon : ∀ (d : ℕ) (l : ℤ), monomial R d l ∈ S := by
    intro d
    induction d with
    | zero => intro l; simpa [schur_zero, wedge_def] using hgen 0 l
    | succ d ih =>
      intro l
      rw [show monomial R (d + 1) l = core R 1 * monomial R d l by
        rw [core_one, monomial_mul_monomial, zero_add, add_comm 1 d]]
      exact hmul _ (ih l)
  rw [← (basis R).linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum]
  refine S.sum_mem fun p _ ↦ S.smul_mem _ ?_
  rw [basis_apply]; exact hmon p.1 p.2

private noncomputable def chebCoreNat : ℕ → GL2SolidTorusSkein R
  | 0 => (2 : R) • 1
  | 1 => core R 1
  | d + 2 => core R 1 * chebCoreNat (d + 1) - wedge R 1 * chebCoreNat d

/-- The $k$-th Chebyshev (power-sum) core element $T_k \in G_t(S^1 \times \mathbb{D})$ for
$k \in \mathbb{Z}$, characterized by $T_0 = 2 \cdot 1$, $T_1 = c_1$,
$T_{k + 2} = c_1 T_{k + 1} - w T_k$, and $T_k w^{-k} = T_{-k}$. -/
noncomputable def chebCore (k : ℤ) : GL2SolidTorusSkein R :=
  if 0 ≤ k then chebCoreNat R k.toNat else chebCoreNat R (-k).toNat * wedge R k

@[simp, grind =] theorem chebCore_zero : chebCore R 0 = (2 : R) • (1 : GL2SolidTorusSkein R) := by
  simp [chebCore, chebCoreNat]

@[simp, grind =] theorem chebCore_one : chebCore R 1 = core R 1 := by
  simp [chebCore, chebCoreNat]

@[simp, grind =] theorem chebCore_neg_one : chebCore R (-1) = core R (-1) := by
  simp [chebCore, chebCoreNat, core_one, core_neg_one, wedge_def]

/-- Orientation-reversal identity for Chebyshev core elements: $T_k \cdot w^{-k} = T_{-k}$. -/
theorem chebCore_mul_wedge_neg (k : ℤ) : chebCore R k * wedge R (-k) = chebCore R (-k) := by
  rw [chebCore, chebCore]
  split_ifs
  · have hk : k = 0 := by omega
    subst hk; simp
  · rw [neg_neg]
  · rw [mul_assoc, wedge_mul_wedge_neg, mul_one]
  · omega

end AlgebraCarrier

end GL2SolidTorusSkein

/-! ### 3. The $\mathfrak{gl}_2$ Quantum-Torus Laurent Module -/

/-- The two-variable Laurent module $R[\mathbb{Z}^2] = (\mathbb{Z} \times \mathbb{Z}) \to_0 R$
carrying the canonical left $G_t(\mathbb{T})$-representation. -/
abbrev GL2LaurentModule (R : Type*) [Zero R] : Type _ := (ℤ × ℤ) →₀ R

namespace GL2LaurentModule

section LaurentOperators
variable (R : Type*) [CommRing R]

/-- Standard basis vector $e_{(a, b)} \in R[\mathbb{Z}^2]$. -/
noncomputable def basisE (a b : ℤ) : GL2LaurentModule R := Finsupp.single (a, b) (1 : R)

/-- Definitional formula for `GL2LaurentModule.basisE`. -/
theorem basisE_def (a b : ℤ) : basisE R a b = Finsupp.single (a, b) (1 : R) := by rfl

/-- The Weyl denominator vector $\Delta = e_{(1, 0)} - e_{(0, 1)} \in R[\mathbb{Z}^2]$. -/
noncomputable def delta : GL2LaurentModule R := basisE R 1 0 - basisE R 0 1

/-- Definitional formula for `GL2LaurentModule.delta`. -/
theorem delta_def : delta R = basisE R 1 0 - basisE R 0 1 := by rfl

variable {R} in
/-- Two `R`-linear maps out of `GL2LaurentModule R` agree whenever they agree on every basis
vector `basisE R a b`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : GL2LaurentModule R →ₗ[R] M}
    (h : ∀ a b : ℤ, f (basisE R a b) = g (basisE R a b)) : f = g :=
  Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring (by simpa [basisE_def] using h p.1 p.2)

variable (t : Rˣ)

/-- First quantum-torus shift operator $E_1(m, n)$ on `GL2LaurentModule R`:
$E_1(m, n)(e_{(a, b)}) = t^{n(1 - 2b)} e_{(a + m, b)}$. -/
noncomputable def laurentE1 (m n : ℤ) : GL2LaurentModule R →ₗ[R] GL2LaurentModule R :=
  Finsupp.linearCombination R fun p : ℤ × ℤ ↦
    (t ^ (n * (1 - 2 * p.2)) : Rˣ) • basisE R (p.1 + m) p.2

/-- Definitional formula for `GL2LaurentModule.laurentE1`. -/
theorem laurentE1_def (m n : ℤ) :
    laurentE1 R t m n = Finsupp.linearCombination R fun p : ℤ × ℤ ↦
      (t ^ (n * (1 - 2 * p.2)) : Rˣ) • basisE R (p.1 + m) p.2 := by rfl

@[simp, grind =] theorem laurentE1_basisE (m n a b : ℤ) :
    laurentE1 R t m n (basisE R a b) = (t ^ (n * (1 - 2 * b)) : Rˣ) • basisE R (a + m) b := by
  simp [laurentE1_def, basisE_def]

/-- Second quantum-torus shift operator $E_2(m, n)$ on `GL2LaurentModule R`:
$E_2(m, n)(e_{(a, b)}) = t^{n(1 - 2a)} e_{(a, b + m)}$. -/
noncomputable def laurentE2 (m n : ℤ) : GL2LaurentModule R →ₗ[R] GL2LaurentModule R :=
  Finsupp.linearCombination R fun p : ℤ × ℤ ↦
    (t ^ (n * (1 - 2 * p.1)) : Rˣ) • basisE R p.1 (p.2 + m)

/-- Definitional formula for `GL2LaurentModule.laurentE2`. -/
theorem laurentE2_def (m n : ℤ) :
    laurentE2 R t m n = Finsupp.linearCombination R fun p : ℤ × ℤ ↦
      (t ^ (n * (1 - 2 * p.1)) : Rˣ) • basisE R p.1 (p.2 + m) := by rfl

@[simp, grind =] theorem laurentE2_basisE (m n a b : ℤ) :
    laurentE2 R t m n (basisE R a b) = (t ^ (n * (1 - 2 * a)) : Rˣ) • basisE R a (b + m) := by
  simp [laurentE2_def, basisE_def]

/-- Exterior quantum-torus operator $W(r, s)$ on `GL2LaurentModule R`:
$W(r, s)(e_{(a, b)}) = t^{2s(1 - a - b - r)} e_{(a + r, b + r)}$. -/
noncomputable def laurentWedgeOp (r s : ℤ) : GL2LaurentModule R →ₗ[R] GL2LaurentModule R :=
  Finsupp.linearCombination R fun p : ℤ × ℤ ↦
    (t ^ (2 * s * (1 - p.1 - p.2 - r)) : Rˣ) • basisE R (p.1 + r) (p.2 + r)

/-- Definitional formula for `GL2LaurentModule.laurentWedgeOp`. -/
theorem laurentWedgeOp_def (r s : ℤ) :
    laurentWedgeOp R t r s = Finsupp.linearCombination R fun p : ℤ × ℤ ↦
      (t ^ (2 * s * (1 - p.1 - p.2 - r)) : Rˣ) • basisE R (p.1 + r) (p.2 + r) := by rfl

@[simp, grind =] theorem laurentWedgeOp_basisE (r s a b : ℤ) :
    laurentWedgeOp R t r s (basisE R a b) =
      (t ^ (2 * s * (1 - a - b - r)) : Rˣ) • basisE R (a + r) (b + r) := by
  simp [laurentWedgeOp_def, basisE_def]

/-- Curve operator $C(m, n) = E_1(m, n) + E_2(m, n)$ on `GL2LaurentModule R`. -/
noncomputable def laurentCurveOp (m n : ℤ) : GL2LaurentModule R →ₗ[R] GL2LaurentModule R :=
  laurentE1 R t m n + laurentE2 R t m n

/-- Definitional formula for `GL2LaurentModule.laurentCurveOp`. -/
theorem laurentCurveOp_def (m n : ℤ) :
    laurentCurveOp R t m n = laurentE1 R t m n + laurentE2 R t m n := by rfl

@[simp, grind =] theorem laurentCurveOp_basisE (m n a b : ℤ) :
    laurentCurveOp R t m n (basisE R a b) =
      (t ^ (n * (1 - 2 * b)) : Rˣ) • basisE R (a + m) b +
      (t ^ (n * (1 - 2 * a)) : Rˣ) • basisE R a (b + m) := by
  simp [laurentCurveOp_def]

private lemma linearMap_smul_units (f : GL2LaurentModule R →ₗ[R] GL2LaurentModule R)
    (u : Rˣ) (v : GL2LaurentModule R) : f (u • v) = u • f v := by
  rw [Units.smul_def, Units.smul_def, map_smul]

private lemma laurentE1_comp_laurentE1 (m n r s : ℤ) :
    laurentE1 R t m n * laurentE1 R t r s = laurentE1 R t (m + r) (n + s) := by
  refine linearMap_ext fun a b ↦ ?_
  change laurentE1 R t m n (laurentE1 R t r s (basisE R a b)) = _
  rw [laurentE1_basisE, linearMap_smul_units, laurentE1_basisE, laurentE1_basisE,
    smul_smul, ← zpow_add]
  congr 1 <;> (congr 1; ring)

private lemma laurentE2_comp_laurentE2 (m n r s : ℤ) :
    laurentE2 R t m n * laurentE2 R t r s = laurentE2 R t (m + r) (n + s) := by
  refine linearMap_ext fun a b ↦ ?_
  change laurentE2 R t m n (laurentE2 R t r s (basisE R a b)) = _
  rw [laurentE2_basisE, linearMap_smul_units, laurentE2_basisE, laurentE2_basisE,
    smul_smul, ← zpow_add]
  congr 1 <;> (congr 1; ring)

private lemma laurentE1_comp_laurentE2 (m n r s : ℤ) :
    laurentE1 R t m n * laurentE2 R t r s =
      laurentE1 R t (m - r) (n - s) * laurentWedgeOp R t r s := by
  refine linearMap_ext fun a b ↦ ?_
  change laurentE1 R t m n (laurentE2 R t r s (basisE R a b)) =
    laurentE1 R t (m - r) (n - s) (laurentWedgeOp R t r s (basisE R a b))
  rw [laurentE2_basisE, linearMap_smul_units, laurentE1_basisE, laurentWedgeOp_basisE,
    linearMap_smul_units, laurentE1_basisE, smul_smul, smul_smul, ← zpow_add, ← zpow_add]
  congr 1 <;> (congr 1; ring)

private lemma laurentE2_comp_laurentE1 (m n r s : ℤ) :
    laurentE2 R t m n * laurentE1 R t r s =
      laurentE2 R t (m - r) (n - s) * laurentWedgeOp R t r s := by
  refine linearMap_ext fun a b ↦ ?_
  change laurentE2 R t m n (laurentE1 R t r s (basisE R a b)) =
    laurentE2 R t (m - r) (n - s) (laurentWedgeOp R t r s (basisE R a b))
  rw [laurentE1_basisE, linearMap_smul_units, laurentE2_basisE, laurentWedgeOp_basisE,
    linearMap_smul_units, laurentE2_basisE, smul_smul, smul_smul, ← zpow_add, ← zpow_add]
  congr 1 <;> (congr 1; ring)

private lemma laurentE1_comp_laurentWedgeOp (m n r s : ℤ) :
    laurentE1 R t m n * laurentWedgeOp R t r s =
      (t ^ (2 * (m * s - n * r)) : Rˣ) • (laurentWedgeOp R t r s * laurentE1 R t m n) := by
  refine linearMap_ext fun a b ↦ ?_
  change laurentE1 R t m n (laurentWedgeOp R t r s (basisE R a b)) =
    (t ^ (2 * (m * s - n * r)) : Rˣ) • laurentWedgeOp R t r s (laurentE1 R t m n (basisE R a b))
  rw [laurentWedgeOp_basisE, linearMap_smul_units, laurentE1_basisE, laurentE1_basisE,
    linearMap_smul_units, laurentWedgeOp_basisE, smul_smul, smul_smul, smul_smul,
    ← zpow_add, ← zpow_add, ← zpow_add]
  congr 1 <;> (congr 1; ring)

private lemma laurentE2_comp_laurentWedgeOp (m n r s : ℤ) :
    laurentE2 R t m n * laurentWedgeOp R t r s =
      (t ^ (2 * (m * s - n * r)) : Rˣ) • (laurentWedgeOp R t r s * laurentE2 R t m n) := by
  refine linearMap_ext fun a b ↦ ?_
  change laurentE2 R t m n (laurentWedgeOp R t r s (basisE R a b)) =
    (t ^ (2 * (m * s - n * r)) : Rˣ) • laurentWedgeOp R t r s (laurentE2 R t m n (basisE R a b))
  rw [laurentWedgeOp_basisE, linearMap_smul_units, laurentE2_basisE, laurentE2_basisE,
    linearMap_smul_units, laurentWedgeOp_basisE, smul_smul, smul_smul, smul_smul,
    ← zpow_add, ← zpow_add, ← zpow_add]
  congr 1 <;> (congr 1; ring)

private lemma laurentE1_comp_laurentWedgeOp_neg (m n : ℤ) :
    laurentE1 R t m n * laurentWedgeOp R t (-m) (-n) = laurentE2 R t (-m) (-n) := by
  refine linearMap_ext fun a b ↦ ?_
  change laurentE1 R t m n (laurentWedgeOp R t (-m) (-n) (basisE R a b)) = _
  rw [laurentWedgeOp_basisE, linearMap_smul_units, laurentE1_basisE, laurentE2_basisE,
    smul_smul, ← zpow_add]
  congr 1 <;> (congr 1; ring)

private lemma laurentE2_comp_laurentWedgeOp_neg (m n : ℤ) :
    laurentE2 R t m n * laurentWedgeOp R t (-m) (-n) = laurentE1 R t (-m) (-n) := by
  refine linearMap_ext fun a b ↦ ?_
  change laurentE2 R t m n (laurentWedgeOp R t (-m) (-n) (basisE R a b)) = _
  rw [laurentWedgeOp_basisE, linearMap_smul_units, laurentE2_basisE, laurentE1_basisE,
    smul_smul, ← zpow_add]
  congr 1 <;> (congr 1; ring)

private lemma laurentWedgeOp_comp_laurentWedgeOp (m n r s : ℤ) :
    laurentWedgeOp R t m n * laurentWedgeOp R t r s =
      (t ^ (2 * (m * s - n * r)) : Rˣ) • laurentWedgeOp R t (m + r) (n + s) := by
  refine linearMap_ext fun a b ↦ ?_
  change laurentWedgeOp R t m n (laurentWedgeOp R t r s (basisE R a b)) =
    (t ^ (2 * (m * s - n * r)) : Rˣ) • laurentWedgeOp R t (m + r) (n + s) (basisE R a b)
  rw [laurentWedgeOp_basisE, linearMap_smul_units, laurentWedgeOp_basisE, laurentWedgeOp_basisE,
    smul_smul, smul_smul, ← zpow_add, ← zpow_add]
  congr 1
  · congr 1; ring
  · congr 1 <;> ring

/-- The canonical `R`-algebra homomorphism
`GL2TorusSkein R t →ₐ[R] Module.End R (GL2LaurentModule R)` defining the left
$G_t(\mathbb{T})$-action on the $\mathfrak{gl}_2$ Laurent module. -/
noncomputable def laurentLeftActAlgHom :
    GL2TorusSkein R t →ₐ[R] Module.End R (GL2LaurentModule R) :=
  GL2TorusSkein.liftAlgHom R t (laurentCurveOp R t) (laurentWedgeOp R t)
    (fun m n r s ↦ by
      simp only [laurentCurveOp_def, add_mul, mul_add]
      rw [laurentE1_comp_laurentE1, laurentE2_comp_laurentE2,
        laurentE1_comp_laurentE2, laurentE2_comp_laurentE1]
      abel)
    (fun m n r s ↦ by
      simp only [laurentCurveOp_def, add_mul, mul_add, smul_add]
      rw [laurentE1_comp_laurentWedgeOp, laurentE2_comp_laurentWedgeOp])
    (fun m n ↦ by
      simp only [laurentCurveOp_def, add_mul]
      rw [laurentE1_comp_laurentWedgeOp_neg, laurentE2_comp_laurentWedgeOp_neg, add_comm])
    (laurentWedgeOp_comp_laurentWedgeOp R t)
    (linearMap_ext fun a b ↦ by simp [two_smul])
    (linearMap_ext fun a b ↦ by simp)

@[simp, grind =] theorem laurentLeftActAlgHom_curve (m n : ℤ) :
    laurentLeftActAlgHom R t (GL2TorusSkein.curve R t m n) = laurentCurveOp R t m n :=
  GL2TorusSkein.liftAlgHom_curve R t _ _ _ _ _ _ _ _ m n

@[simp, grind =] theorem laurentLeftActAlgHom_wedge (r s : ℤ) :
    laurentLeftActAlgHom R t (GL2TorusSkein.wedge R t r s) = laurentWedgeOp R t r s :=
  GL2TorusSkein.liftAlgHom_wedge R t _ _ _ _ _ _ _ _ r s

end LaurentOperators

end GL2LaurentModule

/-! ### 4. Weyl Denominator Embedding, Retraction, and Antisymmetric Invariance -/

namespace GL2SolidTorusSkein

section WeylEmbedding
open GL2LaurentModule
variable (R : Type*) [CommRing R]

private lemma laurentCurveOp_zero_right_eq (t : Rˣ) (m : ℤ) :
    laurentCurveOp R t m 0 = laurentCurveOp R 1 m 0 :=
  GL2LaurentModule.linearMap_ext fun a b ↦ by simp

private lemma laurentWedgeOp_zero_right_eq (t : Rˣ) (r : ℤ) :
    laurentWedgeOp R t r 0 = laurentWedgeOp R 1 r 0 :=
  GL2LaurentModule.linearMap_ext fun a b ↦ by simp

private noncomputable def weylMonoidHom :
    Multiplicative (ℕ × ℤ) →* Module.End R (GL2LaurentModule R) where
  toFun p :=
    laurentCurveOp R 1 1 0 ^ (Multiplicative.toAdd p).1 *
      laurentWedgeOp R 1 (Multiplicative.toAdd p).2 0
  map_one' := by
    change laurentCurveOp R 1 1 0 ^ 0 * laurentWedgeOp R 1 0 0 = 1
    rw [pow_zero, one_mul]
    exact GL2LaurentModule.linearMap_ext fun a b ↦ by simp
  map_mul' p q := by
    rcases hp : Multiplicative.toAdd p with ⟨d₁, l₁⟩
    rcases hq : Multiplicative.toAdd q with ⟨d₂, l₂⟩
    have hcomm : Commute (laurentWedgeOp R 1 l₁ 0) (laurentCurveOp R 1 1 0) := by
      refine GL2LaurentModule.linearMap_ext fun a b ↦ ?_
      change laurentWedgeOp R 1 l₁ 0 (laurentCurveOp R 1 1 0 (basisE R a b)) =
        laurentCurveOp R 1 1 0 (laurentWedgeOp R 1 l₁ 0 (basisE R a b))
      simp only [laurentCurveOp_basisE, laurentWedgeOp_basisE, one_zpow, one_smul, map_add]
      congr 1 <;> (congr 1; ring)
    have hwedge : laurentWedgeOp R 1 l₁ 0 * laurentWedgeOp R 1 l₂ 0 =
        laurentWedgeOp R 1 (l₁ + l₂) 0 := by
      refine GL2LaurentModule.linearMap_ext fun a b ↦ ?_
      change laurentWedgeOp R 1 l₁ 0 (laurentWedgeOp R 1 l₂ 0 (basisE R a b)) =
        laurentWedgeOp R 1 (l₁ + l₂) 0 (basisE R a b)
      simp only [laurentWedgeOp_basisE, one_zpow, one_smul]
      congr 1 <;> ring
    have hpq : Multiplicative.toAdd (p * q) = (d₁ + d₂, l₁ + l₂) := by
      change Multiplicative.toAdd p + Multiplicative.toAdd q = _
      rw [hp, hq]; rfl
    rw [hpq]
    change laurentCurveOp R 1 1 0 ^ (d₁ + d₂) * laurentWedgeOp R 1 (l₁ + l₂) 0 =
      laurentCurveOp R 1 1 0 ^ d₁ * laurentWedgeOp R 1 l₁ 0 *
        (laurentCurveOp R 1 1 0 ^ d₂ * laurentWedgeOp R 1 l₂ 0)
    rw [pow_add, ← hwedge, mul_assoc, ← mul_assoc (laurentCurveOp R 1 1 0 ^ d₂),
      ← (hcomm.pow_right d₂).eq, mul_assoc, mul_assoc]

private noncomputable def weylAct :
    GL2SolidTorusSkein R →ₐ[R] Module.End R (GL2LaurentModule R) :=
  (AddMonoidAlgebra.lift R (Module.End R (GL2LaurentModule R)) (ℕ × ℤ)
    (weylMonoidHom R)).comp (ofAddMonoidAlgebra R).symm.toAlgHom

private lemma weylAct_monomial (d : ℕ) (l : ℤ) :
    weylAct R (monomial R d l) = laurentCurveOp R 1 1 0 ^ d * laurentWedgeOp R 1 l 0 := by
  change AddMonoidAlgebra.lift R (Module.End R (GL2LaurentModule R)) (ℕ × ℤ) (weylMonoidHom R)
      (AddMonoidAlgebra.single (d, l) (1 : R)) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]; rfl

private lemma weylAct_core_one (t : Rˣ) : weylAct R (core R 1) = laurentCurveOp R t 1 0 := by
  rw [core_one, weylAct_monomial, pow_one, laurentCurveOp_zero_right_eq R t 1,
    show laurentWedgeOp R 1 0 0 = 1 from GL2LaurentModule.linearMap_ext fun a b ↦ by simp,
    mul_one]

private lemma weylAct_wedge (t : Rˣ) (r : ℤ) : weylAct R (wedge R r) = laurentWedgeOp R t r 0 := by
  rw [wedge_def, weylAct_monomial, pow_zero, one_mul, laurentWedgeOp_zero_right_eq R t r]

private lemma weylAct_chebCoreNat (n : ℕ) :
    weylAct R (chebCoreNat R n) = laurentCurveOp R 1 (n : ℤ) 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      change weylAct R ((2 : R) • 1) = laurentCurveOp R 1 0 0
      rw [map_smul, map_one]
      exact GL2LaurentModule.linearMap_ext fun a b ↦ by simp [two_smul]
    | 1 => exact weylAct_core_one R 1
    | d + 2 =>
      change weylAct R (core R 1 * chebCoreNat R (d + 1) - wedge R 1 * chebCoreNat R d) =
        laurentCurveOp R 1 ((d + 2 : ℕ) : ℤ) 0
      rw [map_sub, map_mul, map_mul, weylAct_core_one R 1, weylAct_wedge R 1 1,
        ih (d + 1) (by omega), ih d (by omega)]
      refine GL2LaurentModule.linearMap_ext fun a b ↦ ?_
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, laurentCurveOp_basisE,
        laurentWedgeOp_basisE, one_zpow, one_smul, map_add]
      push_cast
      rw [show a + ((d : ℤ) + 1) + 1 = a + ((d : ℤ) + 2) by ring,
        show b + ((d : ℤ) + 1) + 1 = b + ((d : ℤ) + 2) by ring,
        show a + (d : ℤ) + 1 = a + ((d : ℤ) + 1) by ring,
        show b + (d : ℤ) + 1 = b + ((d : ℤ) + 1) by ring]
      abel

private lemma weylAct_chebCore (t : Rˣ) (m : ℤ) :
    weylAct R (chebCore R m) = laurentCurveOp R t m 0 := by
  rw [laurentCurveOp_zero_right_eq R t m, chebCore]
  split_ifs with hm
  · rw [weylAct_chebCoreNat, Int.toNat_of_nonneg hm]
  · rw [map_mul, weylAct_chebCoreNat, weylAct_wedge R 1 m, Int.toNat_of_nonneg (by omega : 0 ≤ -m)]
    refine GL2LaurentModule.linearMap_ext fun a b ↦ ?_
    simp only [mul_apply_eq_comp, laurentCurveOp_basisE, laurentWedgeOp_basisE, one_zpow, one_smul]
    rw [show a + m + -m = a by ring, show b + m + -m = b by ring, add_comm]

/-- The $t$-independent Weyl denominator embedding
$\iota : G_t(S^1 \times \mathbb{D}) \to R[\mathbb{Z}^2]$ sending $1 \mapsto \Delta$ and
$S_d \cdot w^l \mapsto e_{(d + 1 + l, l)} - e_{(l, d + 1 + l)}$. -/
noncomputable def weylEmbed : GL2SolidTorusSkein R →ₗ[R] GL2LaurentModule R where
  toFun f := weylAct R f (delta R)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private lemma weylEmbed_units_smul (u : Rˣ) (f : GL2SolidTorusSkein R) :
    weylEmbed R (u • f) = u • weylEmbed R f := by
  rw [Units.smul_def, Units.smul_def, map_smul]

/-- Value of `weylEmbed` at `1`: $\iota(1) = \Delta$. -/
@[simp, grind =] theorem weylEmbed_one : weylEmbed R 1 = delta R := by
  change weylAct R 1 (delta R) = delta R; simp

/-- Intertwining of multiplication by $c_1 = u$ with the curve operator $C(1, 0)$. -/
theorem weylEmbed_core_one_mul (t : Rˣ) (f : GL2SolidTorusSkein R) :
    weylEmbed R (core R 1 * f) = laurentCurveOp R t 1 0 (weylEmbed R f) := by
  change weylAct R (core R 1 * f) (delta R) = _
  rw [map_mul, mul_apply_eq_comp, weylAct_core_one R t]; rfl

/-- Intertwining of multiplication by $w^r$ with the exterior operator $W(r, 0)$. -/
theorem weylEmbed_wedge_mul (t : Rˣ) (r : ℤ) (f : GL2SolidTorusSkein R) :
    weylEmbed R (wedge R r * f) = laurentWedgeOp R t r 0 (weylEmbed R f) := by
  change weylAct R (wedge R r * f) (delta R) = _
  rw [map_mul, mul_apply_eq_comp, weylAct_wedge R t r]; rfl

/-- Intertwining of multiplication by $T_m$ with the curve operator $C(m, 0)$. -/
theorem weylEmbed_chebCore_mul (t : Rˣ) (m : ℤ) (f : GL2SolidTorusSkein R) :
    weylEmbed R (chebCore R m * f) = laurentCurveOp R t m 0 (weylEmbed R f) := by
  change weylAct R (chebCore R m * f) (delta R) = _
  rw [map_mul, mul_apply_eq_comp, weylAct_chebCore R t m]; rfl

private lemma weylEmbed_schur (d : ℕ) :
    weylEmbed R (schur R d) = basisE R ((d : ℤ) + 1) 0 - basisE R 0 ((d : ℤ) + 1) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => rw [schur_zero, weylEmbed_one, delta_def]; norm_num
    | 1 =>
      rw [schur_one, ← mul_one (core R 1), weylEmbed_core_one_mul R 1, weylEmbed_one, delta_def,
        map_sub, laurentCurveOp_basisE, laurentCurveOp_basisE]
      simp only [one_zpow, one_smul]; norm_num; abel
    | d + 2 =>
      rw [schur_add_two, map_sub, weylEmbed_core_one_mul R 1, weylEmbed_wedge_mul R 1 1,
        ih (d + 1) (by omega), ih d (by omega), map_sub, map_sub, laurentCurveOp_basisE,
        laurentCurveOp_basisE, laurentWedgeOp_basisE, laurentWedgeOp_basisE]
      simp only [one_zpow, one_smul]; push_cast
      rw [show ((d : ℤ) + 1 + 1) + 1 = (d : ℤ) + 2 + 1 by ring]
      abel

/-- Weyl character formula on the Schur-wedge basis:
$\iota(S_d \cdot w^l) = e_{(d + 1 + l, l)} - e_{(l, d + 1 + l)}$. -/
@[simp, grind =] theorem weylEmbed_schur_mul_wedge (d : ℕ) (l : ℤ) :
    weylEmbed R (schur R d * wedge R l) =
      basisE R ((d : ℤ) + 1 + l) l - basisE R l ((d : ℤ) + 1 + l) := by
  rw [mul_comm, weylEmbed_wedge_mul R 1 l, weylEmbed_schur, map_sub, laurentWedgeOp_basisE,
    laurentWedgeOp_basisE]
  simp

/-- The $R$-linear retraction $r : R[\mathbb{Z}^2] \to G_t(S^1 \times \mathbb{D})$ sending
$e_{(a, b)} \mapsto S_{a - b - 1} w^b$ for $b < a$ and $0$ otherwise. -/
noncomputable def weylRetract : GL2LaurentModule R →ₗ[R] GL2SolidTorusSkein R :=
  Finsupp.linearCombination R fun p : ℤ × ℤ ↦
    if p.2 < p.1 then schur R (p.1 - p.2 - 1).toNat * wedge R p.2 else 0

/-- Definitional formula for `GL2SolidTorusSkein.weylRetract`. -/
theorem weylRetract_def :
    weylRetract R = Finsupp.linearCombination R fun p : ℤ × ℤ ↦
      if p.2 < p.1 then schur R (p.1 - p.2 - 1).toNat * wedge R p.2 else 0 := by rfl

@[simp, grind =] theorem weylRetract_basisE (a b : ℤ) :
    weylRetract R (basisE R a b) =
      if b < a then schur R (a - b - 1).toNat * wedge R b else 0 := by
  simp [weylRetract_def, basisE_def]

/-- Left-inverse property: $r(\iota(f)) = f$ for every $f \in G_t(S^1 \times \mathbb{D})$. -/
@[simp, grind =] theorem weylRetract_weylEmbed (f : GL2SolidTorusSkein R) :
    weylRetract R (weylEmbed R f) = f := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun c _ _ hx ↦ by rw [map_smul, map_smul, hx]) (mem_span_schur_wedge R f)
  rintro y ⟨d, l, rfl⟩
  rw [weylEmbed_schur_mul_wedge, map_sub, weylRetract_basisE, weylRetract_basisE]
  split_ifs <;> try omega
  rw [sub_zero, show (d : ℤ) + 1 + l - l - 1 = (d : ℤ) by ring, Int.toNat_natCast]

/-- Injectivity of the Weyl denominator embedding $\iota$. -/
theorem weylEmbed_injective : Function.Injective (weylEmbed R) :=
  Function.LeftInverse.injective (weylRetract_weylEmbed R)

/-- Three-term Chebyshev recurrence for all integers $k \in \mathbb{Z}$:
$T_{k + 2} = c_1 T_{k + 1} - w T_k$. -/
theorem chebCore_add_two (k : ℤ) :
    chebCore R (k + 2) = core R 1 * chebCore R (k + 1) - wedge R 1 * chebCore R k := by
  apply weylEmbed_injective R
  rw [map_sub, weylEmbed_core_one_mul R 1, weylEmbed_wedge_mul R 1 1,
    ← mul_one (chebCore R (k + 2)), ← mul_one (chebCore R (k + 1)), ← mul_one (chebCore R k),
    weylEmbed_chebCore_mul R 1, weylEmbed_chebCore_mul R 1, weylEmbed_chebCore_mul R 1,
    weylEmbed_one, delta_def]
  simp only [map_sub, laurentCurveOp_basisE, laurentWedgeOp_basisE, one_zpow, one_smul, map_add]
  rw [show (1 : ℤ) + (k + 1) + 1 = 1 + (k + 2) by ring,
    show (0 : ℤ) + (k + 1) + 1 = 0 + (k + 2) by ring,
    show (1 : ℤ) + k + 1 = 1 + (k + 1) by ring,
    show (0 : ℤ) + k + 1 = 0 + (k + 1) by ring,
    show (0 : ℤ) + 1 = 1 by ring, show (1 : ℤ) + 1 = 2 by ring]
  abel

/-- Chebyshev product-to-sum identity for all integers $m, r \in \mathbb{Z}$:
$T_m T_r = T_{m + r} + T_{m - r} w^r$. -/
theorem chebCore_mul_chebCore (m r : ℤ) :
    chebCore R m * chebCore R r = chebCore R (m + r) + chebCore R (m - r) * wedge R r := by
  apply weylEmbed_injective R
  rw [map_add, weylEmbed_chebCore_mul R 1 m, ← mul_one (chebCore R r),
    weylEmbed_chebCore_mul R 1 r, ← mul_one (chebCore R (m + r)),
    weylEmbed_chebCore_mul R 1 (m + r), mul_comm (chebCore R (m - r)) (wedge R r),
    weylEmbed_wedge_mul R 1 r, ← mul_one (chebCore R (m - r)),
    weylEmbed_chebCore_mul R 1 (m - r), weylEmbed_one, delta_def]
  simp only [map_sub, map_add, laurentCurveOp_basisE, laurentWedgeOp_basisE, one_zpow, one_smul]
  rw [show (1 : ℤ) + r + m = 1 + (m + r) by ring, show (0 : ℤ) + r + m = 0 + (m + r) by ring,
    show (1 : ℤ) + (m - r) + r = 1 + m by ring, show (0 : ℤ) + (m - r) + r = 0 + m by ring]
  abel

private noncomputable def altSubmodule : Submodule R (GL2LaurentModule R) :=
  Submodule.span R {v | ∃ a b : ℤ, v = basisE R a b - basisE R b a}

private lemma altVec_mem_altSubmodule (a b : ℤ) :
    basisE R a b - basisE R b a ∈ altSubmodule R := Submodule.subset_span ⟨a, b, rfl⟩

private lemma weylEmbed_mem_altSubmodule (f : GL2SolidTorusSkein R) :
    weylEmbed R f ∈ altSubmodule R :=
  Submodule.span_induction
    (fun _ ⟨d, l, h⟩ ↦ by
      subst h; rw [weylEmbed_schur_mul_wedge]; exact altVec_mem_altSubmodule R ((d : ℤ) + 1 + l) l)
    (by rw [map_zero]; exact (altSubmodule R).zero_mem)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact (altSubmodule R).add_mem hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact (altSubmodule R).smul_mem c hx)
    (mem_span_schur_wedge R f)

private lemma weylEmbed_weylRetract_of_mem_alt {v : GL2LaurentModule R}
    (hv : v ∈ altSubmodule R) : weylEmbed R (weylRetract R v) = v := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun c _ _ hx ↦ by rw [map_smul, map_smul, hx]) hv
  rintro w ⟨a, b, rfl⟩
  rw [map_sub, weylRetract_basisE, weylRetract_basisE]
  split_ifs
  · omega
  · rw [sub_zero, weylEmbed_schur_mul_wedge, Int.toNat_of_nonneg (by omega : 0 ≤ a - b - 1),
      show a - b - 1 + 1 + b = a by ring]
  · rw [zero_sub, map_neg, weylEmbed_schur_mul_wedge,
      Int.toNat_of_nonneg (by omega : 0 ≤ b - a - 1), show b - a - 1 + 1 + a = b by ring, neg_sub]
  · have hab : a = b := by omega
    subst hab; simp

private lemma laurentWedgeOp_mem_alt (t : Rˣ) (r s : ℤ) {v : GL2LaurentModule R}
    (hv : v ∈ altSubmodule R) : laurentWedgeOp R t r s v ∈ altSubmodule R := by
  refine Submodule.span_induction ?_
    (by rw [map_zero]; exact (altSubmodule R).zero_mem)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact (altSubmodule R).add_mem hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact (altSubmodule R).smul_mem c hx) hv
  rintro w ⟨a, b, rfl⟩
  rw [map_sub, laurentWedgeOp_basisE, laurentWedgeOp_basisE,
    show 2 * s * (1 - b - a - r) = 2 * s * (1 - a - b - r) by ring,
    Units.smul_def, Units.smul_def, ← smul_sub]
  exact (altSubmodule R).smul_mem _ (altVec_mem_altSubmodule R (a + r) (b + r))

private lemma laurentCurveOp_mem_alt (t : Rˣ) (m n : ℤ) {v : GL2LaurentModule R}
    (hv : v ∈ altSubmodule R) : laurentCurveOp R t m n v ∈ altSubmodule R := by
  refine Submodule.span_induction ?_
    (by rw [map_zero]; exact (altSubmodule R).zero_mem)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact (altSubmodule R).add_mem hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact (altSubmodule R).smul_mem c hx) hv
  rintro w ⟨a, b, rfl⟩
  rw [map_sub, laurentCurveOp_basisE, laurentCurveOp_basisE]
  have hsplit :
      ((t ^ (n * (1 - 2 * b)) : Rˣ) • basisE R (a + m) b +
        (t ^ (n * (1 - 2 * a)) : Rˣ) • basisE R a (b + m)) -
      ((t ^ (n * (1 - 2 * a)) : Rˣ) • basisE R (b + m) a +
        (t ^ (n * (1 - 2 * b)) : Rˣ) • basisE R b (a + m)) =
      (t ^ (n * (1 - 2 * b)) : Rˣ) • (basisE R (a + m) b - basisE R b (a + m)) +
      (t ^ (n * (1 - 2 * a)) : Rˣ) • (basisE R a (b + m) - basisE R (b + m) a) := by
    simp only [Units.smul_def, smul_sub]; abel
  rw [hsplit, Units.smul_def, Units.smul_def]
  exact (altSubmodule R).add_mem
    ((altSubmodule R).smul_mem _ (altVec_mem_altSubmodule R (a + m) b))
    ((altSubmodule R).smul_mem _ (altVec_mem_altSubmodule R a (b + m)))

private lemma laurentLeftActAlgHom_mem_alt (t : Rˣ) (A : GL2TorusSkein R t)
    {v : GL2LaurentModule R} (hv : v ∈ altSubmodule R) :
    laurentLeftActAlgHom R t A v ∈ altSubmodule R := by
  let q : GL2TorusSkein R t →ₗ[R] GL2LaurentModule R ⧸ altSubmodule R :=
    { toFun := fun B ↦ (altSubmodule R).mkQ (laurentLeftActAlgHom R t B v)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hq : q = 0 := by
    refine GL2TorusSkein.linearMap_ext_generators (fun r s ↦ ?_) (fun m n r s ↦ ?_)
    · change (altSubmodule R).mkQ (laurentLeftActAlgHom R t (GL2TorusSkein.wedge R t r s) v) = 0
      rw [laurentLeftActAlgHom_wedge, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact laurentWedgeOp_mem_alt R t r s hv
    · change (altSubmodule R).mkQ
          (laurentLeftActAlgHom R t (GL2TorusSkein.curveWedge R t m n r s) v) = 0
      rw [GL2TorusSkein.curveWedge_eq_curve_mul_wedge, map_mul, mul_apply_eq_comp,
        laurentLeftActAlgHom_curve, laurentLeftActAlgHom_wedge, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact laurentCurveOp_mem_alt R t m n (laurentWedgeOp_mem_alt R t r s hv)
  have h0 : q A = 0 := by rw [hq]; rfl
  exact (Submodule.Quotient.mk_eq_zero (altSubmodule R)).mp h0

/-- Antisymmetric invariance of the Weyl embedding image under the left $G_t(\mathbb{T})$-action:
$\iota(r(A \cdot \iota(f))) = A \cdot \iota(f)$ for all $A \in G_t(\mathbb{T})$ and
$f \in G_t(S^1 \times \mathbb{D})$. -/
theorem weylEmbed_weylRetract_laurentAct (t : Rˣ) (A : GL2TorusSkein R t)
    (f : GL2SolidTorusSkein R) :
    weylEmbed R (weylRetract R (laurentLeftActAlgHom R t A (weylEmbed R f))) =
      laurentLeftActAlgHom R t A (weylEmbed R f) :=
  weylEmbed_weylRetract_of_mem_alt R
    (laurentLeftActAlgHom_mem_alt R t A (weylEmbed_mem_altSubmodule R f))

end WeylEmbedding

/-! ### 5. Left $G_t(\mathbb{T})$-Action and Projection Map $\pi$ -/

section TorusAction
open GL2LaurentModule
variable (R : Type*) [CommRing R] (t : Rˣ)

/-- The canonical `R`-algebra representation
$G_t(\mathbb{T}) \to \mathrm{End}_R(G_t(S^1 \times \mathbb{D}))$ induced by restricting the
$\mathfrak{gl}_2$ Laurent representation along the Weyl denominator embedding. -/
noncomputable def torusAct : GL2TorusSkein R t →ₐ[R] Module.End R (GL2SolidTorusSkein R) where
  toFun A := weylRetract R ∘ₗ laurentLeftActAlgHom R t A ∘ₗ weylEmbed R
  map_one' := LinearMap.ext fun f ↦ by simp
  map_mul' A B := LinearMap.ext fun f ↦ by
    change weylRetract R (laurentLeftActAlgHom R t (A * B) (weylEmbed R f)) =
      weylRetract R (laurentLeftActAlgHom R t A
        (weylEmbed R (weylRetract R (laurentLeftActAlgHom R t B (weylEmbed R f)))))
    rw [map_mul, mul_apply_eq_comp, weylEmbed_weylRetract_laurentAct]
  map_zero' := LinearMap.ext fun f ↦ by simp
  map_add' A B := LinearMap.ext fun f ↦ by simp
  commutes' r := LinearMap.ext fun f ↦ by
    change weylRetract R (laurentLeftActAlgHom R t
        (algebraMap R (GL2TorusSkein R t) r) (weylEmbed R f)) =
      algebraMap R (Module.End R (GL2SolidTorusSkein R)) r f
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      map_smul, weylRetract_weylEmbed]

/-- Definitional formula for `GL2SolidTorusSkein.torusAct`. -/
theorem torusAct_def (A : GL2TorusSkein R t) (f : GL2SolidTorusSkein R) :
    torusAct R t A f = weylRetract R (laurentLeftActAlgHom R t A (weylEmbed R f)) := by rfl

/-- Canonical left `GL2TorusSkein R t`-module structure on `GL2SolidTorusSkein R`. -/
noncomputable instance instModuleGL2TorusSkein :
    Module (GL2TorusSkein R t) (GL2SolidTorusSkein R) where
  smul A f := torusAct R t A f
  one_smul f := by change torusAct R t 1 f = f; rw [map_one]; rfl
  mul_smul A B f := by
    change torusAct R t (A * B) f = torusAct R t A (torusAct R t B f); rw [map_mul]; rfl
  smul_zero A := map_zero (torusAct R t A)
  smul_add A f g := map_add (torusAct R t A) f g
  add_smul A B f := by
    change torusAct R t (A + B) f = torusAct R t A f + torusAct R t B f; rw [map_add]; rfl
  zero_smul f := by change torusAct R t 0 f = 0; rw [map_zero]; rfl

/-- Definitional formula for the left `GL2TorusSkein R t`-action on `GL2SolidTorusSkein R`. -/
theorem smul_torus_def (A : GL2TorusSkein R t) (f : GL2SolidTorusSkein R) :
    A • f = torusAct R t A f := rfl

/-- Compatibility `(r • A) • f = r • (A • f)` for the left $G_t(\mathbb{T})$-action. -/
instance instIsScalarTowerGL2TorusSkein :
    IsScalarTower R (GL2TorusSkein R t) (GL2SolidTorusSkein R) where
  smul_assoc r A f := by change torusAct R t (r • A) f = r • torusAct R t A f; rw [map_smul]; rfl

/-- Compatibility `r • (A • f) = A • (r • f)` for the left $G_t(\mathbb{T})$-action. -/
instance instSMulCommClassGL2TorusSkein :
    SMulCommClass R (GL2TorusSkein R t) (GL2SolidTorusSkein R) where
  smul_comm r A f := by change r • torusAct R t A f = torusAct R t A (r • f); rw [map_smul]

/-- Equivariance of the Weyl denominator embedding: $\iota(A \cdot f) = A \cdot \iota(f)$. -/
theorem weylEmbed_smul (A : GL2TorusSkein R t) (f : GL2SolidTorusSkein R) :
    weylEmbed R (A • f) = laurentLeftActAlgHom R t A (weylEmbed R f) := by
  rw [smul_torus_def, torusAct_def, weylEmbed_weylRetract_laurentAct]

/-- Action of a longitudinal $T$-basis curve $(m, 0)_T$ as multiplication by $T_m$. -/
theorem curve_zero_smul (m : ℤ) (f : GL2SolidTorusSkein R) :
    GL2TorusSkein.curve R t m 0 • f = chebCore R m * f := by
  apply weylEmbed_injective R
  rw [weylEmbed_smul, laurentLeftActAlgHom_curve, weylEmbed_chebCore_mul R t]

/-- Action of a longitudinal exterior generator $\wedge^{(r, 0)}$ as multiplication by $w^r$. -/
theorem wedge_zero_smul (r : ℤ) (f : GL2SolidTorusSkein R) :
    GL2TorusSkein.wedge R t r 0 • f = wedge R r * f := by
  apply weylEmbed_injective R
  rw [weylEmbed_smul, laurentLeftActAlgHom_wedge, weylEmbed_wedge_mul R t]

/-- The projection map $\pi : G_t(\mathbb{T}) \to G_t(S^1 \times \mathbb{D})$ defined by
$\pi(A) = A \cdot 1$. -/
noncomputable def proj : GL2TorusSkein R t →ₗ[R] GL2SolidTorusSkein R where
  toFun A := A • (1 : GL2SolidTorusSkein R)
  map_add' A B := add_smul A B (1 : GL2SolidTorusSkein R)
  map_smul' r A := smul_assoc r A (1 : GL2SolidTorusSkein R)

/-- Evaluation formula $\pi(A) = A \cdot 1$. -/
theorem proj_apply (A : GL2TorusSkein R t) : proj R t A = A • (1 : GL2SolidTorusSkein R) := by rfl

@[simp, grind =] theorem proj_one : proj R t 1 = 1 := one_smul (GL2TorusSkein R t) 1

/-- Left $G_t(\mathbb{T})$-equivariance of the projection map: $\pi(AB) = A \cdot \pi(B)$. -/
theorem proj_mul (A B : GL2TorusSkein R t) : proj R t (A * B) = A • proj R t B :=
  mul_smul A B (1 : GL2SolidTorusSkein R)

/-- Projection of a longitudinal curve $(m, 0)_T$: $\pi((m, 0)_T) = T_m$. -/
@[simp, grind =] theorem proj_curve_zero (m : ℤ) :
    proj R t (GL2TorusSkein.curve R t m 0) = chebCore R m := by
  rw [proj_apply, curve_zero_smul, mul_one]

/-- Projection of an exterior generator: $\pi(\wedge^{(r, s)}) = t^{-2rs} w^r$. -/
@[simp, grind =] theorem proj_wedge (r s : ℤ) :
    proj R t (GL2TorusSkein.wedge R t r s) = (t ^ (-2 * r * s) : Rˣ) • wedge R r := by
  apply weylEmbed_injective R
  rw [proj_apply, weylEmbed_smul, laurentLeftActAlgHom_wedge, weylEmbed_one, delta_def, map_sub,
    laurentWedgeOp_basisE, laurentWedgeOp_basisE, weylEmbed_units_smul, ← one_mul (wedge R r),
    ← schur_zero R, weylEmbed_schur_mul_wedge]
  simp only [Nat.cast_zero, zero_add, Units.smul_def, smul_sub]
  congr 1 <;> (congr 1; congr 2; ring)

/-- Projection of a meridian curve $(0, n)_T$: $\pi((0, n)_T) = t^n \cdot 1 + t^{-n} \cdot 1$. -/
@[simp, grind =] theorem proj_curve_zero_left (n : ℤ) :
    proj R t (GL2TorusSkein.curve R t 0 n) =
      ((t ^ n : Rˣ) : R) • (1 : GL2SolidTorusSkein R) +
      ((t ^ (-n) : Rˣ) : R) • (1 : GL2SolidTorusSkein R) := by
  apply weylEmbed_injective R
  rw [proj_apply, weylEmbed_smul, laurentLeftActAlgHom_curve, weylEmbed_one, delta_def, map_sub,
    laurentCurveOp_basisE, laurentCurveOp_basisE, map_add, map_smul, map_smul, weylEmbed_one,
    delta_def]
  simp only [add_zero, Units.smul_def, smul_sub]
  rw [show n * (1 - 2 * (0 : ℤ)) = n by ring, show n * (1 - 2 * (1 : ℤ)) = -n by ring]
  abel

/-- Projection of a slope-$(1, k)$ curve: $\pi((1, k)_T) = t^k c_1$. -/
@[simp, grind =] theorem proj_curve_one (k : ℤ) :
    proj R t (GL2TorusSkein.curve R t 1 k) = (t ^ k : Rˣ) • core R 1 := by
  apply weylEmbed_injective R
  rw [proj_apply, weylEmbed_smul, laurentLeftActAlgHom_curve, weylEmbed_one, delta_def, map_sub,
    laurentCurveOp_basisE, laurentCurveOp_basisE, weylEmbed_units_smul, ← schur_one R,
    ← mul_one (schur R 1), ← wedge_zero R, weylEmbed_schur_mul_wedge]
  simp only [Nat.cast_one, add_zero, zero_add, Units.smul_def, smul_sub]
  rw [show k * (1 - 2 * (0 : ℤ)) = k by ring, show k * (1 - 2 * (1 : ℤ)) = -k by ring,
    show (1 : ℤ) + 1 = 2 by ring]
  abel

/-- Projection of a slope-$(-1, k)$ curve: $\pi((-1, k)_T) = t^{-k} c_{-1}$. -/
@[simp, grind =] theorem proj_curve_neg_one (k : ℤ) :
    proj R t (GL2TorusSkein.curve R t (-1) k) = (t ^ (-k) : Rˣ) • core R (-1) := by
  apply weylEmbed_injective R
  have hneg : core R (-1) = schur R 1 * wedge R (-1) := by
    rw [schur_one, core_one, core_neg_one, wedge_def, monomial_mul_monomial, add_zero, zero_add]
  rw [proj_apply, weylEmbed_smul, laurentLeftActAlgHom_curve, weylEmbed_one, delta_def, map_sub,
    laurentCurveOp_basisE, laurentCurveOp_basisE, weylEmbed_units_smul, hneg,
    weylEmbed_schur_mul_wedge]
  simp only [Nat.cast_one, Units.smul_def, smul_sub]
  rw [show k * (1 - 2 * (0 : ℤ)) = k by ring, show k * (1 - 2 * (1 : ℤ)) = -k by ring,
    show (1 : ℤ) + (-1) = 0 by ring, show (0 : ℤ) + (-1) = -1 by ring,
    show (1 : ℤ) + 1 + (-1) = 1 by ring]
  abel

end TorusAction

end GL2SolidTorusSkein

/-! ### 6. Orientation-Reversing Right-Module Twist -/

/-- The right $G_t(\mathbb{T})$-module $G_t(S^1 \times \mathbb{D})_\gamma$ obtained by twisting
the canonical left $G_t(\mathbb{T})$-module `GL2SolidTorusSkein R` along the orientation-reversing
anti-automorphism `GL2TorusSkein.antiMap R t γ hdet` for $\gamma \in M_2(\mathbb{Z})$ with
$\det(\gamma) = -1$. -/
@[ext]
structure GL2SolidTorusRight (R : Type*) [CommRing R] (_t : Rˣ)
    (_γ : Matrix (Fin 2) (Fin 2) ℤ) (_hdet : _γ.det = -1) where
  /-- Underlying solid-torus skein element in `GL2SolidTorusSkein R`. -/
  toSkein : GL2SolidTorusSkein R

namespace GL2SolidTorusRight

section RightModuleStructure
variable (R : Type*) [CommRing R] (t : Rˣ) (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)

/-- Zero element of `GL2SolidTorusRight R t γ hdet`. -/
noncomputable instance instZero : Zero (GL2SolidTorusRight R t γ hdet) := ⟨⟨0⟩⟩

/-- Addition on `GL2SolidTorusRight R t γ hdet`. -/
noncomputable instance instAdd : Add (GL2SolidTorusRight R t γ hdet) :=
  ⟨fun x y ↦ ⟨x.toSkein + y.toSkein⟩⟩

/-- Negation on `GL2SolidTorusRight R t γ hdet`. -/
noncomputable instance instNeg : Neg (GL2SolidTorusRight R t γ hdet) := ⟨fun x ↦ ⟨-x.toSkein⟩⟩

/-- Subtraction on `GL2SolidTorusRight R t γ hdet`. -/
noncomputable instance instSub : Sub (GL2SolidTorusRight R t γ hdet) :=
  ⟨fun x y ↦ ⟨x.toSkein - y.toSkein⟩⟩

/-- `R`-scalar multiplication on `GL2SolidTorusRight R t γ hdet`. -/
noncomputable instance instSMulR : SMul R (GL2SolidTorusRight R t γ hdet) :=
  ⟨fun r x ↦ ⟨r • x.toSkein⟩⟩

/-- `ℕ`-scalar multiplication on `GL2SolidTorusRight R t γ hdet`. -/
noncomputable instance instSMulNat : SMul ℕ (GL2SolidTorusRight R t γ hdet) :=
  ⟨fun n x ↦ ⟨n • x.toSkein⟩⟩

/-- `ℤ`-scalar multiplication on `GL2SolidTorusRight R t γ hdet`. -/
noncomputable instance instSMulInt : SMul ℤ (GL2SolidTorusRight R t γ hdet) :=
  ⟨fun n x ↦ ⟨n • x.toSkein⟩⟩

@[simp, grind =] theorem toSkein_zero : (0 : GL2SolidTorusRight R t γ hdet).toSkein = 0 := rfl

@[simp, grind =] theorem toSkein_add (x y : GL2SolidTorusRight R t γ hdet) :
    (x + y).toSkein = x.toSkein + y.toSkein := rfl

@[simp, grind =] theorem toSkein_neg (x : GL2SolidTorusRight R t γ hdet) :
    (-x).toSkein = -x.toSkein := rfl

@[simp, grind =] theorem toSkein_sub (x y : GL2SolidTorusRight R t γ hdet) :
    (x - y).toSkein = x.toSkein - y.toSkein := rfl

@[simp, grind =] theorem toSkein_smul (r : R) (x : GL2SolidTorusRight R t γ hdet) :
    (r • x).toSkein = r • x.toSkein := rfl

/-- Additive abelian group structure on `GL2SolidTorusRight R t γ hdet`. -/
noncomputable instance instAddCommGroup : AddCommGroup (GL2SolidTorusRight R t γ hdet) :=
  Function.Injective.addCommGroup toSkein (fun _ _ ↦ GL2SolidTorusRight.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `GL2SolidTorusRight R t γ hdet`. -/
noncomputable instance instModule : Module R (GL2SolidTorusRight R t γ hdet) :=
  Function.Injective.module R ⟨⟨toSkein, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ GL2SolidTorusRight.ext) (fun _ _ ↦ rfl)

/-- Constructor embedding `GL2SolidTorusSkein R` into `GL2SolidTorusRight R t γ hdet`. -/
def ofSkein (f : GL2SolidTorusSkein R) : GL2SolidTorusRight R t γ hdet := ⟨f⟩

/-- Definitional formula for `GL2SolidTorusRight.ofSkein`. -/
theorem ofSkein_def (f : GL2SolidTorusSkein R) : ofSkein R t γ hdet f = ⟨f⟩ := by rfl

@[simp, grind =] theorem toSkein_ofSkein (f : GL2SolidTorusSkein R) :
    (ofSkein R t γ hdet f).toSkein = f := by rfl

/-- Distinguished empty-skein generator `⟨1⟩` of `GL2SolidTorusRight R t γ hdet`. -/
noncomputable def one : GL2SolidTorusRight R t γ hdet := ofSkein R t γ hdet 1

/-- Definitional formula for `GL2SolidTorusRight.one`. -/
theorem one_def : one R t γ hdet = ofSkein R t γ hdet 1 := by rfl

@[simp, grind =] theorem toSkein_one : (one R t γ hdet).toSkein = 1 := by rfl

/-- Canonical `R`-linear isomorphism `GL2SolidTorusRight R t γ hdet ≃ₗ[R] GL2SolidTorusSkein R`. -/
noncomputable def equivSkein : GL2SolidTorusRight R t γ hdet ≃ₗ[R] GL2SolidTorusSkein R where
  toFun x := x.toSkein
  invFun := ofSkein R t γ hdet
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem equivSkein_apply (x : GL2SolidTorusRight R t γ hdet) :
    equivSkein R t γ hdet x = x.toSkein := by rfl

@[simp, grind =] theorem equivSkein_symm_apply (f : GL2SolidTorusSkein R) :
    (equivSkein R t γ hdet).symm f = ofSkein R t γ hdet f := by rfl

/-- Canonical right `GL2TorusSkein R t`-module structure on `GL2SolidTorusRight R t γ hdet`
defined by `op A • v = ⟨GL2TorusSkein.antiMap R t γ hdet A • v.toSkein⟩`. -/
noncomputable instance instRightModuleGL2TorusSkein :
    Module (GL2TorusSkein R t)ᵐᵒᵖ (GL2SolidTorusRight R t γ hdet) where
  smul a v := ⟨GL2TorusSkein.antiMap R t γ hdet (MulOpposite.unop a) • v.toSkein⟩
  one_smul v := GL2SolidTorusRight.ext <| by
    change GL2TorusSkein.antiMap R t γ hdet 1 • v.toSkein = v.toSkein
    rw [GL2TorusSkein.antiMap_one, one_smul]
  mul_smul a b v := GL2SolidTorusRight.ext <| by
    change GL2TorusSkein.antiMap R t γ hdet (MulOpposite.unop b * MulOpposite.unop a) • v.toSkein =
      GL2TorusSkein.antiMap R t γ hdet (MulOpposite.unop a) •
        (GL2TorusSkein.antiMap R t γ hdet (MulOpposite.unop b) • v.toSkein)
    rw [GL2TorusSkein.antiMap_mul, mul_smul]
  smul_zero a := GL2SolidTorusRight.ext <| smul_zero _
  smul_add a u v := GL2SolidTorusRight.ext <| smul_add _ _ _
  add_smul a b v := GL2SolidTorusRight.ext <| by
    change GL2TorusSkein.antiMap R t γ hdet (MulOpposite.unop a + MulOpposite.unop b) • v.toSkein =
      GL2TorusSkein.antiMap R t γ hdet (MulOpposite.unop a) • v.toSkein +
      GL2TorusSkein.antiMap R t γ hdet (MulOpposite.unop b) • v.toSkein
    rw [GL2TorusSkein.antiMap_add, add_smul]
  zero_smul v := GL2SolidTorusRight.ext <| by
    change GL2TorusSkein.antiMap R t γ hdet 0 • v.toSkein = 0
    rw [GL2TorusSkein.antiMap_zero, zero_smul]

/-- Compatibility `(r • a) • v = r • (a • v)` for the right $G_t(\mathbb{T})$-module twist. -/
instance instIsScalarTowerRight :
    IsScalarTower R (GL2TorusSkein R t)ᵐᵒᵖ (GL2SolidTorusRight R t γ hdet) where
  smul_assoc r a v := GL2SolidTorusRight.ext <| by
    change GL2TorusSkein.antiMap R t γ hdet (r • MulOpposite.unop a) • v.toSkein =
      r • (GL2TorusSkein.antiMap R t γ hdet (MulOpposite.unop a) • v.toSkein)
    rw [GL2TorusSkein.antiMap_smul, smul_assoc]

/-- Compatibility `r • (a • v) = a • (r • v)` for the right $G_t(\mathbb{T})$-module twist. -/
instance instSMulCommClassRight :
    SMulCommClass R (GL2TorusSkein R t)ᵐᵒᵖ (GL2SolidTorusRight R t γ hdet) where
  smul_comm r a v := GL2SolidTorusRight.ext <| by
    change r • (GL2TorusSkein.antiMap R t γ hdet (MulOpposite.unop a) • v.toSkein) =
      GL2TorusSkein.antiMap R t γ hdet (MulOpposite.unop a) • (r • v.toSkein)
    rw [smul_comm]

@[simp, grind =] theorem toSkein_op_smul (A : GL2TorusSkein R t)
    (v : GL2SolidTorusRight R t γ hdet) :
    (MulOpposite.op A • v).toSkein = GL2TorusSkein.antiMap R t γ hdet A • v.toSkein := rfl

@[simp, grind =] theorem op_curve_smul (m n : ℤ) (v : GL2SolidTorusRight R t γ hdet) :
    MulOpposite.op (GL2TorusSkein.curve R t m n) • v =
      ofSkein R t γ hdet
        (GL2TorusSkein.curve R t (γ 0 0 * m + γ 0 1 * n) (γ 1 0 * m + γ 1 1 * n) • v.toSkein) := by
  apply GL2SolidTorusRight.ext
  rw [toSkein_op_smul, GL2TorusSkein.antiMap_curve, toSkein_ofSkein]

@[simp, grind =] theorem op_wedge_smul (r s : ℤ) (v : GL2SolidTorusRight R t γ hdet) :
    MulOpposite.op (GL2TorusSkein.wedge R t r s) • v =
      ofSkein R t γ hdet
        (GL2TorusSkein.wedge R t (γ 0 0 * r + γ 0 1 * s) (γ 1 0 * r + γ 1 1 * s) • v.toSkein) := by
  apply GL2SolidTorusRight.ext
  rw [toSkein_op_smul, GL2TorusSkein.antiMap_wedge, toSkein_ofSkein]

end RightModuleStructure

end GL2SolidTorusRight

end KnotTheory
