module

public import PaperLib.Algebra.Algebra.FinitaryIncidence.Idealization
public import PaperLib.Algebra.Algebra.FinitaryIncidence.Units

/-!
# Bimodule Derivations, Rigidity, and Idealization Scaling Identities

Let $(X, \le)$ be an arbitrary partially ordered set and let $K$ be a commutative semiring or
commutative ring. Following Dugas--Wagner and Fornaroli--Khripchenko--Santulo, this file develops
the $K$-bimodule derivations $\mathrm{Der}_K(FI(X, K), I(X, K))$ from the finitary incidence
algebra `FinitaryIncidenceAlgebra K X` into the incidence bimodule `IncidenceAlgebra K X`, proves
rigidity of $(FI(X, K), FI(X, K))$-bimodule automorphisms of $I(X, K)$, and establishes the
central-unit scaling, scalar scaling, and derivation conjugation identities on general
noncommutative square-zero idealizations `TrivSqZeroExt R M`:

1. **Additive cocycles and additive derivations** (`FinitaryIncidenceAlgebra`):
   additive cocycles `IsAdditiveCocycle` ($\tau(x, z) = \tau(x, y) + \tau(y, z)$ for
   $x \le y \le z$), pointwise additive derivations `additiveDerivation` ($L_\tau(f)(x, y) =
   \tau(x, y) f(x, y)$), and the additive derivation submodule `additiveDerivationSubmodule`.
2. **Dugas--Wagner derivation decomposition** (`FinitaryIncidenceAlgebra`):
   every derivation $D \in \mathrm{Der}_K(FI(X, K), I(X, K))$ over a commutative ring $K$ splits
   as $D = D_{i_0} + L_\tau$ (`exists_inner_add_additiveDerivation`,
   `innerSubmodule_sup_additiveDerivationSubmodule`) where $i_0(x, y) = D(e_x)(x, y)$
   (`derivationInnerWitness`).
3. **All-comparable innerness and sharpness** (`FinitaryIncidenceAlgebra`):
   when $X$ admits a vertex comparable to every element, every additive derivation is inner via a
   diagonal element of $FI(X, K)$ (`exists_diag_inner_eq_additiveDerivation_of_exists_comparable`,
   `additiveDerivationSubmodule_le_innerSubmodule_of_exists_comparable`), forcing
   $\mathrm{Der}_K(FI(X, K), I(X, K)) = \mathrm{IDer}_K(FI(X, K), I(X, K))$
   (`innerSubmodule_eq_top_of_exists_comparable`, `exists_inner_eq_of_exists_comparable`), whereas
   on the connected four-element crown poset there exist non-inner additive derivations over
   $\mathbb{Z}$.
4. **Bimodule automorphism rigidity** (`FinitaryIncidenceAlgebra`):
   every $(FI(X, K), FI(X, K))$-bimodule linear automorphism of $I(X, K)$ is given by action of a
   unique central unit $z \in U(Z(FI(X, K)))$ (`bimoduleAutUnit`,
   `existsUnique_central_unit_of_isSemilinear_id`), reducing to a ground unit $c \in K^\times$ when
   $(X, \le)$ is connected (`exists_unit_scalar_of_isSemilinear_id`).
5. **Derivation twists and `TrivSqZeroExt` scaling/commutation identities**
   (`TauCeti.BimoduleDerivation`, `TrivSqZeroExt`):
   central bimodule scaling of derivations (`smulCentral`), semilinear and anti-semilinear
   conjugation of derivations (`conjSemilinear`, `conjAntiSemilinear`), central-unit and scalar
   fiber automorphisms (`scaleUnitAut`, `scaleScalarAut`), and their exact commutation relations
   with `derivationAut`, `algEquivOfSemilinear`, and `antiAlgEquivOfAntiSemilinear`.

## Main declarations

- Additive cocycles and derivations: `FinitaryIncidenceAlgebra.IsAdditiveCocycle`,
  `FinitaryIncidenceAlgebra.IsAdditiveCocycle.apply_self_eq_zero`,
  `FinitaryIncidenceAlgebra.additiveDerivation`,
  `FinitaryIncidenceAlgebra.additiveDerivationSubmodule`.
- Dugas--Wagner decomposition and all-comparable innerness:
  `FinitaryIncidenceAlgebra.derivationInnerWitness`,
  `FinitaryIncidenceAlgebra.inner_derivationInnerWitness_vertexIdem`,
  `FinitaryIncidenceAlgebra.exists_inner_add_additiveDerivation`,
  `FinitaryIncidenceAlgebra.innerSubmodule_sup_additiveDerivationSubmodule`,
  `FinitaryIncidenceAlgebra.exists_diag_inner_eq_additiveDerivation_of_exists_comparable`,
  `FinitaryIncidenceAlgebra.additiveDerivation_mem_innerSubmodule_of_exists_comparable`,
  `FinitaryIncidenceAlgebra.additiveDerivationSubmodule_le_innerSubmodule_of_exists_comparable`,
  `FinitaryIncidenceAlgebra.innerSubmodule_eq_top_of_exists_comparable`,
  `FinitaryIncidenceAlgebra.exists_inner_eq_of_exists_comparable`.
- Bimodule automorphism rigidity: `FinitaryIncidenceAlgebra.bimoduleAutUnit`,
  `FinitaryIncidenceAlgebra.bimoduleAutUnit_mem_center`,
  `FinitaryIncidenceAlgebra.apply_eq_bimoduleAutUnit_smul`,
  `FinitaryIncidenceAlgebra.existsUnique_central_unit_of_isSemilinear_id`,
  `FinitaryIncidenceAlgebra.exists_unit_scalar_of_isSemilinear_id`.
- Derivation twists and `TrivSqZeroExt` commutation API:
  `BimoduleDerivation.smulCentral`, `BimoduleDerivation.conjSemilinear`,
  `BimoduleDerivation.conjAntiSemilinear`, `TrivSqZeroExt.scaleUnitAut`,
  `TrivSqZeroExt.scaleScalarAut`, `TrivSqZeroExt.scaleScalarAut_eq_refl_iff`,
  `TrivSqZeroExt.derivationAut_trans_algEquivOfSemilinear`,
  `TrivSqZeroExt.derivationAut_trans_scaleUnitAut`,
  `TrivSqZeroExt.scaleUnitAut_trans_algEquivOfSemilinear`,
  `TrivSqZeroExt.scaleScalarAut_trans_algEquivOfSemilinear`,
  `TrivSqZeroExt.derivationAut_trans_antiAlgEquivOfAntiSemilinear`,
  `TrivSqZeroExt.scaleUnitAut_trans_antiAlgEquivOfAntiSemilinear`,
  `TrivSqZeroExt.scaleScalarAut_trans_antiAlgEquivOfAntiSemilinear`.
-/

public section

open Function Set

namespace PaperLib

/-! ### 1. Additive Cocycles and Additive Derivations -/

namespace FinitaryIncidenceAlgebra

section AdditiveCocycle

/-- An *additive cocycle* on `(X, ≤)` with values in `K` is a function `τ : X → X → K` satisfying
`τ x z = τ x y + τ y z` whenever `x ≤ y` and `y ≤ z`. -/
def IsAdditiveCocycle {K X : Type*} [Add K] [LE X] (τ : X → X → K) : Prop :=
  ∀ ⦃x y z : X⦄, x ≤ y → y ≤ z → τ x z = τ x y + τ y z

theorem isAdditiveCocycle_def {K X : Type*} [Add K] [LE X] (τ : X → X → K) :
    IsAdditiveCocycle τ = ∀ ⦃x y z : X⦄, x ≤ y → y ≤ z → τ x z = τ x y + τ y z := (rfl)

@[grind =] theorem isAdditiveCocycle_iff {K X : Type*} [Add K] [LE X] {τ : X → X → K} :
    IsAdditiveCocycle τ ↔ ∀ ⦃x y z : X⦄, x ≤ y → y ≤ z → τ x z = τ x y + τ y z := Iff.rfl

/-- Every additive cocycle on a preorder with left-cancellative addition satisfies `τ x x = 0`. -/
theorem IsAdditiveCocycle.apply_self_eq_zero {K X : Type*} [AddZeroClass K] [IsLeftCancelAdd K]
    [Preorder X] {τ : X → X → K} (hτ : IsAdditiveCocycle τ) (x : X) : τ x x = 0 :=
  add_left_cancel ((hτ le_rfl le_rfl).symm.trans (add_zero (τ x x)).symm)

/-- The zero function `0 : X → X → K` is an additive cocycle. -/
theorem isAdditiveCocycle_zero {K X : Type*} [AddZeroClass K] [LE X] :
    IsAdditiveCocycle (0 : X → X → K) := fun _ _ _ _ _ ↦ (add_zero 0).symm

/-- Pointwise sum of two additive cocycles. -/
theorem IsAdditiveCocycle.add {K X : Type*} [AddCommSemigroup K] [LE X] {τ₁ τ₂ : X → X → K}
    (h₁ : IsAdditiveCocycle τ₁) (h₂ : IsAdditiveCocycle τ₂) : IsAdditiveCocycle (τ₁ + τ₂) :=
  fun x y z hxy hyz ↦ by simp only [Pi.add_apply, h₁ hxy hyz, h₂ hxy hyz, add_add_add_comm]

/-- Pointwise negation of an additive cocycle. -/
theorem IsAdditiveCocycle.neg {K X : Type*} [AddCommGroup K] [LE X] {τ : X → X → K}
    (h : IsAdditiveCocycle τ) : IsAdditiveCocycle (-τ) :=
  fun x y z hxy hyz ↦ by simp only [Pi.neg_apply, h hxy hyz, neg_add]

/-- Pointwise difference of two additive cocycles. -/
theorem IsAdditiveCocycle.sub {K X : Type*} [AddCommGroup K] [LE X] {τ₁ τ₂ : X → X → K}
    (h₁ : IsAdditiveCocycle τ₁) (h₂ : IsAdditiveCocycle τ₂) : IsAdditiveCocycle (τ₁ - τ₂) :=
  fun x y z hxy hyz ↦ by simp only [Pi.sub_apply, h₁ hxy hyz, h₂ hxy hyz, add_sub_add_comm]

/-- Pointwise scalar multiple of an additive cocycle by a distributive scalar. -/
theorem IsAdditiveCocycle.smul {S K X : Type*} [AddZeroClass K] [DistribSMul S K] [LE X] (c : S)
    {τ : X → X → K} (h : IsAdditiveCocycle τ) : IsAdditiveCocycle (c • τ) :=
  fun x y z hxy hyz ↦ by simp only [Pi.smul_apply, h hxy hyz, smul_add]

/-- Any coboundary `(x, y) ↦ b y - b x` associated to `b : X → K` is an additive cocycle. -/
theorem isAdditiveCocycle_sub_of_fn {K X : Type*} [AddCommGroup K] [LE X] (b : X → K) :
    IsAdditiveCocycle (fun x y ↦ b y - b x) := fun _ _ _ _ _ ↦ (sub_add_sub_cancel' _ _ _).symm

end AdditiveCocycle

section AdditiveDerivation

variable {K X : Type*} [CommSemiring K] [IsCancelAdd K] [PartialOrder X]

private def additiveDerivationLinearMap (τ : X → X → K) :
    FinitaryIncidenceAlgebra K X →ₗ[K] IncidenceAlgebra K X where
  toFun f :=
    { toFun x y := τ x y * f x y
      eq_zero_of_not_le' x y hxy := by rw [f.apply_eq_zero_of_not_le hxy, mul_zero] }
  map_add' f g := IncidenceAlgebra.ext fun x y _ ↦ mul_add (τ x y) (f x y) (g x y)
  map_smul' c f := IncidenceAlgebra.ext fun x y _ ↦ mul_left_comm (τ x y) c (f x y)

/-- The *additive derivation* $L_\tau \in \mathrm{Der}_K(FI(X, K), I(X, K))$ associated to an
additive cocycle $\tau$ on $X$, sending $f \in FI(X, K)$ to $(x, y) \mapsto \tau(x, y) f(x, y)$. -/
def additiveDerivation (τ : X → X → K) (hτ : IsAdditiveCocycle τ) :
    TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) where
  toLinearMap := additiveDerivationLinearMap τ
  map_one_eq_zero' := IncidenceAlgebra.ext fun x y _ ↦ by
    change τ x y * (1 : FinitaryIncidenceAlgebra K X) x y = 0
    by_cases hxy : x = y
    · subst hxy; rw [one_apply_self, mul_one, hτ.apply_self_eq_zero]
    · rw [one_apply_of_ne hxy, mul_zero]
  leibniz' f g := IncidenceAlgebra.ext fun x y _ ↦ by
    change τ x y * (f * g) x y =
      (f • additiveDerivationLinearMap τ g) x y +
        (MulOpposite.op g • additiveDerivationLinearMap τ f) x y
    rw [mul_apply, mul_finsum' _ (τ x y) (finite_support_mul f g x y),
      smul_incidenceAlgebra_apply, op_smul_incidenceAlgebra_apply,
      ← finsum_add_distrib (finite_support_smul f (additiveDerivationLinearMap τ g) x y)
        (finite_support_op_smul g (additiveDerivationLinearMap τ f) x y)]
    refine finsum_congr fun z ↦ ?_
    change τ x y * (f x z * g z y) = f x z * (τ z y * g z y) + (τ x z * f x z) * g z y
    by_cases hfxz : f x z = 0
    · simp [hfxz]
    · by_cases hgzy : g z y = 0
      · simp [hgzy]
      · rw [hτ (f.le_of_ne_zero hfxz) (g.le_of_ne_zero hgzy), add_mul, mul_assoc,
          mul_left_comm (τ z y) (f x z) (g z y), add_comm]

theorem additiveDerivation_def (τ : X → X → K) (hτ : IsAdditiveCocycle τ)
    (f : FinitaryIncidenceAlgebra K X) (x y : X) :
    additiveDerivation τ hτ f x y = τ x y * f x y := (rfl)

@[simp, grind =] theorem additiveDerivation_apply (τ : X → X → K) (hτ : IsAdditiveCocycle τ)
    (f : FinitaryIncidenceAlgebra K X) (x y : X) :
    additiveDerivation τ hτ f x y = τ x y * f x y := (rfl)

@[simp] theorem additiveDerivation_zero :
    additiveDerivation (0 : X → X → K) isAdditiveCocycle_zero = 0 := by ext f x y; simp

theorem additiveDerivation_add {τ₁ τ₂ : X → X → K}
    (h₁ : IsAdditiveCocycle τ₁) (h₂ : IsAdditiveCocycle τ₂) :
    additiveDerivation (τ₁ + τ₂) (h₁.add h₂) =
      additiveDerivation τ₁ h₁ + additiveDerivation τ₂ h₂ := by ext f x y; simp [add_mul]

theorem additiveDerivation_smul (c : K) {τ : X → X → K} (h : IsAdditiveCocycle τ) :
    additiveDerivation (c • τ) (h.smul c) = c • additiveDerivation τ h := by
  ext f x y; simp [mul_assoc]

variable (K X) in
/-- The $K$-submodule $\mathrm{ADer}(X, K)$ of additive derivations inside
`TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)`. -/
def additiveDerivationSubmodule :
    Submodule K
      (TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) where
  carrier := {D | ∃ (τ : X → X → K) (hτ : IsAdditiveCocycle τ), D = additiveDerivation τ hτ}
  zero_mem' := ⟨0, isAdditiveCocycle_zero, additiveDerivation_zero.symm⟩
  add_mem' := by
    rintro _ _ ⟨τ₁, hτ₁, rfl⟩ ⟨τ₂, hτ₂, rfl⟩
    exact ⟨τ₁ + τ₂, hτ₁.add hτ₂, (additiveDerivation_add hτ₁ hτ₂).symm⟩
  smul_mem' := by
    rintro c _ ⟨τ, hτ, rfl⟩
    exact ⟨c • τ, hτ.smul c, (additiveDerivation_smul c hτ).symm⟩

variable (K X) in
theorem additiveDerivationSubmodule_def :
    (additiveDerivationSubmodule K X :
        Set (TauCeti.BimoduleDerivation K
          (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X))) =
      {D | ∃ (τ : X → X → K) (hτ : IsAdditiveCocycle τ), D = additiveDerivation τ hτ} := (rfl)

@[grind =] theorem mem_additiveDerivationSubmodule_iff
    {D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)} :
    D ∈ additiveDerivationSubmodule K X ↔
      ∃ (τ : X → X → K) (hτ : IsAdditiveCocycle τ), D = additiveDerivation τ hτ := Iff.rfl

/-- Every `additiveDerivation τ hτ` belongs to `additiveDerivationSubmodule K X`. -/
theorem additiveDerivation_mem_additiveDerivationSubmodule (τ : X → X → K)
    (hτ : IsAdditiveCocycle τ) :
    additiveDerivation τ hτ ∈ additiveDerivationSubmodule K X := ⟨τ, hτ, rfl⟩

end AdditiveDerivation

section AdditiveDerivationRing

variable {K X : Type*} [CommRing K] [PartialOrder X]

theorem additiveDerivation_neg {τ : X → X → K} (h : IsAdditiveCocycle τ) :
    additiveDerivation (-τ) h.neg = -additiveDerivation τ h := by ext f x y; simp

theorem additiveDerivation_sub {τ₁ τ₂ : X → X → K}
    (h₁ : IsAdditiveCocycle τ₁) (h₂ : IsAdditiveCocycle τ₂) :
    additiveDerivation (τ₁ - τ₂) (h₁.sub h₂) =
      additiveDerivation τ₁ h₁ - additiveDerivation τ₂ h₂ := by ext f x y; simp [sub_mul]

end AdditiveDerivationRing

/-! ### 2. Dugas--Wagner Derivation Decomposition -/

section DerivationDecomposition

variable {K X : Type*} [CommRing K] [PartialOrder X]

/-- Any $K$-bimodule derivation $D : FI(X, K) \to I(X, K)$ satisfies $D(e_x)(x, x) = 0$. -/
theorem derivation_vertexIdem_apply_self
    (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X))
    (x : X) : D (vertexIdem x) x x = 0 := by
  have hval := congrArg (fun m : IncidenceAlgebra K X ↦ m x x)
    (congrArg D (isIdempotentElem_vertexIdem x))
  rw [D.leibniz, IncidenceAlgebra.add_apply, vertexIdem_smul_apply_self,
    op_vertexIdem_smul_apply_self] at hval
  exact add_left_cancel (hval.trans (add_zero _).symm)

/-- Any $K$-bimodule derivation $D : FI(X, K) \to I(X, K)$ satisfies $D(e_x)(u, v) = 0$ whenever
$u \ne x$ and $v \ne x$. -/
theorem derivation_vertexIdem_apply_of_ne
    (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X))
    {x u v : X} (hu : u ≠ x) (hv : v ≠ x) : D (vertexIdem x) u v = 0 := by
  have hidem : D (vertexIdem x) =
      (vertexIdem x : FinitaryIncidenceAlgebra K X) • D (vertexIdem x) +
        MulOpposite.op (vertexIdem x : FinitaryIncidenceAlgebra K X) • D (vertexIdem x) := by
    conv_lhs => rw [← isIdempotentElem_vertexIdem x, D.leibniz]
  rw [hidem, IncidenceAlgebra.add_apply, vertexIdem_smul_apply_of_ne hu,
    op_vertexIdem_smul_apply_of_ne hv, add_zero]

/-- For $x < y$, any $K$-bimodule derivation $D : FI(X, K) \to I(X, K)$ satisfies
$D(e_y)(x, y) = -D(e_x)(x, y)$. -/
theorem derivation_vertexIdem_apply_eq_neg
    (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X))
    {x y : X} (hxy : x < y) : D (vertexIdem y) x y = -D (vertexIdem x) x y := by
  have horth : D ((vertexIdem x : FinitaryIncidenceAlgebra K X) * vertexIdem y) = 0 := by
    rw [stdUnit_mul_stdUnit_of_ne hxy.ne, map_zero]
  have hval := congrArg (fun m : IncidenceAlgebra K X ↦ m x y) horth
  rw [D.leibniz, IncidenceAlgebra.add_apply, IncidenceAlgebra.zero_apply,
    vertexIdem_smul_apply_self, op_vertexIdem_smul_apply_self] at hval
  exact eq_neg_of_add_eq_zero_left hval

/-- Canonical incidence-space element $i_0 \in I(X, K)$ extracted from a derivation
$D \in \mathrm{Der}_K(FI(X, K), I(X, K))$ via $i_0(x, y) := D(e_x)(x, y)$. -/
noncomputable def derivationInnerWitness
    (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) :
    IncidenceAlgebra K X where
  toFun x y := D (vertexIdem x) x y
  eq_zero_of_not_le' x _ hxy := (D (vertexIdem x)).apply_eq_zero_of_not_le hxy

theorem derivationInnerWitness_def
    (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X))
    (x y : X) : derivationInnerWitness D x y = D (vertexIdem x) x y := (rfl)

@[simp, grind =] theorem derivationInnerWitness_apply
    (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X))
    (x y : X) : derivationInnerWitness D x y = D (vertexIdem x) x y := (rfl)

/-- The inner derivation generated by `derivationInnerWitness D` agrees with `D` on every vertex
idempotent $e_z$. -/
theorem inner_derivationInnerWitness_vertexIdem
    (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X))
    (z : X) :
    BimoduleDerivation.inner K (derivationInnerWitness D)
        (vertexIdem z : FinitaryIncidenceAlgebra K X) = D (vertexIdem z) := by
  refine IncidenceAlgebra.ext fun u v huv ↦ ?_
  rw [BimoduleDerivation.inner_apply, IncidenceAlgebra.sub_apply]
  by_cases huz : u = z <;> by_cases hvz : v = z
  · subst huz hvz
    rw [vertexIdem_smul_apply_self, op_vertexIdem_smul_apply_self, sub_self,
      derivation_vertexIdem_apply_self]
  · subst huz
    rw [vertexIdem_smul_apply_self, op_vertexIdem_smul_apply_of_ne hvz, sub_zero,
      derivationInnerWitness_apply]
  · subst hvz
    rw [vertexIdem_smul_apply_of_ne huz, op_vertexIdem_smul_apply_self, zero_sub,
      derivationInnerWitness_apply, derivation_vertexIdem_apply_eq_neg D (lt_of_le_of_ne huv huz)]
  · rw [vertexIdem_smul_apply_of_ne huz, op_vertexIdem_smul_apply_of_ne hvz, sub_self,
      derivation_vertexIdem_apply_of_ne D huz hvz]

/-- A derivation vanishing on all vertex idempotents commutes with two-sided vertex-idempotent
sandwiching: $D'(e_x * f * e_y) = e_x \cdot D'(f) \cdot e_y$. -/
theorem derivation_vertexIdem_mul_mul_vertexIdem
    {D' : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)}
    (hD' : ∀ z : X, D' (vertexIdem z) = 0) (x y : X) (f : FinitaryIncidenceAlgebra K X) :
    D' ((vertexIdem x : FinitaryIncidenceAlgebra K X) * f * vertexIdem y) =
      MulOpposite.op (vertexIdem y : FinitaryIncidenceAlgebra K X) •
        ((vertexIdem x : FinitaryIncidenceAlgebra K X) • D' f) := by
  rw [D'.leibniz, hD' y, smul_zero, zero_add, D'.leibniz, hD' x, smul_zero, add_zero]

/-- For any $K$-bimodule derivation $D : FI(X, K) \to I(X, K)$, the standard-unit diagonal
evaluation $(x, y) \mapsto D(e_{xy})(x, y)$ is an additive cocycle on $X$. -/
theorem isAdditiveCocycle_stdUnit_apply
    (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) :
    IsAdditiveCocycle (fun x y ↦ D (stdUnit x y) x y) := by
  intro x y z hxy hyz
  have hval := congrArg (fun m : IncidenceAlgebra K X ↦ m x z)
    (congrArg D (stdUnit_mul_stdUnit_same (R := K) hxy hyz))
  classical
  rw [D.leibniz, IncidenceAlgebra.add_apply, stdUnit_smul_apply hxy, op_stdUnit_smul_apply hyz,
    ite_eq_left rfl, ite_eq_left rfl, add_comm] at hval
  exact hval.symm

/-- Every derivation $D' \in \mathrm{Der}_K(FI(X, K), I(X, K))$ vanishing on all vertex idempotents
equals the additive derivation $L_\tau$ with $\tau(x, y) = D'(e_{xy})(x, y)$. -/
theorem eq_additiveDerivation_of_map_vertexIdem_eq_zero
    {D' : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)}
    (hD' : ∀ z : X, D' (vertexIdem z) = 0) :
    D' = additiveDerivation (fun x y ↦ D' (stdUnit x y) x y)
      (isAdditiveCocycle_stdUnit_apply D') := by
  refine TauCeti.BimoduleDerivation.ext fun f ↦ IncidenceAlgebra.ext fun x y _ ↦ ?_
  have hsand := congrArg (fun m : IncidenceAlgebra K X ↦ m x y)
    (derivation_vertexIdem_mul_mul_vertexIdem hD' x y f)
  rw [vertexIdem_mul_mul_vertexIdem, D'.map_smul, IncidenceAlgebra.constSMul_apply,
    op_vertexIdem_smul_apply_self, vertexIdem_smul_apply_self, smul_eq_mul, mul_comm] at hsand
  exact hsand.symm

/-- **Dugas--Wagner Derivation Decomposition**: over any commutative ring $K$ and any partially
ordered set $X$, every $K$-bimodule derivation $D : FI(X, K) \to I(X, K)$ decomposes as
$D = D_{i_0} + L_\tau$ for an inner derivation $D_{i_0}$ and an additive derivation $L_\tau$. -/
theorem exists_inner_add_additiveDerivation
    (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) :
    ∃ (i₀ : IncidenceAlgebra K X) (τ : X → X → K) (hτ : IsAdditiveCocycle τ),
      D = BimoduleDerivation.inner K i₀ + additiveDerivation τ hτ := by
  let i₀ := derivationInnerWitness D
  let D' := D - BimoduleDerivation.inner K i₀
  have hD' : ∀ z : X, D' (vertexIdem z) = 0 := fun z ↦
    sub_eq_zero.mpr (inner_derivationInnerWitness_vertexIdem D z).symm
  refine ⟨i₀, fun x y ↦ D' (stdUnit x y) x y, isAdditiveCocycle_stdUnit_apply D', ?_⟩
  rw [← eq_additiveDerivation_of_map_vertexIdem_eq_zero hD']
  exact (add_sub_cancel _ _).symm

/-- Submodule form of the Dugas--Wagner decomposition:
$\mathrm{Der}_K(FI(X, K), I(X, K)) = \mathrm{IDer}(X, K) + \mathrm{ADer}(X, K)$. -/
theorem innerSubmodule_sup_additiveDerivationSubmodule :
    BimoduleDerivation.innerSubmodule K
        (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) ⊔
      additiveDerivationSubmodule K X = ⊤ := by
  rw [eq_top_iff]
  intro D _
  obtain ⟨i₀, τ, hτ, rfl⟩ := exists_inner_add_additiveDerivation D
  exact Submodule.add_mem_sup
    ((BimoduleDerivation.mem_innerSubmodule_iff K).mpr ⟨i₀, rfl⟩)
    (mem_additiveDerivationSubmodule_iff.mpr ⟨τ, hτ, rfl⟩)

end DerivationDecomposition

/-! ### 3. All-Comparable Innerness -/

section AllComparable

variable {K X : Type*} [CommRing K] [PartialOrder X]

/-- If $(X, \le)$ possesses an element comparable to every vertex of $X$, then every additive
derivation $L_\tau$ is inner, generated by a diagonal element $\mathrm{diag}(b) \in FI(X, K)$. -/
theorem exists_diag_inner_eq_additiveDerivation_of_exists_comparable
    (hx₀ : ∃ x₀ : X, ∀ x : X, x ≤ x₀ ∨ x₀ ≤ x) (τ : X → X → K) (hτ : IsAdditiveCocycle τ) :
    ∃ b : X → K,
      additiveDerivation τ hτ =
        BimoduleDerivation.inner K
          (diag b : FinitaryIncidenceAlgebra K X).toIncidenceAlgebra := by
  classical
  obtain ⟨x₀, hx₀⟩ := hx₀
  let b : X → K := fun x ↦ if x ≤ x₀ then -τ x x₀ else τ x₀ x
  have hb_ge : ∀ {x : X}, x₀ ≤ x → b x = τ x₀ x := fun {x} hx ↦ by
    by_cases hx' : x ≤ x₀
    · obtain rfl : x = x₀ := le_antisymm hx' hx; simp [b, hτ.apply_self_eq_zero]
    · exact ite_eq_right hx'
  have hcob : ∀ {x y : X}, x ≤ y → b y - b x = τ x y := fun {x y} hxy ↦ by
    rcases hx₀ y with hy | hy
    · simp only [b, ite_eq_left (hxy.trans hy), ite_eq_left hy, hτ hxy hy]; abel
    · rw [hb_ge hy]
      rcases hx₀ x with hx | hx
      · simp only [b, ite_eq_left hx, hτ hx hy]; abel
      · rw [hb_ge hx, hτ hx hxy]; abel
  refine ⟨b, TauCeti.BimoduleDerivation.ext fun g ↦ IncidenceAlgebra.ext fun x y hxy ↦ ?_⟩
  rw [additiveDerivation_apply, BimoduleDerivation.inner_apply,
    IncidenceAlgebra.sub_apply, ← toIncidenceAlgebra_mul_eq_smul,
    ← toIncidenceAlgebra_mul_eq_op_smul, toIncidenceAlgebra_apply, toIncidenceAlgebra_apply,
    mul_diag_apply, diag_mul_apply, mul_comm (g x y) (b y), ← sub_mul, hcob hxy]

/-- If $(X, \le)$ has an element comparable to every vertex, every additive derivation lies in
`innerSubmodule K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)`. -/
theorem additiveDerivation_mem_innerSubmodule_of_exists_comparable
    (hx₀ : ∃ x₀ : X, ∀ x : X, x ≤ x₀ ∨ x₀ ≤ x) (τ : X → X → K) (hτ : IsAdditiveCocycle τ) :
    additiveDerivation τ hτ ∈
      BimoduleDerivation.innerSubmodule K
        (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) := by
  obtain ⟨b, hb⟩ := exists_diag_inner_eq_additiveDerivation_of_exists_comparable hx₀ τ hτ
  exact (BimoduleDerivation.mem_innerSubmodule_iff K).mpr
    ⟨(diag b : FinitaryIncidenceAlgebra K X).toIncidenceAlgebra, hb.symm⟩

/-- If $(X, \le)$ has an element comparable to every vertex, $\mathrm{ADer}(X, K) \subseteq
\mathrm{IDer}(X, K)$. -/
theorem additiveDerivationSubmodule_le_innerSubmodule_of_exists_comparable
    (hx₀ : ∃ x₀ : X, ∀ x : X, x ≤ x₀ ∨ x₀ ≤ x) :
    additiveDerivationSubmodule K X ≤
      BimoduleDerivation.innerSubmodule K
        (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact additiveDerivation_mem_innerSubmodule_of_exists_comparable hx₀ τ hτ

/-- If $(X, \le)$ has an element comparable to every vertex, *every* $K$-bimodule derivation
$FI(X, K) \to I(X, K)$ is inner:
$\mathrm{IDer}(X, K) = \mathrm{Der}_K(FI(X, K), I(X, K))$. -/
theorem innerSubmodule_eq_top_of_exists_comparable
    (hx₀ : ∃ x₀ : X, ∀ x : X, x ≤ x₀ ∨ x₀ ≤ x) :
    BimoduleDerivation.innerSubmodule K
      (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) = ⊤ := by
  rw [← top_le_iff, ← innerSubmodule_sup_additiveDerivationSubmodule, sup_le_iff]
  exact ⟨le_rfl, additiveDerivationSubmodule_le_innerSubmodule_of_exists_comparable hx₀⟩

/-- Pointwise form of `innerSubmodule_eq_top_of_exists_comparable`: when $X$ has an element
comparable to every vertex, every $K$-bimodule derivation $FI(X, K) \to I(X, K)$ equals
`inner K i` for some $i \in I(X, K)$. -/
theorem exists_inner_eq_of_exists_comparable (hx₀ : ∃ x₀ : X, ∀ x : X, x ≤ x₀ ∨ x₀ ≤ x)
    (D : TauCeti.BimoduleDerivation K (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X)) :
    ∃ i : IncidenceAlgebra K X, D = BimoduleDerivation.inner K i := by
  have hmem : D ∈ BimoduleDerivation.innerSubmodule K
      (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) := by
    rw [innerSubmodule_eq_top_of_exists_comparable hx₀]; trivial
  obtain ⟨i, rfl⟩ := (BimoduleDerivation.mem_innerSubmodule_iff K).mp hmem
  exact ⟨i, rfl⟩

end AllComparable

/-! ### 4. Bimodule Automorphism Rigidity -/

section BimoduleRigidity

variable {K X : Type*} [CommRing K] [PartialOrder X]

private theorem isSemilinear_id_linearEquiv_spec
    (G : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X)
    (hG : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X)) G.toAddMonoidHom) :
    let d : X → K := fun x ↦ G (IncidenceAlgebra.delta K X) x x
    (∀ ⦃x y : X⦄, x ≤ y → d x = d y) ∧
      diag d ∈ Subalgebra.center K (FinitaryIncidenceAlgebra K X) ∧
      (∀ m : IncidenceAlgebra K X, diag d • m = MulOpposite.op (diag d) • m) ∧
      (∀ m : IncidenceAlgebra K X, G m = diag d • m) := by
  intro d
  let μ := G (IncidenceAlgebra.delta K X)
  have hleft : ∀ (f : FinitaryIncidenceAlgebra K X) (m : IncidenceAlgebra K X),
      G (f • m) = f • G m := fun f m ↦ hG.map_smul_left f m
  have hright : ∀ (f : FinitaryIncidenceAlgebra K X) (m : IncidenceAlgebra K X),
      G (MulOpposite.op f • m) = MulOpposite.op f • G m := fun f m ↦ hG.map_op_smul_right f m
  have hcomm_μ : ∀ f : FinitaryIncidenceAlgebra K X,
      f • μ = G f.toIncidenceAlgebra ∧ MulOpposite.op f • μ = G f.toIncidenceAlgebra := fun f ↦
    ⟨by simpa [μ, smul_delta] using (hleft f (IncidenceAlgebra.delta K X)).symm,
     by simpa [μ, op_smul_delta] using (hright f (IncidenceAlgebra.delta K X)).symm⟩
  have hd_le : ∀ ⦃x y : X⦄, x ≤ y → d x = d y := fun x y hxy ↦ by
    have hval := congrArg (fun m : IncidenceAlgebra K X ↦ m x y)
      ((hcomm_μ (stdUnit x y)).1.trans (hcomm_μ (stdUnit x y)).2.symm)
    classical
    rw [stdUnit_smul_apply hxy, op_stdUnit_smul_apply hxy, ite_eq_left rfl, ite_eq_left rfl] at hval
    exact hval.symm
  have hd_center : diag d ∈ Subalgebra.center K (FinitaryIncidenceAlgebra K X) := by
    rw [Subalgebra.mem_center_iff]
    exact fun f ↦ ext fun x y hxy ↦ by rw [mul_diag_apply, diag_mul_apply, hd_le hxy, mul_comm]
  have hd_comm : ∀ m : IncidenceAlgebra K X, diag d • m = MulOpposite.op (diag d) • m := fun m ↦
    IncidenceAlgebra.ext fun x y hxy ↦ by
      rw [diag_smul_apply, op_diag_smul_apply, hd_le hxy]; exact mul_comm (d y) (m x y)
  have hd_act : ∀ m : IncidenceAlgebra K X, G m = diag d • m := fun m ↦ by
    refine IncidenceAlgebra.ext fun x y hxy ↦ ?_
    have hsand : MulOpposite.op (vertexIdem y : FinitaryIncidenceAlgebra K X) •
        ((vertexIdem x : FinitaryIncidenceAlgebra K X) • G m) =
        G (m x y • stdUnit x y : FinitaryIncidenceAlgebra K X).toIncidenceAlgebra := by
      rw [← hleft, ← hright, op_vertexIdem_smul_vertexIdem_smul_eq_smul_stdUnit]
    have hval := congrArg (fun n : IncidenceAlgebra K X ↦ n x y)
      (hsand.trans (hcomm_μ (m x y • stdUnit x y)).1.symm)
    rw [op_vertexIdem_smul_apply_self, vertexIdem_smul_apply_self,
      smul_incidenceAlgebra_apply, finsum_eq_single _ y] at hval
    · rw [smul_apply, stdUnit_apply_self hxy, smul_eq_mul, smul_eq_mul, mul_one,
        show μ y y = d y from rfl, ← hd_le hxy, mul_comm, ← smul_eq_mul, ← diag_smul_apply] at hval
      exact hval
    · intro z hz; rw [smul_apply, stdUnit_apply_of_ne_right hz, smul_zero, zero_smul]
  exact ⟨hd_le, hd_center, hd_comm, hd_act⟩

/-- Central unit $z \in U(FI(X, K))$ representing an $(FI(X, K), FI(X, K))$-bimodule linear
automorphism $G : I(X, K) \simeq_K I(X, K)$ via $G(m) = z \cdot m = m \cdot z$. -/
noncomputable def bimoduleAutUnit (G : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X)
    (hG : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X)) G.toAddMonoidHom) :
    (FinitaryIncidenceAlgebra K X)ˣ where
  val := diag fun x ↦ G (IncidenceAlgebra.delta K X) x x
  inv := diag fun x ↦ G.symm (IncidenceAlgebra.delta K X) x x
  val_inv := by
    have hG' := Bimodule.IsSemilinear.symm (η := RingEquiv.refl _) (e := G.toAddEquiv) hG
    apply toIncidenceAlgebra_injective
    rw [toIncidenceAlgebra_one, toIncidenceAlgebra_mul_eq_smul, ← smul_delta (diag _),
      ← (isSemilinear_id_linearEquiv_spec G.symm hG').2.2.2,
      ← (isSemilinear_id_linearEquiv_spec G hG).2.2.2, G.apply_symm_apply]
  inv_val := by
    have hG' := Bimodule.IsSemilinear.symm (η := RingEquiv.refl _) (e := G.toAddEquiv) hG
    apply toIncidenceAlgebra_injective
    rw [toIncidenceAlgebra_one, toIncidenceAlgebra_mul_eq_smul, ← smul_delta (diag _),
      ← (isSemilinear_id_linearEquiv_spec G hG).2.2.2,
      ← (isSemilinear_id_linearEquiv_spec G.symm hG').2.2.2, G.symm_apply_apply]

theorem val_bimoduleAutUnit_eq_diag (G : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X)
    (hG : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X)) G.toAddMonoidHom) :
    (bimoduleAutUnit G hG : FinitaryIncidenceAlgebra K X) =
      diag fun x ↦ G (IncidenceAlgebra.delta K X) x x := (rfl)

@[simp, grind =] theorem val_bimoduleAutUnit_apply_self
    (G : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X)
    (hG : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X)) G.toAddMonoidHom)
    (x : X) :
    (bimoduleAutUnit G hG : FinitaryIncidenceAlgebra K X) x x =
      G (IncidenceAlgebra.delta K X) x x := diag_apply_self _ x

/-- Diagonal entries of `bimoduleAutUnit G hG` are constant along comparable pairs `x ≤ y`. -/
theorem val_bimoduleAutUnit_apply_eq_of_le (G : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X)
    (hG : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X)) G.toAddMonoidHom)
    {x y : X} (hxy : x ≤ y) :
    (bimoduleAutUnit G hG : FinitaryIncidenceAlgebra K X) x x =
      (bimoduleAutUnit G hG : FinitaryIncidenceAlgebra K X) y y := by
  rw [val_bimoduleAutUnit_apply_self, val_bimoduleAutUnit_apply_self]
  exact (isSemilinear_id_linearEquiv_spec G hG).1 hxy

/-- `bimoduleAutUnit G hG` lies in `Subalgebra.center K (FinitaryIncidenceAlgebra K X)`. -/
theorem bimoduleAutUnit_mem_center (G : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X)
    (hG : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X)) G.toAddMonoidHom) :
    (bimoduleAutUnit G hG : FinitaryIncidenceAlgebra K X) ∈
      Subalgebra.center K (FinitaryIncidenceAlgebra K X) :=
  (isSemilinear_id_linearEquiv_spec G hG).2.1

/-- `bimoduleAutUnit G hG` lies in `Subring.center (FinitaryIncidenceAlgebra K X)`. -/
theorem bimoduleAutUnit_mem_subring_center (G : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X)
    (hG : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X)) G.toAddMonoidHom) :
    (bimoduleAutUnit G hG : FinitaryIncidenceAlgebra K X) ∈
      Subring.center (FinitaryIncidenceAlgebra K X) := by
  rw [Subring.mem_center_iff, ← Subalgebra.mem_center_iff (R := K)]
  exact bimoduleAutUnit_mem_center G hG

/-- Left and right actions of `bimoduleAutUnit G hG` on `IncidenceAlgebra K X` coincide. -/
theorem bimoduleAutUnit_smul_eq_op_smul (G : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X)
    (hG : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X)) G.toAddMonoidHom)
    (m : IncidenceAlgebra K X) :
    (bimoduleAutUnit G hG : FinitaryIncidenceAlgebra K X) • m =
      MulOpposite.op (bimoduleAutUnit G hG : FinitaryIncidenceAlgebra K X) • m :=
  (isSemilinear_id_linearEquiv_spec G hG).2.2.1 m

/-- Every bimodule linear automorphism `G` acts on `m` as left convolution by
`bimoduleAutUnit G hG`. -/
theorem apply_eq_bimoduleAutUnit_smul (G : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X)
    (hG : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X)) G.toAddMonoidHom)
    (m : IncidenceAlgebra K X) :
    G m = (bimoduleAutUnit G hG : FinitaryIncidenceAlgebra K X) • m :=
  (isSemilinear_id_linearEquiv_spec G hG).2.2.2 m

/-- Every bimodule linear automorphism `G` acts on `m` as right convolution by
`bimoduleAutUnit G hG`. -/
theorem apply_eq_op_bimoduleAutUnit_smul (G : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X)
    (hG : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X)) G.toAddMonoidHom)
    (m : IncidenceAlgebra K X) :
    G m = MulOpposite.op (bimoduleAutUnit G hG : FinitaryIncidenceAlgebra K X) • m :=
  (apply_eq_bimoduleAutUnit_smul G hG m).trans (bimoduleAutUnit_smul_eq_op_smul G hG m)

/-- **Bimodule Automorphism Rigidity**: every $(FI(X, K), FI(X, K))$-bimodule $K$-linear
automorphism $G : I(X, K) \simeq_K I(X, K)$ is given by action of a unique central unit
$z \in U(Z(FI(X, K)))$ satisfying $G(m) = z \cdot m = m \cdot z$ for all $m \in I(X, K)$. -/
theorem existsUnique_central_unit_of_isSemilinear_id
    (G : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X)
    (hG : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X)) G.toAddMonoidHom) :
    ∃! z : (FinitaryIncidenceAlgebra K X)ˣ,
      (z : FinitaryIncidenceAlgebra K X) ∈ Subalgebra.center K (FinitaryIncidenceAlgebra K X) ∧
        (∀ m : IncidenceAlgebra K X, G m = (z : FinitaryIncidenceAlgebra K X) • m) ∧
        (∀ m : IncidenceAlgebra K X,
          G m = MulOpposite.op (z : FinitaryIncidenceAlgebra K X) • m) := by
  refine ⟨bimoduleAutUnit G hG, ⟨bimoduleAutUnit_mem_center G hG,
    apply_eq_bimoduleAutUnit_smul G hG, apply_eq_op_bimoduleAutUnit_smul G hG⟩, ?_⟩
  rintro z ⟨-, hz, -⟩
  apply Units.ext; apply toIncidenceAlgebra_injective
  rw [← smul_delta (z : FinitaryIncidenceAlgebra K X), ← hz, apply_eq_bimoduleAutUnit_smul G hG,
    smul_delta]

/-- When $(X, \le)$ is connected, every $(FI(X, K), FI(X, K))$-bimodule $K$-linear automorphism
$G : I(X, K) \simeq_K I(X, K)$ is given by scaling with a ground unit $c \in K^\times$. -/
theorem exists_unit_scalar_of_isSemilinear_id [Order.IsConnected X]
    (G : IncidenceAlgebra K X ≃ₗ[K] IncidenceAlgebra K X)
    (hG : Bimodule.IsSemilinear (RingHom.id (FinitaryIncidenceAlgebra K X)) G.toAddMonoidHom) :
    ∃ c : Kˣ,
      bimoduleAutUnit G hG =
        Units.map (algebraMap K (FinitaryIncidenceAlgebra K X)).toMonoidHom c ∧
      ∀ m : IncidenceAlgebra K X, G m = (c : K) • m := by
  obtain ⟨x₀⟩ := Order.IsConnected.nonempty (X := X)
  let c : Kˣ := unitDiag (bimoduleAutUnit G hG) x₀
  have hz : (bimoduleAutUnit G hG : FinitaryIncidenceAlgebra K X) =
      algebraMap K (FinitaryIncidenceAlgebra K X) (c : K) := by
    rw [val_bimoduleAutUnit_eq_diag, algebraMap_eq_diag]
    congr 1; ext x
    have hx : (bimoduleAutUnit G hG : FinitaryIncidenceAlgebra K X) x x = (c : K) :=
      Order.IsConnected.eq_of_le_imp_eq
        (fun _ _ hxy ↦ val_bimoduleAutUnit_apply_eq_of_le G hG hxy) x x₀
    rw [val_bimoduleAutUnit_apply_self] at hx; simpa using hx
  exact ⟨c, Units.ext hz, fun m ↦ by
    rw [apply_eq_bimoduleAutUnit_smul G hG m, hz, Algebra.algebraMap_eq_smul_one, smul_assoc,
      one_smul]⟩

end BimoduleRigidity

end FinitaryIncidenceAlgebra

/-! ### 5. Central Scaling and Semilinear/Anti-Semilinear Conjugation of Derivations -/

namespace BimoduleDerivation

open TauCeti.BimoduleDerivation

section CentralSMul

variable {K R M : Type*} [CommSemiring K] [Semiring R] [AddCommMonoid M]
  [Algebra K R] [Module K M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M] [IsScalarTower K R M]

/-- Scale a `K`-bimodule derivation `D : R → M` by an element `g : R` whose left and right actions
on `M` agree (`∀ m, g • m = op g • m`), sending `r ↦ g • D r`. -/
def smulCentral (g : R) (hg : ∀ m : M, g • m = MulOpposite.op g • m)
    (D : TauCeti.BimoduleDerivation K R M) : TauCeti.BimoduleDerivation K R M where
  toLinearMap :=
    { toFun r := g • D r
      map_add' a b := by rw [map_add, smul_add]
      map_smul' c a := by
        simp only [RingHom.id_apply, TauCeti.BimoduleDerivation.map_smul]
        rw [← IsScalarTower.algebraMap_smul R c (D a), hg,
          ← smul_comm (algebraMap K R c) (MulOpposite.op g) (D a), ← hg,
          IsScalarTower.algebraMap_smul] }
  map_one_eq_zero' := by simp
  leibniz' a b := by
    change g • D (a * b) = a • (g • D b) + MulOpposite.op b • (g • D a)
    rw [D.leibniz, smul_add, hg (a • D b), ← smul_comm a (MulOpposite.op g) (D b), ← hg (D b),
      smul_comm g (MulOpposite.op b) (D a)]

theorem smulCentral_def (g : R) (hg : ∀ m : M, g • m = MulOpposite.op g • m)
    (D : TauCeti.BimoduleDerivation K R M) (r : R) : smulCentral g hg D r = g • D r := (rfl)

@[simp, grind =] theorem smulCentral_apply (g : R) (hg : ∀ m : M, g • m = MulOpposite.op g • m)
    (D : TauCeti.BimoduleDerivation K R M) (r : R) : smulCentral g hg D r = g • D r := (rfl)

@[simp] theorem smulCentral_zero (g : R) (hg : ∀ m : M, g • m = MulOpposite.op g • m) :
    smulCentral g hg (0 : TauCeti.BimoduleDerivation K R M) = 0 := by ext r; simp

theorem smulCentral_add (g : R) (hg : ∀ m : M, g • m = MulOpposite.op g • m)
    (D₁ D₂ : TauCeti.BimoduleDerivation K R M) :
    smulCentral g hg (D₁ + D₂) = smulCentral g hg D₁ + smulCentral g hg D₂ := by
  ext r; simp [smul_add]

@[simp] theorem smulCentral_one (D : TauCeti.BimoduleDerivation K R M) :
    smulCentral (1 : R) (fun m ↦ by simp) D = D := by ext r; simp

theorem smulCentral_mul {g₁ g₂ : R}
    (hg₁ : ∀ m : M, g₁ • m = MulOpposite.op g₁ • m)
    (hg₂ : ∀ m : M, g₂ • m = MulOpposite.op g₂ • m)
    (hg₁₂ : ∀ m : M, (g₁ * g₂) • m = MulOpposite.op (g₁ * g₂) • m)
    (D : TauCeti.BimoduleDerivation K R M) :
    smulCentral (g₁ * g₂) hg₁₂ D = smulCentral g₁ hg₁ (smulCentral g₂ hg₂ D) := by
  ext r; simp [mul_smul]

end CentralSMul

section CentralSMulInner

variable {K R M : Type*} [CommSemiring K] [Semiring R] [AddCommGroup M]
  [Algebra K R] [Module K M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M] [IsScalarTower K R M] [IsScalarTower K Rᵐᵒᵖ M]

/-- Scaling an inner derivation `inner K m` by `g` with `∀ n, g • n = op g • n` produces
`inner K (g • m)`. -/
@[simp] theorem smulCentral_inner (g : R) (hg : ∀ n : M, g • n = MulOpposite.op g • n) (m : M) :
    smulCentral g hg (inner K (A := R) m) = inner K (g • m) := by
  ext r; simp only [smulCentral_apply, inner_apply, smul_sub]
  rw [hg (r • m), ← smul_comm r (MulOpposite.op g) m, ← hg m, smul_comm g (MulOpposite.op r) m]

end CentralSMulInner

section ConjDerivations

variable {K R S M N : Type*} [CommSemiring K] [Semiring R] [Semiring S]
  [Algebra K R] [Algebra K S]

section MonoidTarget

variable [AddCommMonoid M] [AddCommMonoid N] [Module K M] [Module K N]
  [Module R M] [Module Rᵐᵒᵖ M] [Module S N] [Module Sᵐᵒᵖ N]

/-- Conjugate a `K`-bimodule derivation `D : R → M` along `η : R ≃ₐ[K] S` and an `η`-semilinear
`T : M ≃ₗ[K] N`, producing `s ↦ T (D (η.symm s))`. -/
def conjSemilinear (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N)
    (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom)
    (D : TauCeti.BimoduleDerivation K R M) : TauCeti.BimoduleDerivation K S N where
  toLinearMap := T.toLinearMap.comp (D.toLinearMap.comp η.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' s₁ s₂ := by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, coe_toLinearMap,
      LinearEquiv.coe_coe, map_mul, D.leibniz, map_add]
    rw [show T (η.symm s₁ • D (η.symm s₂)) = η (η.symm s₁) • T (D (η.symm s₂)) from
        hT.map_smul_left _ _,
      show T (MulOpposite.op (η.symm s₂) • D (η.symm s₁)) =
        MulOpposite.op (η (η.symm s₂)) • T (D (η.symm s₁)) from hT.map_op_smul_right _ _,
      η.apply_symm_apply, η.apply_symm_apply]

theorem conjSemilinear_def (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N)
    (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom)
    (D : TauCeti.BimoduleDerivation K R M) (s : S) :
    conjSemilinear η T hT D s = T (D (η.symm s)) := (rfl)

@[simp, grind =] theorem conjSemilinear_apply (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N)
    (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom)
    (D : TauCeti.BimoduleDerivation K R M) (s : S) :
    conjSemilinear η T hT D s = T (D (η.symm s)) := (rfl)

@[simp] theorem conjSemilinear_zero (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N)
    (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom) :
    conjSemilinear η T hT (0 : TauCeti.BimoduleDerivation K R M) = 0 := by ext s; simp

theorem conjSemilinear_add (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N)
    (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom)
    (D₁ D₂ : TauCeti.BimoduleDerivation K R M) :
    conjSemilinear η T hT (D₁ + D₂) = conjSemilinear η T hT D₁ + conjSemilinear η T hT D₂ := by
  ext s; simp

theorem conjSemilinear_smul [SMulCommClass K R M] [SMulCommClass K Rᵐᵒᵖ M]
    [SMulCommClass K S N] [SMulCommClass K Sᵐᵒᵖ N] (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N)
    (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom) (c : K)
    (D : TauCeti.BimoduleDerivation K R M) :
    conjSemilinear η T hT (c • D) = c • conjSemilinear η T hT D := by ext s; simp

/-- Conjugate a `K`-bimodule derivation `D : R → M` along `ρ : R ≃ₐ[K] Sᵐᵒᵖ` and a
`ρ`-anti-semilinear `L : M ≃ₗ[K] N`, producing `s ↦ L (D (ρ.symm (op s)))`. -/
def conjAntiSemilinear (ρ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom)
    (D : TauCeti.BimoduleDerivation K R M) : TauCeti.BimoduleDerivation K S N where
  toLinearMap := L.toLinearMap.comp
    (D.toLinearMap.comp (ρ.symm.toLinearMap.comp (MulOpposite.opLinearEquiv K).toLinearMap))
  map_one_eq_zero' := by simp
  leibniz' s₁ s₂ := by
    simp only [LinearMap.comp_apply, MulOpposite.coe_opLinearEquiv, AlgEquiv.toLinearMap_apply,
      coe_toLinearMap, LinearEquiv.coe_coe, MulOpposite.op_mul, map_mul, D.leibniz, map_add]
    rw [show L (ρ.symm (MulOpposite.op s₂) • D (ρ.symm (MulOpposite.op s₁))) =
        MulOpposite.op (ρ (ρ.symm (MulOpposite.op s₂))).unop • L (D (ρ.symm (MulOpposite.op s₁)))
        from hL.map_smul_left _ _,
      show L (MulOpposite.op (ρ.symm (MulOpposite.op s₁)) • D (ρ.symm (MulOpposite.op s₂))) =
        (ρ (ρ.symm (MulOpposite.op s₁))).unop • L (D (ρ.symm (MulOpposite.op s₂)))
        from hL.map_op_smul_right _ _,
      ρ.apply_symm_apply, ρ.apply_symm_apply, MulOpposite.unop_op, MulOpposite.unop_op, add_comm]

theorem conjAntiSemilinear_def (ρ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom)
    (D : TauCeti.BimoduleDerivation K R M) (s : S) :
    conjAntiSemilinear ρ L hL D s = L (D (ρ.symm (MulOpposite.op s))) := (rfl)

@[simp, grind =] theorem conjAntiSemilinear_apply (ρ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom)
    (D : TauCeti.BimoduleDerivation K R M) (s : S) :
    conjAntiSemilinear ρ L hL D s = L (D (ρ.symm (MulOpposite.op s))) := (rfl)

@[simp] theorem conjAntiSemilinear_zero (ρ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom) :
    conjAntiSemilinear ρ L hL (0 : TauCeti.BimoduleDerivation K R M) = 0 := by ext s; simp

theorem conjAntiSemilinear_add (ρ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom)
    (D₁ D₂ : TauCeti.BimoduleDerivation K R M) :
    conjAntiSemilinear ρ L hL (D₁ + D₂) =
      conjAntiSemilinear ρ L hL D₁ + conjAntiSemilinear ρ L hL D₂ := by ext s; simp

theorem conjAntiSemilinear_smul [SMulCommClass K R M] [SMulCommClass K Rᵐᵒᵖ M]
    [SMulCommClass K S N] [SMulCommClass K Sᵐᵒᵖ N] (ρ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom) (c : K)
    (D : TauCeti.BimoduleDerivation K R M) :
    conjAntiSemilinear ρ L hL (c • D) = c • conjAntiSemilinear ρ L hL D := by ext s; simp

end MonoidTarget

section GroupTarget

variable [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
  [IsScalarTower K R M] [IsScalarTower K Rᵐᵒᵖ M]
  [Module S N] [Module Sᵐᵒᵖ N] [SMulCommClass S Sᵐᵒᵖ N]
  [IsScalarTower K S N] [IsScalarTower K Sᵐᵒᵖ N]

/-- Semilinear conjugation transports an inner derivation `inner K m` to `inner K (T m)`. -/
@[simp] theorem conjSemilinear_inner (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N)
    (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom) (m : M) :
    conjSemilinear η T hT (inner K (A := R) m) = inner K (T m) := by
  ext s; simp only [conjSemilinear_apply, inner_apply, map_sub]
  rw [show T (η.symm s • m) = η (η.symm s) • T m from hT.map_smul_left _ _,
    show T (MulOpposite.op (η.symm s) • m) = MulOpposite.op (η (η.symm s)) • T m from
      hT.map_op_smul_right _ _,
    η.apply_symm_apply]

/-- Anti-semilinear conjugation transports an inner derivation `inner K m` to `inner K (-L m)`. -/
@[simp] theorem conjAntiSemilinear_inner (ρ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom) (m : M) :
    conjAntiSemilinear ρ L hL (inner K (A := R) m) = inner K (-L m) := by
  ext s; simp only [conjAntiSemilinear_apply, inner_apply, map_sub, smul_neg]
  rw [show L (ρ.symm (MulOpposite.op s) • m) =
      MulOpposite.op (ρ (ρ.symm (MulOpposite.op s))).unop • L m from hL.map_smul_left _ _,
    show L (MulOpposite.op (ρ.symm (MulOpposite.op s)) • m) =
      (ρ (ρ.symm (MulOpposite.op s))).unop • L m from hL.map_op_smul_right _ _,
    ρ.apply_symm_apply, MulOpposite.unop_op]
  abel

end GroupTarget

end ConjDerivations

end BimoduleDerivation

/-! ### 6. Central-Unit Scaling, Scalar Scaling, and Commutation Identities on `TrivSqZeroExt` -/

namespace TrivSqZeroExt

open _root_.TrivSqZeroExt

section InvCentralSMul

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]

/-- If `(g : R)` acts identically on the left and right of `M`, then so does `(↑g⁻¹ : R)`. -/
theorem smul_eq_op_smul_inv_of_smul_eq_op_smul (g : Rˣ)
    (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m) (m : M) :
    (↑g⁻¹ : R) • m = MulOpposite.op (↑g⁻¹ : R) • m := by
  calc (↑g⁻¹ : R) • m
      = MulOpposite.op ((g : R) * (↑g⁻¹ : R)) • ((↑g⁻¹ : R) • m) := by simp
    _ = MulOpposite.op (↑g⁻¹ : R) • (MulOpposite.op (g : R) • ((↑g⁻¹ : R) • m)) := by
        rw [MulOpposite.op_mul, mul_smul]
    _ = MulOpposite.op (↑g⁻¹ : R) • m := by
        rw [← hg ((↑g⁻¹ : R) • m), ← mul_smul, g.mul_inv, one_smul]

end InvCentralSMul

section ScaleUnitAut

variable {K R M : Type*} [CommSemiring K] [Semiring R] [AddCommMonoid M]
  [Algebra K R] [Module K M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M] [IsScalarTower K R M] [IsScalarTower K Rᵐᵒᵖ M]

/-- Fiber-scaling `K`-algebra automorphism $\widetilde{g}$ of `TrivSqZeroExt R M` induced by a unit
`g : Rˣ` whose left and right actions on `M` agree (`∀ m, g • m = op g • m`), sending
`(r, m) ↦ (r, g • m)`. -/
def scaleUnitAut (g : Rˣ) (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m) :
    TrivSqZeroExt R M ≃ₐ[K] TrivSqZeroExt R M where
  toFun x := inl x.fst + inr ((g : R) • x.snd)
  invFun x := inl x.fst + inr ((↑g⁻¹ : R) • x.snd)
  left_inv x := by ext <;> simp [← mul_smul]
  right_inv x := by ext <;> simp [← mul_smul]
  map_mul' x y := by
    ext; · simp
    · simp only [fst_mul, snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
        zero_add, smul_add]
      rw [hg (x.fst • y.snd), ← smul_comm x.fst (MulOpposite.op (g : R)) y.snd, ← hg y.snd,
        smul_comm (g : R) (MulOpposite.op y.fst) x.snd]
  map_add' x y := by ext <;> simp [smul_add]
  commutes' k := by ext <;> simp [algebraMap_eq_inl']

theorem scaleUnitAut_def (g : Rˣ) (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m)
    (x : TrivSqZeroExt R M) : scaleUnitAut (K := K) g hg x = inl x.fst + inr ((g : R) • x.snd) :=
  (rfl)

theorem scaleUnitAut_apply (g : Rˣ) (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m)
    (x : TrivSqZeroExt R M) : scaleUnitAut (K := K) g hg x = inl x.fst + inr ((g : R) • x.snd) :=
  (rfl)

@[simp, grind =] theorem fst_scaleUnitAut (g : Rˣ)
    (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m) (x : TrivSqZeroExt R M) :
    (scaleUnitAut (K := K) g hg x).fst = x.fst := by simp [scaleUnitAut_def]

@[simp, grind =] theorem snd_scaleUnitAut (g : Rˣ)
    (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m) (x : TrivSqZeroExt R M) :
    (scaleUnitAut (K := K) g hg x).snd = (g : R) • x.snd := by simp [scaleUnitAut_def]

@[simp, grind =] theorem scaleUnitAut_inl (g : Rˣ)
    (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m) (r : R) :
    scaleUnitAut (K := K) g hg (inl r) = inl r := by ext <;> simp

@[simp, grind =] theorem scaleUnitAut_inr (g : Rˣ)
    (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m) (m : M) :
    scaleUnitAut (K := K) g hg (inr m) = inr ((g : R) • m) := by ext <;> simp

@[simp] theorem scaleUnitAut_one :
    scaleUnitAut (K := K) (M := M) (1 : Rˣ) (fun m ↦ by simp) = AlgEquiv.refl := by ext x <;> simp

theorem scaleUnitAut_mul {g₁ g₂ : Rˣ}
    (hg₁ : ∀ m : M, (g₁ : R) • m = MulOpposite.op (g₁ : R) • m)
    (hg₂ : ∀ m : M, (g₂ : R) • m = MulOpposite.op (g₂ : R) • m)
    (hg₁₂ : ∀ m : M, (↑(g₁ * g₂) : R) • m = MulOpposite.op (↑(g₁ * g₂) : R) • m) :
    scaleUnitAut (K := K) (g₁ * g₂) hg₁₂ = (scaleUnitAut g₂ hg₂).trans (scaleUnitAut g₁ hg₁) := by
  ext x <;> simp [mul_smul]

@[simp] theorem scaleUnitAut_symm (g : Rˣ)
    (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m) :
    (scaleUnitAut (K := K) g hg).symm =
      scaleUnitAut g⁻¹ (smul_eq_op_smul_inv_of_smul_eq_op_smul g hg) :=
  AlgEquiv.ext fun x ↦ (scaleUnitAut (K := K) g hg).injective <| by ext <;> simp [← mul_smul]

end ScaleUnitAut

section ScaleScalarAut

variable {K R M : Type*} [CommSemiring K] [Semiring R] [AddCommMonoid M]
  [Algebra K R] [Module K M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M] [IsScalarTower K R M] [IsScalarTower K Rᵐᵒᵖ M]

variable (R M) in
/-- Ground-scalar fiber automorphism $\widetilde{k \cdot 1}$ of `TrivSqZeroExt R M` induced by a
unit `k : Kˣ`, sending `(r, m) ↦ (r, k • m)`. -/
def scaleScalarAut (k : Kˣ) : TrivSqZeroExt R M ≃ₐ[K] TrivSqZeroExt R M where
  toFun x := inl x.fst + inr ((k : K) • x.snd)
  invFun x := inl x.fst + inr ((↑k⁻¹ : K) • x.snd)
  left_inv x := by ext <;> simp [← mul_smul]
  right_inv x := by ext <;> simp [← mul_smul]
  map_mul' x y := by
    ext; · simp
    · simp only [fst_mul, snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
        zero_add, smul_add]
      rw [← IsScalarTower.algebraMap_smul R (k : K) (x.fst • y.snd), ← mul_smul,
        Algebra.commutes (k : K) x.fst, mul_smul, IsScalarTower.algebraMap_smul,
        ← IsScalarTower.algebraMap_smul Rᵐᵒᵖ (k : K) (MulOpposite.op y.fst • x.snd), ← mul_smul,
        Algebra.commutes (k : K) (MulOpposite.op y.fst), mul_smul, IsScalarTower.algebraMap_smul]
  map_add' x y := by ext <;> simp [smul_add]
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

theorem scaleScalarAut_def (k : Kˣ) (x : TrivSqZeroExt R M) :
    scaleScalarAut R M k x = inl x.fst + inr ((k : K) • x.snd) := (rfl)

theorem scaleScalarAut_apply (k : Kˣ) (x : TrivSqZeroExt R M) :
    scaleScalarAut R M k x = inl x.fst + inr ((k : K) • x.snd) := (rfl)

@[simp, grind =] theorem fst_scaleScalarAut (k : Kˣ) (x : TrivSqZeroExt R M) :
    (scaleScalarAut R M k x).fst = x.fst := by simp [scaleScalarAut_def]

@[simp, grind =] theorem snd_scaleScalarAut (k : Kˣ) (x : TrivSqZeroExt R M) :
    (scaleScalarAut R M k x).snd = (k : K) • x.snd := by simp [scaleScalarAut_def]

@[simp, grind =] theorem scaleScalarAut_inl (k : Kˣ) (r : R) :
    scaleScalarAut R M k (inl r) = inl r := by ext <;> simp

@[simp, grind =] theorem scaleScalarAut_inr (k : Kˣ) (m : M) :
    scaleScalarAut R M k (inr m) = inr ((k : K) • m) := by ext <;> simp

@[simp] theorem scaleScalarAut_one : scaleScalarAut R M (1 : Kˣ) = AlgEquiv.refl := by
  ext x <;> simp

theorem scaleScalarAut_mul (k₁ k₂ : Kˣ) :
    scaleScalarAut R M (k₁ * k₂) = (scaleScalarAut R M k₁).trans (scaleScalarAut R M k₂) := by
  ext x; · simp
  · simp [mul_smul, smul_comm (k₂ : K) (k₁ : K)]

@[simp] theorem scaleScalarAut_symm (k : Kˣ) :
    (scaleScalarAut R M k).symm = scaleScalarAut R M k⁻¹ :=
  AlgEquiv.ext fun x ↦ (scaleScalarAut R M k).injective <| by ext <;> simp [← mul_smul]

/-- `scaleScalarAut R M k` coincides with `scaleUnitAut` applied to `algebraMap K R k`. -/
theorem scaleScalarAut_eq_scaleUnitAut (k : Kˣ) :
    scaleScalarAut R M k =
      scaleUnitAut (Units.map (algebraMap K R).toMonoidHom k) (fun m ↦ by
        change algebraMap K R (k : K) • m = MulOpposite.op (algebraMap K R (k : K)) • m
        rw [← MulOpposite.algebraMap_apply, IsScalarTower.algebraMap_smul,
          IsScalarTower.algebraMap_smul]) := by ext x <;> simp

/-- Whenever `M` contains an element with `K`-faithful scalar orbit, `scaleScalarAut R M k` is the
identity iff `k = 1`. -/
theorem scaleScalarAut_eq_refl_iff
    (hM : ∃ m : M, ∀ a b : K, a • m = b • m → a = b) {k : Kˣ} :
    scaleScalarAut R M k = AlgEquiv.refl ↔ k = 1 := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ scaleScalarAut_one⟩
  obtain ⟨m, hm⟩ := hM
  have hval : (scaleScalarAut R M k (inr m)).snd = m :=
    congrArg snd (DFunLike.congr_fun hk (inr m))
  rw [snd_scaleScalarAut, snd_inr] at hval
  exact Units.ext (hm (k : K) 1 (hval.trans (one_smul K m).symm))

end ScaleScalarAut

section TransportCentralSMul

variable {K R S M N : Type*} [CommSemiring K] [Semiring R] [Semiring S]
  [Algebra K R] [Algebra K S] [AddCommMonoid M] [AddCommMonoid N]
  [Module K M] [Module K N] [Module R M] [Module Rᵐᵒᵖ M] [Module S N] [Module Sᵐᵒᵖ N]

/-- Transporting `g : R` with `∀ m, g • m = op g • m` along an `η`-semilinear equivalence `T`
preserves equality of left and right bimodule actions on `N`. -/
theorem smul_eq_op_smul_of_isSemilinear (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N)
    (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom)
    {g : R} (hg : ∀ m : M, g • m = MulOpposite.op g • m) (n : N) :
    η g • n = MulOpposite.op (η g) • n := by
  calc η g • n
      = η g • T (T.symm n) := by rw [T.apply_symm_apply]
    _ = T (g • T.symm n) := (hT.map_smul_left g (T.symm n)).symm
    _ = T (MulOpposite.op g • T.symm n) := by rw [hg]
    _ = MulOpposite.op (η g) • T (T.symm n) := hT.map_op_smul_right g (T.symm n)
    _ = MulOpposite.op (η g) • n := by rw [T.apply_symm_apply]

/-- `Units.map`-typed form of `smul_eq_op_smul_of_isSemilinear`. -/
theorem smul_eq_op_smul_unitsMap_of_isSemilinear (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N)
    (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom)
    {g : Rˣ} (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m) (n : N) :
    (↑(Units.map η.toRingEquiv.toMonoidHom g) : S) • n =
      MulOpposite.op (↑(Units.map η.toRingEquiv.toMonoidHom g) : S) • n := by
  simpa using smul_eq_op_smul_of_isSemilinear η T hT hg n

/-- Transporting `g : Rˣ` with `∀ m, g • m = op g • m` along a `ρ`-anti-semilinear equivalence `L`
preserves equality of left and right bimodule actions for `AlgEquiv.antiAutUnit ρ g`. -/
theorem smul_eq_op_smul_antiAutUnit_of_isAntiSemilinear (ρ : R ≃ₐ[K] Rᵐᵒᵖ) (L : M ≃ₗ[K] M)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom)
    {g : Rˣ} (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m) (m : M) :
    (AlgEquiv.antiAutUnit ρ g : R) • m = MulOpposite.op (AlgEquiv.antiAutUnit ρ g : R) • m := by
  rw [AlgEquiv.val_antiAutUnit]
  calc (ρ (g : R)).unop • m
      = (ρ (g : R)).unop • L (L.symm m) := by rw [L.apply_symm_apply]
    _ = L (MulOpposite.op (g : R) • L.symm m) := (hL.map_op_smul_right (g : R) (L.symm m)).symm
    _ = L ((g : R) • L.symm m) := by rw [← hg]
    _ = MulOpposite.op (ρ (g : R)).unop • L (L.symm m) := hL.map_smul_left (g : R) (L.symm m)
    _ = MulOpposite.op (ρ (g : R)).unop • m := by rw [L.apply_symm_apply]

end TransportCentralSMul

section CommutationIdentities

variable {K R S M N : Type*} [CommSemiring K] [Semiring R] [Semiring S]
  [Algebra K R] [Algebra K S]

section SemilinearTransport

variable [AddCommMonoid M] [AddCommMonoid N] [Module K M] [Module K N]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
  [IsScalarTower K R M] [IsScalarTower K Rᵐᵒᵖ M]
  [Module S N] [Module Sᵐᵒᵖ N] [SMulCommClass S Sᵐᵒᵖ N]
  [IsScalarTower K S N] [IsScalarTower K Sᵐᵒᵖ N]

/-- Commutation of `scaleUnitAut` and `algEquivOfSemilinear`
($\widetilde{\eta} \circ \widetilde{g} = \widetilde{\eta(g)} \circ \widetilde{\eta}$). -/
theorem scaleUnitAut_trans_algEquivOfSemilinear (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N)
    (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom) (g : Rˣ)
    (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m) :
    (scaleUnitAut g hg).trans (algEquivOfSemilinear η T hT) =
      (algEquivOfSemilinear η T hT).trans
        (scaleUnitAut (Units.map η.toRingEquiv.toMonoidHom g)
          (smul_eq_op_smul_unitsMap_of_isSemilinear η T hT hg)) := by
  ext x; · simp
  · simp only [AlgEquiv.trans_apply, snd_algEquivOfSemilinear, snd_scaleUnitAut, Units.coe_map]
    exact hT.map_smul_left (g : R) x.snd

/-- Commutation of `scaleScalarAut` and `algEquivOfSemilinear`
($\widetilde{\eta} \circ \widetilde{k\delta} = \widetilde{k\delta} \circ \widetilde{\eta}$). -/
theorem scaleScalarAut_trans_algEquivOfSemilinear (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N)
    (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom) (k : Kˣ) :
    (scaleScalarAut R M k).trans (algEquivOfSemilinear η T hT) =
      (algEquivOfSemilinear η T hT).trans (scaleScalarAut S N k) := by ext x <;> simp

/-- Bundled commutation of `scaleUnitAut` and `antiAlgEquivOfAntiSemilinear`
($\widetilde{\rho} \circ \widetilde{g} = \widetilde{\rho(g)} \circ \widetilde{\rho}$). -/
theorem scaleUnitAut_trans_antiAlgEquivOfAntiSemilinear (ρ : R ≃ₐ[K] Rᵐᵒᵖ) (L : M ≃ₗ[K] M)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom) (g : Rˣ)
    (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m) :
    (scaleUnitAut g hg).trans (antiAlgEquivOfAntiSemilinear ρ L hL) =
      (antiAlgEquivOfAntiSemilinear ρ L hL).trans
        (AlgEquiv.op (scaleUnitAut (AlgEquiv.antiAutUnit ρ g)
          (smul_eq_op_smul_antiAutUnit_of_isAntiSemilinear ρ L hL hg))) := by
  ext x; apply MulOpposite.unop_injective; ext; · simp
  · simp only [AlgEquiv.trans_apply, snd_unop_antiAlgEquivOfAntiSemilinear, snd_scaleUnitAut,
      AlgEquiv.op_apply_apply, MulOpposite.unop_op, AlgEquiv.val_antiAutUnit]
    rw [hg x.snd]; exact hL.map_op_smul_right (g : R) x.snd

/-- Pointwise commutation of `antiAlgEquivOfAntiSemilinear` and `scaleUnitAut`
($\widetilde{\rho}(\widetilde{g}(x)) = \widetilde{\rho(g)}(\widetilde{\rho}(x))$). -/
theorem antiAlgEquivOfAntiSemilinear_scaleUnitAut_apply (ρ : R ≃ₐ[K] Rᵐᵒᵖ) (L : M ≃ₗ[K] M)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom) (g : Rˣ)
    (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m) (x : TrivSqZeroExt R M) :
    antiAlgEquivOfAntiSemilinear ρ L hL (scaleUnitAut (K := K) g hg x) =
      MulOpposite.op
        (scaleUnitAut (K := K) (AlgEquiv.antiAutUnit ρ g)
          (smul_eq_op_smul_antiAutUnit_of_isAntiSemilinear ρ L hL hg)
          (antiAlgEquivOfAntiSemilinear ρ L hL x).unop) :=
  DFunLike.congr_fun (scaleUnitAut_trans_antiAlgEquivOfAntiSemilinear ρ L hL g hg) x

/-- Bundled commutation of `scaleScalarAut` and `antiAlgEquivOfAntiSemilinear`
($\widetilde{\rho} \circ \widetilde{k\delta} = \widetilde{k\delta} \circ \widetilde{\rho}$). -/
theorem scaleScalarAut_trans_antiAlgEquivOfAntiSemilinear (ρ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom) (k : Kˣ) :
    (scaleScalarAut R M k).trans (antiAlgEquivOfAntiSemilinear ρ L hL) =
      (antiAlgEquivOfAntiSemilinear ρ L hL).trans (AlgEquiv.op (scaleScalarAut S N k)) := by
  ext x; apply MulOpposite.unop_injective; ext <;> simp

/-- Pointwise commutation of `antiAlgEquivOfAntiSemilinear` and `scaleScalarAut`
($\widetilde{\rho}(\widetilde{k\delta}(x)) = \widetilde{k\delta}(\widetilde{\rho}(x))$). -/
theorem antiAlgEquivOfAntiSemilinear_scaleScalarAut_apply (ρ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom) (k : Kˣ)
    (x : TrivSqZeroExt R M) :
    antiAlgEquivOfAntiSemilinear ρ L hL (scaleScalarAut R M k x) =
      MulOpposite.op (scaleScalarAut S N k (antiAlgEquivOfAntiSemilinear ρ L hL x).unop) :=
  DFunLike.congr_fun (scaleScalarAut_trans_antiAlgEquivOfAntiSemilinear ρ L hL k) x

end SemilinearTransport

section DerivationCommutation

variable [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
  [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
  [IsScalarTower K R M] [IsScalarTower K Rᵐᵒᵖ M]
  [Module S N] [Module Sᵐᵒᵖ N] [SMulCommClass S Sᵐᵒᵖ N]
  [IsScalarTower K S N] [IsScalarTower K Sᵐᵒᵖ N]

/-- Commutation of `derivationAut` and `algEquivOfSemilinear`
($\widetilde{\eta} \circ \widetilde{D} = \widetilde{D_\eta} \circ \widetilde{\eta}$). -/
theorem derivationAut_trans_algEquivOfSemilinear (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N)
    (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom)
    (D : TauCeti.BimoduleDerivation K R M) :
    (derivationAut D).trans (algEquivOfSemilinear η T hT) =
      (algEquivOfSemilinear η T hT).trans
        (derivationAut (BimoduleDerivation.conjSemilinear η T hT D)) := by
  ext x <;> simp

/-- Specialization of `derivationAut_trans_algEquivOfSemilinear` to inner derivations
($\widetilde{\eta} \circ \widetilde{D_m} = \widetilde{D_{T(m)}} \circ \widetilde{\eta}$). -/
theorem derivationAut_inner_trans_algEquivOfSemilinear (η : R ≃ₐ[K] S) (T : M ≃ₗ[K] N)
    (hT : Bimodule.IsSemilinear η.toRingHom T.toAddMonoidHom) (m : M) :
    (derivationAut (BimoduleDerivation.inner K m)).trans (algEquivOfSemilinear η T hT) =
      (algEquivOfSemilinear η T hT).trans
        (derivationAut (BimoduleDerivation.inner K (T m))) := by
  rw [derivationAut_trans_algEquivOfSemilinear, BimoduleDerivation.conjSemilinear_inner]

/-- Commutation of `derivationAut` and `scaleUnitAut`
($\widetilde{g} \circ \widetilde{D} = \widetilde{g D} \circ \widetilde{g}$). -/
theorem derivationAut_trans_scaleUnitAut (g : Rˣ)
    (hg : ∀ m : M, (g : R) • m = MulOpposite.op (g : R) • m)
    (D : TauCeti.BimoduleDerivation K R M) :
    (derivationAut D).trans (scaleUnitAut g hg) =
      (scaleUnitAut g hg).trans
        (derivationAut (BimoduleDerivation.smulCentral (g : R) hg D)) := by
  ext x <;> simp [smul_add]

/-- Specialization of `derivationAut_trans_scaleUnitAut` to inner derivations
($\widetilde{g} \circ \widetilde{D_m} = \widetilde{D_{g \cdot m}} \circ \widetilde{g}$). -/
theorem derivationAut_inner_trans_scaleUnitAut (g : Rˣ)
    (hg : ∀ n : M, (g : R) • n = MulOpposite.op (g : R) • n) (m : M) :
    (derivationAut (BimoduleDerivation.inner K m)).trans (scaleUnitAut g hg) =
      (scaleUnitAut g hg).trans
        (derivationAut (BimoduleDerivation.inner K ((g : R) • m))) := by
  rw [derivationAut_trans_scaleUnitAut, BimoduleDerivation.smulCentral_inner]

/-- Commutation of `derivationAut` and `scaleScalarAut`
($\widetilde{k\delta} \circ \widetilde{D} = \widetilde{k D} \circ \widetilde{k\delta}$). -/
theorem derivationAut_trans_scaleScalarAut (k : Kˣ)
    (D : TauCeti.BimoduleDerivation K R M) :
    (derivationAut D).trans (scaleScalarAut R M k) =
      (scaleScalarAut R M k).trans (derivationAut ((k : K) • D)) := by
  ext x <;> simp [smul_add]

/-- Specialization of `derivationAut_trans_scaleScalarAut` to inner derivations
($\widetilde{k\delta} \circ \widetilde{D_m} = \widetilde{D_{k \cdot m}} \circ \widetilde{k\delta}$).
-/
theorem derivationAut_inner_trans_scaleScalarAut (k : Kˣ) (m : M) :
    (derivationAut (BimoduleDerivation.inner K m)).trans (scaleScalarAut R M k) =
      (scaleScalarAut R M k).trans
        (derivationAut (BimoduleDerivation.inner K ((k : K) • m))) := by
  have hsmul : (k : K) • BimoduleDerivation.inner K (A := R) m =
      BimoduleDerivation.inner K ((k : K) • m) := by
    rw [← BimoduleDerivation.innerLinearMap_apply, ← LinearMap.map_smul,
      BimoduleDerivation.innerLinearMap_apply]
  rw [derivationAut_trans_scaleScalarAut, hsmul]

/-- Bundled commutation of `derivationAut` and `antiAlgEquivOfAntiSemilinear`
($\widetilde{\rho} \circ \widetilde{D} = \widetilde{D_\rho} \circ \widetilde{\rho}$). -/
theorem derivationAut_trans_antiAlgEquivOfAntiSemilinear (ρ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom)
    (D : TauCeti.BimoduleDerivation K R M) :
    (derivationAut D).trans (antiAlgEquivOfAntiSemilinear ρ L hL) =
      (antiAlgEquivOfAntiSemilinear ρ L hL).trans
        (AlgEquiv.op (derivationAut (BimoduleDerivation.conjAntiSemilinear ρ L hL D))) := by
  ext x; apply MulOpposite.unop_injective; ext <;> simp

/-- Pointwise commutation of `antiAlgEquivOfAntiSemilinear` and `derivationAut`
($\widetilde{\rho}(\widetilde{D}(x)) = \widetilde{D_\rho}(\widetilde{\rho}(x))$). -/
theorem antiAlgEquivOfAntiSemilinear_derivationAut_apply (ρ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom)
    (D : TauCeti.BimoduleDerivation K R M) (x : TrivSqZeroExt R M) :
    antiAlgEquivOfAntiSemilinear ρ L hL (derivationAut D x) =
      MulOpposite.op
        (derivationAut (BimoduleDerivation.conjAntiSemilinear ρ L hL D)
          (antiAlgEquivOfAntiSemilinear ρ L hL x).unop) :=
  DFunLike.congr_fun (derivationAut_trans_antiAlgEquivOfAntiSemilinear ρ L hL D) x

/-- Specialization of `derivationAut_trans_antiAlgEquivOfAntiSemilinear` to inner derivations
($\widetilde{\rho} \circ \widetilde{D_m} = \widetilde{D_{-L(m)}} \circ \widetilde{\rho}$). -/
theorem derivationAut_inner_trans_antiAlgEquivOfAntiSemilinear (ρ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom) (m : M) :
    (derivationAut (BimoduleDerivation.inner K m)).trans
        (antiAlgEquivOfAntiSemilinear ρ L hL) =
      (antiAlgEquivOfAntiSemilinear ρ L hL).trans
        (AlgEquiv.op (derivationAut (BimoduleDerivation.inner K (-L m)))) := by
  rw [derivationAut_trans_antiAlgEquivOfAntiSemilinear,
    BimoduleDerivation.conjAntiSemilinear_inner]

/-- Pointwise specialization of `antiAlgEquivOfAntiSemilinear_derivationAut_apply` to inner
derivations. -/
theorem antiAlgEquivOfAntiSemilinear_derivationAut_inner_apply (ρ : R ≃ₐ[K] Sᵐᵒᵖ) (L : M ≃ₗ[K] N)
    (hL : Bimodule.IsAntiSemilinear ρ.toRingHom L.toAddMonoidHom) (m : M)
    (x : TrivSqZeroExt R M) :
    antiAlgEquivOfAntiSemilinear ρ L hL (derivationAut (BimoduleDerivation.inner K m) x) =
      MulOpposite.op
        (derivationAut (BimoduleDerivation.inner K (-L m))
          (antiAlgEquivOfAntiSemilinear ρ L hL x).unop) :=
  DFunLike.congr_fun (derivationAut_inner_trans_antiAlgEquivOfAntiSemilinear ρ L hL m) x

end DerivationCommutation

end CommutationIdentities

end TrivSqZeroExt

/-! ### 7. Specialization to $D(X, K)$ and Intended-Domain / Sharpness Witnesses -/

namespace FinitaryIncidenceAlgebra

/-- On the idealization $D(X, K) = FI(X, K) \oplus I(X, K)$ over any nonempty poset $X$ and
commutative semiring $K$, `TrivSqZeroExt.scaleScalarAut` is the identity iff `k = 1`. -/
@[simp] theorem scaleScalarAut_incidenceAlgebra_eq_refl_iff {K X : Type*} [CommSemiring K]
    [PartialOrder X] [Nonempty X] {k : Kˣ} :
    TrivSqZeroExt.scaleScalarAut (FinitaryIncidenceAlgebra K X) (IncidenceAlgebra K X) k =
      AlgEquiv.refl ↔ k = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine TrivSqZeroExt.scaleScalarAut_eq_refl_iff ⟨IncidenceAlgebra.delta K X, fun a b hab ↦ ?_⟩
  simpa using congrArg (fun m : IncidenceAlgebra K X ↦ m x₀ x₀) hab

section Witnesses

/-- Intended-domain witness on the non-locally-finite bounded poset
`P = WithBot (WithTop (Order.AntichainPoset ℕ))` over `ℤ`: `P` has an all-comparable element (`⊥`),
`FI(P, ℤ)` is strictly contained in `I(P, ℤ)`, every `ℤ`-bimodule derivation `FI(P, ℤ) → I(P, ℤ)`
is inner, and there exists a nonzero additive derivation on `FI(P, ℤ)` represented by an inner
derivation of a diagonal element. -/
private theorem exists_nonLocallyFinite_additiveDerivation_inner_witness :
    let P := WithBot (WithTop (Order.AntichainPoset ℕ))
    IsEmpty (LocallyFiniteOrder P) ∧
      BimoduleDerivation.innerSubmodule ℤ
        (FinitaryIncidenceAlgebra ℤ P) (IncidenceAlgebra ℤ P) = ⊤ ∧
      ∃ (τ : P → P → ℤ) (hτ : IsAdditiveCocycle τ) (b : P → ℤ),
        additiveDerivation τ hτ ≠ 0 ∧
        additiveDerivation τ hτ =
          BimoduleDerivation.inner ℤ
            (diag b : FinitaryIncidenceAlgebra ℤ P).toIncidenceAlgebra := by
  intro P
  have hall : ∃ x₀ : P, ∀ x : P, x ≤ x₀ ∨ x₀ ≤ x := ⟨⊥, fun _ ↦ Or.inr bot_le⟩
  let h : P → ℤ := fun x ↦
    match x with
    | ⊥ => 0
    | (⊤ : WithTop (Order.AntichainPoset ℕ)) => 2
    | ((_ : Order.AntichainPoset ℕ) : WithTop (Order.AntichainPoset ℕ)) => 1
  have hτ : IsAdditiveCocycle (fun x y : P ↦ h y - h x) := isAdditiveCocycle_sub_of_fn h
  obtain ⟨b, hb⟩ :=
    exists_diag_inner_eq_additiveDerivation_of_exists_comparable hall (fun x y ↦ h y - h x) hτ
  refine ⟨not_locallyFiniteOrder_antichainPoset,
    innerSubmodule_eq_top_of_exists_comparable hall, fun x y ↦ h y - h x, hτ, b, ?_, hb⟩
  intro hzero
  have hval := congrArg (fun D : TauCeti.BimoduleDerivation ℤ
      (FinitaryIncidenceAlgebra ℤ P) (IncidenceAlgebra ℤ P) ↦
      D (stdUnit (⊥ : P) ⊤) ⊥ ⊤) hzero
  have hle : (⊥ : P) ≤ (⊤ : P) := bot_le
  simp only [additiveDerivation_apply, stdUnit_apply_self hle, mul_one] at hval
  have hzero_rhs : (0 : TauCeti.BimoduleDerivation ℤ
      (FinitaryIncidenceAlgebra ℤ P) (IncidenceAlgebra ℤ P)) (stdUnit (⊥ : P) ⊤) ⊥ ⊤ = 0 := rfl
  rw [hzero_rhs] at hval
  change (2 : ℤ) - 0 = 0 at hval; omega

/-- Four-element crown poset $X_2 = \{a, c\} < \{b, d\}$ used to witness sharpness of the
all-comparable hypothesis in `innerSubmodule_eq_top_of_exists_comparable`. -/
private structure CrownPoset where
  tier : Bool
  side : Bool
  deriving DecidableEq

private instance : PartialOrder CrownPoset where
  le x y := x = y ∨ (x.tier = false ∧ y.tier = true)
  le_refl x := Or.inl rfl
  le_trans := by
    rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ ⟨t₃, s₃⟩
    cases t₁ <;> cases s₁ <;> cases t₂ <;> cases s₂ <;> cases t₃ <;> cases s₃ <;> decide
  le_antisymm := by
    rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩
    cases t₁ <;> cases s₁ <;> cases t₂ <;> cases s₂ <;> decide

private instance (x y : CrownPoset) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (x = y ∨ (x.tier = false ∧ y.tier = true)))

/-- Hypothesis-sharpness witness on the connected four-element crown poset $X_2$: without an
element comparable to every vertex, an additive derivation over `ℤ` need not be inner
($\mathrm{ADer}(X_2, \mathbb{Z}) \not\subseteq \mathrm{IDer}(X_2, \mathbb{Z})$). -/
theorem exists_connected_poset_additiveDerivation_notMem_innerSubmodule :
    ∃ (X : Type) (_ : PartialOrder X),
      Order.IsConnected X ∧
      ¬ (additiveDerivationSubmodule ℤ X ≤
        BimoduleDerivation.innerSubmodule ℤ
          (FinitaryIncidenceAlgebra ℤ X) (IncidenceAlgebra ℤ X)) := by
  let a : CrownPoset := ⟨false, false⟩
  let c : CrownPoset := ⟨false, true⟩
  let b : CrownPoset := ⟨true, false⟩
  let d : CrownPoset := ⟨true, true⟩
  have hconn : Order.IsConnected CrownPoset := by
    refine ⟨⟨a⟩, ?_⟩
    have h_ab : Order.CompConnected CrownPoset a b :=
      Relation.EqvGen.rel a b (Or.inl (Or.inr ⟨rfl, rfl⟩))
    have h_cb : Order.CompConnected CrownPoset c b :=
      Relation.EqvGen.rel c b (Or.inl (Or.inr ⟨rfl, rfl⟩))
    have h_ad : Order.CompConnected CrownPoset a d :=
      Relation.EqvGen.rel a d (Or.inl (Or.inr ⟨rfl, rfl⟩))
    have h_a : ∀ x : CrownPoset, Order.CompConnected CrownPoset a x := by
      rintro ⟨(_ | _), (_ | _)⟩
      · exact Order.compConnected_refl a
      · exact Order.compConnected_trans h_ab (Order.compConnected_symm h_cb)
      · exact h_ab
      · exact h_ad
    exact fun x y ↦ Order.compConnected_trans (Order.compConnected_symm (h_a x)) (h_a y)
  let τ : CrownPoset → CrownPoset → ℤ := fun x y ↦ if x = a ∧ y = b then 1 else 0
  have hτ : IsAdditiveCocycle τ := by
    rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ ⟨t₃, s₃⟩ h₁₂ h₂₃; revert h₁₂ h₂₃
    cases t₁ <;> cases s₁ <;> cases t₂ <;> cases s₂ <;> cases t₃ <;> cases s₃ <;> decide
  refine ⟨CrownPoset, inferInstance, hconn, fun hle ↦ ?_⟩
  obtain ⟨m, hm⟩ := (BimoduleDerivation.mem_innerSubmodule_iff ℤ).mp
    (hle (additiveDerivation_mem_additiveDerivationSubmodule τ hτ))
  have hedge : ∀ (u v : CrownPoset), (huv : u ≤ v) → m v v - m u u = τ u v := fun u v huv ↦ by
    have hval := congrArg
      (fun D : TauCeti.BimoduleDerivation ℤ
          (FinitaryIncidenceAlgebra ℤ CrownPoset) (IncidenceAlgebra ℤ CrownPoset) ↦
        D (stdUnit u v) u v) hm
    rw [BimoduleDerivation.inner_apply, IncidenceAlgebra.sub_apply,
      stdUnit_smul_apply huv, op_stdUnit_smul_apply huv, ite_eq_left rfl, ite_eq_left rfl,
      additiveDerivation_apply, stdUnit_apply_self huv, mul_one] at hval
    exact hval
  have h1 := hedge a b (Or.inr ⟨rfl, rfl⟩)
  have h2 := hedge a d (Or.inr ⟨rfl, rfl⟩)
  have h3 := hedge c b (Or.inr ⟨rfl, rfl⟩)
  have h4 := hedge c d (Or.inr ⟨rfl, rfl⟩)
  have ht1 : τ a b = 1 := by decide
  have ht2 : τ a d = 0 := by decide
  have ht3 : τ c b = 0 := by decide
  have ht4 : τ c d = 0 := by decide
  omega

end Witnesses

end FinitaryIncidenceAlgebra

end PaperLib
