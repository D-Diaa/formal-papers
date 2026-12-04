module

public import PaperLib.NumberTheory.ModularForms.KatzThetaUnitRootSplit.UnitRootSubbundle
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.LinearAlgebra.SymmetricPower.Basis

/-!
# Gauss–Manin Connection, Kodaira–Spencer Isomorphism, and Katz's `θ`-Derivation

This module builds the algebraic differential geometry underlying Katz's `p`-adic `θ`-operator
on top of `OrdinaryHodgeCrystal` and its canonical Dwork–Katz unit-root projection `π_unit`:

1. Connections `Connection d M` relative to a derivation `d : Derivation R₀ R Ω¹`, together
   with induced connections on symmetric powers `Sym[R]^k H` (`connectionSym`).
2. The intrinsic `R`-linear Kodaira–Spencer map `kodairaSpencer : ω ⊗[R] ω →ₗ[R] Ω¹` derived
   from the Gauss–Manin connection and the symplectic Poincaré pairing on `H`.
3. Katz's geometric weight-shifting operator
   `katzThetaWeight k : Sym[R]^k ω →ₗ[R₀] Sym[R]^(k + 2) ω` defined as the exact 5-arrow
   composite `Sym^k ω ↪ Sym^k H →[∇] Ω¹ ⊗ Sym^k H →[π_unit] Ω¹ ⊗ Sym^k ω →[KS⁻¹] ω⊗² ⊗ Sym^k ω
   → Sym^(k+2) ω`, assembled onto the graded ring `V = ⨁ k, Sym[R]^k ω`.
4. Exact trivialization formula `θ_k(f · ω₀^k) = (∂_KS(f) + k γ_unit f) · ω₀^(k+2)`,
   the Leibniz rule across weights, and the diamond-operator twist
   `⟨a⟩ (θ f) = a² • θ (⟨a⟩ f)` sending weight-`k` eigenforms to weight-`(k + 2)` eigenforms.
5. Explicit instantiated witnesses on the Tate curve over `ℤ_[p]⟦q⟧` (where `KS` is an
   isomorphism, `γ_unit = 0`, and `θ` acts as `q d/dq`) and on a twisted connection with
   non-vanishing `γ_unit`.

## Main definitions

* `PaperLib.PadicModularTheta.Connection`: algebraic connection `M →ₗ[R₀] Ω¹ ⊗[R] M` satisfying
  the Leibniz rule with respect to `d : Derivation R₀ R Ω¹`.
* `PaperLib.PadicModularTheta.GaussManinCrystal`: ordinary Hodge crystal paired with a
  Gauss–Manin connection and non-degenerate alternating Poincaré pairing.
* `PaperLib.PadicModularTheta.GaussManinCrystal.kodairaSpencer`: canonical Kodaira–Spencer map
  `ω ⊗[R] ω →ₗ[R] Ω¹`.
* `PaperLib.PadicModularTheta.GaussManinCrystal.connectionSym`: induced Gauss–Manin connection
  on `Sym[R]^k H`.
* `PaperLib.PadicModularTheta.GaussManinCrystal.katzThetaWeight`: Katz's geometric operator
  `Sym[R]^k ω →ₗ[R₀] Sym[R]^(k + 2) ω`.
* `PaperLib.PadicModularTheta.GaussManinCrystal.katzTheta`: assembled operator on
  `⨁ k, Sym[R]^k ω`.
* `PaperLib.PadicModularTheta.GaussManinCrystal.diamondOp`: weight-`k` diamond action on
  `⨁ k, Sym[R]^k ω`.

## Main results

* `PaperLib.PadicModularTheta.GaussManinCrystal.katzThetaWeight_smul_hodgePow`: explicit formula
  `θ_k(f · ω₀^k) = (∂_KS(f) + k γ_unit f) · ω₀^(k+2)`.
* `PaperLib.PadicModularTheta.GaussManinCrystal.katzThetaWeight_mul_hodgePow`: Leibniz rule for
  `θ` on trivialized modular forms of arbitrary weights `k₁, k₂`.
* `PaperLib.PadicModularTheta.GaussManinCrystal.diamondOp_katzTheta`: diamond commutation
  `⟨a⟩ (θ x) = a² • θ (⟨a⟩ x)` and weight-`(k + 2)` eigenform shift.
* `PaperLib.PadicModularTheta.tateGaussManinSystem_theta_eq_qDeriv`: Tate-curve instantiation
  proving `θ_k(f · ω_can^k) = (q d/dq f) · ω_can^(k+2)`.

## References

* N. M. Katz, *p-adic L-functions for CM fields*, Invent. Math. 49 (1978), 199–297, Ch. II.
* F. Q. Gouvêa, *Arithmetic of p-adic Modular Forms*, LNM 1304, Springer (1988), Ch. I.4.
* H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer (2004), Ch. 5.2.
-/

public section

namespace PaperLib.PadicModularTheta

open scoped TensorProduct PowerSeries

universe u₀ u v w

/-! ### Algebraic Connections Relative to a Derivation -/

/-- An algebraic connection `∇ : M → Ω¹ ⊗[R] M` on an `R`-module `M` relative to a base
derivation `d : Derivation R₀ R Ω¹`. -/
structure Connection {R₀ : Type u₀} {R : Type u} {Ω : Type w}
    [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup Ω] [Module R₀ Ω] [Module R Ω] [IsScalarTower R₀ R Ω]
    (d : Derivation R₀ R Ω)
    (M : Type v) [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M] where
  /-- The underlying `R₀`-linear map `M →ₗ[R₀] Ω¹ ⊗[R] M`. -/
  toLinearMap : M →ₗ[R₀] Ω ⊗[R] M
  /-- The Leibniz rule `∇(r • m) = d r ⊗ₜ m + r • ∇ m`. -/
  leibniz : ∀ (r : R) (m : M), toLinearMap (r • m) = d r ⊗ₜ[R] m + r • toLinearMap m

namespace Connection

variable {R₀ : Type u₀} {R : Type u} {Ω : Type w}
variable [CommRing R₀] [CommRing R] [Algebra R₀ R]
variable [AddCommGroup Ω] [Module R₀ Ω] [Module R Ω] [IsScalarTower R₀ R Ω]
variable {d : Derivation R₀ R Ω}
variable {M : Type v} [AddCommGroup M] [Module R₀ M] [Module R M] [IsScalarTower R₀ R M]

instance : CoeFun (Connection d M) (fun _ => M → Ω ⊗[R] M) where
  coe c := c.toLinearMap

/-- Extensionality for connections. -/
@[ext]
theorem ext {c₁ c₂ : Connection d M} (h : ∀ m, c₁ m = c₂ m) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr
  ext m
  exact h m

/-- Additivity of a connection. -/
@[simp]
theorem map_add (c : Connection d M) (x y : M) : c (x + y) = c x + c y :=
  c.toLinearMap.map_add x y

/-- Zero preservation of a connection. -/
@[simp]
theorem map_zero (c : Connection d M) : c 0 = 0 :=
  c.toLinearMap.map_zero

/-- Negation preservation of a connection. -/
@[simp]
theorem map_neg (c : Connection d M) (x : M) : c (-x) = -c x :=
  c.toLinearMap.map_neg x

/-- Subtraction preservation of a connection. -/
@[simp]
theorem map_sub (c : Connection d M) (x y : M) : c (x - y) = c x - c y :=
  c.toLinearMap.map_sub x y

/-- `R₀`-linearity of a connection. -/
theorem map_smul_base (c : Connection d M) (a : R₀) (x : M) : c (a • x) = a • c x :=
  c.toLinearMap.map_smul a x

/-- Finite-sum preservation of a connection. -/
theorem map_sum {ι : Type*} (c : Connection d M) (s : Finset ι) (f : ι → M) :
    c (∑ i ∈ s, f i) = ∑ i ∈ s, c (f i) :=
  _root_.map_sum c.toLinearMap f s

/-- Directional covariant derivative `∇_ξ : M →ₗ[R₀] M` obtained by contracting `∇` with
a functional `ξ : Ω¹ →ₗ[R] R`. -/
noncomputable def covDeriv (c : Connection d M) (ξ : Ω →ₗ[R] R) : M →ₗ[R₀] M :=
  ((TensorProduct.lid R M).toLinearMap.comp
    (TensorProduct.map ξ (LinearMap.id : M →ₗ[R] M))).restrictScalars R₀
    |>.comp c.toLinearMap

/-- Defining formula for `covDeriv`. -/
theorem covDeriv_def (c : Connection d M) (ξ : Ω →ₗ[R] R) (m : M) :
    c.covDeriv ξ m = TensorProduct.lid R M (TensorProduct.map ξ LinearMap.id (c m)) := by
  unfold covDeriv
  rfl

/-- Leibniz rule for the directional covariant derivative `∇_ξ`. -/
theorem covDeriv_leibniz (c : Connection d M) (ξ : Ω →ₗ[R] R) (r : R) (m : M) :
    c.covDeriv ξ (r • m) = ξ (d r) • m + r • c.covDeriv ξ m := by
  rw [covDeriv_def, c.leibniz, _root_.map_add, _root_.map_add, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.lid_tmul, map_smul, map_smul]
  rfl

end Connection

/-! ### Symmetric Power Multiplication Helpers -/

section SymPowerOps

variable {R : Type} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Base-ring `R₀`-module structure on `Sym[R]^k M` via restriction along `algebraMap`. -/
noncomputable scoped instance (priority := 100) instModuleBaseSymmetricPower {R₀ : Type u₀}
    [CommRing R₀] [Algebra R₀ R] (k : ℕ) : Module R₀ (Sym[R]^k M) :=
  Module.compHom (Sym[R]^k M) (algebraMap R₀ R)

/-- Scalar tower `R₀ → R → Sym[R]^k M` matching `instModuleBaseSymmetricPower`. -/
scoped instance (priority := 100) instIsScalarTowerBaseSymmetricPower {R₀ : Type u₀} [CommRing R₀]
    [Algebra R₀ R] (k : ℕ) : IsScalarTower R₀ R (Sym[R]^k M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The `k`-th symmetric power `v^{\odot k} ∈ Sym[R]^k M` of a single vector `v ∈ M`. -/
noncomputable def symPowVec (k : ℕ) (v : M) : Sym[R]^k M :=
  ⨂ₛ[R] (_ : Fin k), v

/-- Defining equation for `symPowVec`. -/
theorem symPowVec_def (k : ℕ) (v : M) : symPowVec (R := R) k v = ⨂ₛ[R] (_ : Fin k), v := by
  unfold symPowVec
  rfl

/-- `consMul` advances `symPowVec k v` to `symPowVec (k + 1) v`. -/
@[simp]
theorem consMul_symPowVec (k : ℕ) (v : M) :
    SymmetricPower.consMul R M k v (symPowVec (R := R) k v) = symPowVec (R := R) (k + 1) v := by
  rw [symPowVec_def, symPowVec_def, SymmetricPower.consMul_tprod]
  congr 1
  ext i
  refine Fin.cases rfl (fun _ => rfl) i

/-- `SymmetricPower.map f` sends `symPowVec k v` to `symPowVec k (f v)`. -/
@[simp]
theorem symmetricPower_map_symPowVec {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (k : ℕ) (v : M) :
    SymmetricPower.map (ι := Fin k) f (symPowVec (R := R) k v) = symPowVec (R := R) k (f v) := by
  rw [symPowVec_def, symPowVec_def, SymmetricPower.map_tprod]

/-- Left-inserting an `Ω¹`-valued vector into `Sym[R]^k M`:
`(Ω¹ ⊗[R] M) →ₗ[R] Sym[R]^k M →ₗ[R] Ω¹ ⊗[R] Sym[R]^(k + 1) M`. -/
noncomputable def tensorConsMul (Ω : Type w) [AddCommGroup Ω] [Module R Ω] (k : ℕ) :
    (Ω ⊗[R] M) →ₗ[R] Sym[R]^k M →ₗ[R] Ω ⊗[R] Sym[R]^(k + 1) M :=
  TensorProduct.lift
    { toFun := fun α =>
        { toFun := fun m =>
            { toFun := fun x => α ⊗ₜ[R] SymmetricPower.consMul R M k m x
              map_add' := fun x y => by rw [map_add, TensorProduct.tmul_add]
              map_smul' := fun r x => by rw [map_smul, TensorProduct.tmul_smul]; rfl }
          map_add' := fun m₁ m₂ => by
            ext x; simp [TensorProduct.tmul_add]
          map_smul' := fun r m => by
            ext x; simp [TensorProduct.tmul_smul] }
      map_add' := fun α₁ α₂ => by
        ext m x; simp [TensorProduct.add_tmul]
      map_smul' := fun r α => by
        ext m x; simp [TensorProduct.smul_tmul'] }

/-- Evaluation of `tensorConsMul` on pure tensors. -/
@[simp]
theorem tensorConsMul_tmul (Ω : Type w) [AddCommGroup Ω] [Module R Ω]
    (k : ℕ) (α : Ω) (m : M) (x : Sym[R]^k M) :
    tensorConsMul (R := R) (M := M) Ω k (α ⊗ₜ[R] m) x =
      α ⊗ₜ[R] SymmetricPower.consMul R M k m x := by
  unfold tensorConsMul
  simp

/-- Functoriality of `tensorConsMul` under `TensorProduct.map id (SymmetricPower.map f)`. -/
theorem tensorMap_symmetricPower_tensorConsMul {Ω : Type w} [AddCommGroup Ω] [Module R Ω]
    {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (k : ℕ)
    (t : Ω ⊗[R] M) (x : Sym[R]^k M) :
    TensorProduct.map (LinearMap.id : Ω →ₗ[R] Ω) (SymmetricPower.map (ι := Fin (k + 1)) f)
        (tensorConsMul Ω k t x) =
      tensorConsMul Ω k (TensorProduct.map LinearMap.id f t)
        (SymmetricPower.map (ι := Fin k) f x) := by
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | tmul α m =>
    simp only [tensorConsMul_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
    congr 1
    have hlin : (SymmetricPower.map (ι := Fin (k + 1)) f).comp
        (SymmetricPower.consMul R M k m) =
        (SymmetricPower.consMul R N k (f m)).comp (SymmetricPower.map (ι := Fin k) f) := by
      apply SymmetricPower.ext
      intro v
      simp only [LinearMap.comp_apply, SymmetricPower.consMul_tprod, SymmetricPower.map_tprod]
      congr 1
      ext i
      refine Fin.cases rfl (fun _ => rfl) i
    exact LinearMap.congr_fun hlin x

/-- Canonical symmetric multiplication `(M ⊗[R] M) ⊗[R] Sym[R]^k M →ₗ[R] Sym[R]^(k + 2) M`
sending `(w₁ ⊗ w₂) ⊗ x ↦ w₁ ⊙ w₂ ⊙ x`. -/
noncomputable def symMulTwo (k : ℕ) :
    (M ⊗[R] M) ⊗[R] Sym[R]^k M →ₗ[R] Sym[R]^(k + 2) M :=
  TensorProduct.lift
    (TensorProduct.lift
      { toFun := fun w₁ =>
          { toFun := fun w₂ =>
              (SymmetricPower.consMul R M (k + 1) w₁).comp (SymmetricPower.consMul R M k w₂)
            map_add' := fun w₂ w₂' => by
              ext x; simp [LinearMap.comp_apply, map_add]
            map_smul' := fun r w₂ => by
              ext x; simp [LinearMap.comp_apply, map_smul] }
        map_add' := fun w₁ w₁' => by
          ext w₂ x; simp [LinearMap.comp_apply]
        map_smul' := fun r w₁ => by
          ext w₂ x; simp [LinearMap.comp_apply] })

/-- Evaluation of `symMulTwo` on pure tensors. -/
@[simp]
theorem symMulTwo_tmul (k : ℕ) (w₁ w₂ : M) (x : Sym[R]^k M) :
    symMulTwo (R := R) (M := M) k ((w₁ ⊗ₜ[R] w₂) ⊗ₜ[R] x) =
      SymmetricPower.consMul R M (k + 1) w₁ (SymmetricPower.consMul R M k w₂ x) := by
  unfold symMulTwo
  simp

/-- Evaluation of `symMulTwo` on a pure tensor `(w ⊗ w)` and `symPowVec k w`. -/
theorem symMulTwo_tmul_symPowVec (k : ℕ) (w : M) :
    symMulTwo (R := R) (M := M) k ((w ⊗ₜ[R] w) ⊗ₜ[R] symPowVec (R := R) k w) =
      symPowVec (R := R) (k + 2) w := by
  rw [symMulTwo_tmul, consMul_symPowVec, consMul_symPowVec]

end SymPowerOps

/-! ### Gauss–Manin Connection & Kodaira–Spencer System -/

/-- A rank-2 ordinary Hodge crystal equipped with a Gauss–Manin connection `∇` relative to
`d : Derivation R₀ R Ω¹` and a non-degenerate alternating symplectic Poincaré pairing `⟨·, ·⟩`. -/
structure GaussManinCrystal {R₀ : Type u₀} {R : Type u} {Ω : Type w}
    [CommRing R₀] [CommRing R] [Algebra R₀ R]
    [AddCommGroup Ω] [Module R₀ Ω] [Module R Ω] [IsScalarTower R₀ R Ω]
    (p : R) (σ : R →+* R) (d : Derivation R₀ R Ω)
    (H : Type v) [AddCommGroup H] [Module R₀ H] [Module R H] [IsScalarTower R₀ R H] where
  /-- The underlying ordinary Frobenius Hodge crystal `(H, ω, F)`. -/
  crystal : OrdinaryHodgeCrystal p σ H
  /-- The Gauss–Manin connection `∇ : H →ₗ[R₀] Ω¹ ⊗[R] H`. -/
  connection : Connection d H
  /-- The alternating symplectic Poincaré pairing `⟨·, ·⟩ : H × H → R`. -/
  pairing : H →ₗ[R] H →ₗ[R] R
  /-- Alternation of the Poincaré pairing: `⟨x, x⟩ = 0`. -/
  pairing_alternating : ∀ x : H, pairing x x = 0
  /-- Non-degeneracy of the Poincaré pairing on the adapted basis: `⟨ω₀, η₀⟩ ∈ Rˣ`. -/
  pairing_basis_unit : IsUnit (pairing (crystal.basis 0) (crystal.basis 1))

namespace GaussManinCrystal

section KodairaSpencer

variable {R₀ : Type u₀} {R : Type u} {Ω : Type w}
variable [CommRing R₀] [CommRing R] [Algebra R₀ R]
variable [AddCommGroup Ω] [Module R₀ Ω] [Module R Ω] [IsScalarTower R₀ R Ω]
variable {p : R} {σ : R →+* R} {d : Derivation R₀ R Ω}
variable {H : Type v} [AddCommGroup H] [Module R₀ H] [Module R H] [IsScalarTower R₀ R H]

/-- The Hodge line `ω` is isotropic for the symplectic Poincaré pairing. -/
theorem pairing_eq_zero_of_mem_hodge (G : GaussManinCrystal p σ d H)
    {w₁ w₂ : H} (hw₁ : w₁ ∈ G.crystal.hodge) (hw₂ : w₂ ∈ G.crystal.hodge) :
    G.pairing w₁ w₂ = 0 := by
  rw [G.crystal.hodge_eq_span, Submodule.mem_span_singleton] at hw₁ hw₂
  obtain ⟨r₁, rfl⟩ := hw₁
  obtain ⟨r₂, rfl⟩ := hw₂
  simp [G.pairing_alternating]

/-- Pairing a vector `x ∈ H` against an `Ω¹`-valued vector `Ω¹ ⊗[R] H →ₗ[R] Ω¹`. -/
noncomputable def pairOmega (G : GaussManinCrystal p σ d H) (x : H) :
    Ω ⊗[R] H →ₗ[R] Ω :=
  (TensorProduct.rid R Ω).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : Ω →ₗ[R] Ω) (G.pairing x))

/-- Evaluation of `pairOmega` on a pure tensor `α ⊗ₜ y`. -/
@[simp]
theorem pairOmega_tmul (G : GaussManinCrystal p σ d H) (x y : H) (α : Ω) :
    G.pairOmega x (α ⊗ₜ[R] y) = G.pairing x y • α := by
  unfold pairOmega
  simp [TensorProduct.rid_tmul]

/-- The intrinsic `R`-linear **Kodaira–Spencer map** `KS : ω ⊗[R] ω →ₗ[R] Ω¹`, sending
`w₁ ⊗ w₂ ↦ ⟨w₁, ∇ w₂⟩`. `R`-linearity in the second variable follows from isotropy of `ω`. -/
noncomputable def kodairaSpencer (G : GaussManinCrystal p σ d H) :
    G.crystal.hodge ⊗[R] G.crystal.hodge →ₗ[R] Ω :=
  TensorProduct.lift
    { toFun := fun w₁ =>
        { toFun := fun w₂ => G.pairOmega w₁.1 (G.connection w₂.1)
          map_add' := fun w₂ w₂' => by
            simp [Submodule.coe_add]
          map_smul' := fun r w₂ => by
            change G.pairOmega w₁.1 (G.connection (r • w₂.1)) =
              r • G.pairOmega w₁.1 (G.connection w₂.1)
            rw [G.connection.leibniz, map_add, G.pairOmega_tmul,
              G.pairing_eq_zero_of_mem_hodge w₁.2 w₂.2, zero_smul, zero_add, map_smul] }
      map_add' := fun w₁ w₁' => by
        ext w₂
        change G.pairOmega (w₁.1 + w₁'.1) (G.connection w₂.1) =
          G.pairOmega w₁.1 (G.connection w₂.1) + G.pairOmega w₁'.1 (G.connection w₂.1)
        induction (G.connection w₂.1) using TensorProduct.inductionOn with
        | tmul α y => simp [add_smul]
        | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]; abel
      map_smul' := fun r w₁ => by
        ext w₂
        change G.pairOmega (r • w₁.1) (G.connection w₂.1) =
          r • G.pairOmega w₁.1 (G.connection w₂.1)
        induction (G.connection w₂.1) using TensorProduct.inductionOn with
        | tmul α y => simp [smul_smul]
        | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂] }

/-- Evaluation of `kodairaSpencer` on pure tensors `w₁ ⊗ₜ w₂`. -/
@[simp]
theorem kodairaSpencer_tmul (G : GaussManinCrystal p σ d H)
    (w₁ w₂ : G.crystal.hodge) :
    G.kodairaSpencer (w₁ ⊗ₜ[R] w₂) = G.pairOmega w₁.1 (G.connection w₂.1) := by
  unfold kodairaSpencer
  simp

/-- Predicate asserting that the Kodaira–Spencer map `ω ⊗[R] ω → Ω¹` is an isomorphism. -/
def IsKodairaSpencerIso (G : GaussManinCrystal p σ d H) : Prop :=
  Function.Bijective G.kodairaSpencer

/-- Defining characterization of `IsKodairaSpencerIso`. -/
theorem isKodairaSpencerIso_def (G : GaussManinCrystal p σ d H) :
    G.IsKodairaSpencerIso = Function.Bijective G.kodairaSpencer := by
  unfold IsKodairaSpencerIso
  rfl

/-- The Kodaira–Spencer linear equivalence `ω ⊗[R] ω ≃ₗ[R] Ω¹` when `IsKodairaSpencerIso`. -/
noncomputable def kodairaSpencerEquiv (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) :
    G.crystal.hodge ⊗[R] G.crystal.hodge ≃ₗ[R] Ω :=
  LinearEquiv.ofBijective G.kodairaSpencer hKS

/-- Forward application of `kodairaSpencerEquiv`. -/
@[simp]
theorem kodairaSpencerEquiv_apply (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) (t : G.crystal.hodge ⊗[R] G.crystal.hodge) :
    G.kodairaSpencerEquiv hKS t = G.kodairaSpencer t := by
  unfold kodairaSpencerEquiv
  rfl

/-- The canonical generator `ω₀` of the Hodge line `G.crystal.hodge`. -/
noncomputable def hodgeGen (G : GaussManinCrystal p σ d H) : G.crystal.hodge :=
  ⟨G.crystal.basis 0, G.crystal.basis_zero_mem_hodge⟩

/-- Coercion of `hodgeGen` to `H` is `basis 0`. -/
@[simp]
theorem coe_hodgeGen (G : GaussManinCrystal p σ d H) :
    (G.hodgeGen : H) = G.crystal.basis 0 := by
  unfold hodgeGen
  rfl

/-- The Kodaira–Spencer image `KS(ω₀ ⊗ ω₀) ∈ Ω¹`. -/
noncomputable def ksBasisElem (G : GaussManinCrystal p σ d H) : Ω :=
  G.kodairaSpencer (G.hodgeGen ⊗ₜ[R] G.hodgeGen)

/-- Defining formula for `ksBasisElem`. -/
theorem ksBasisElem_def (G : GaussManinCrystal p σ d H) :
    G.ksBasisElem = G.kodairaSpencer (G.hodgeGen ⊗ₜ[R] G.hodgeGen) := by
  unfold ksBasisElem
  rfl

/-- The Hodge line `ω` is free of rank 1 with basis `hodgeGen`. -/
noncomputable def hodgeEquiv (G : GaussManinCrystal p σ d H) :
    R ≃ₗ[R] G.crystal.hodge :=
  LinearEquiv.ofBijective
    { toFun := fun r => r • G.hodgeGen
      map_add' := fun r s => add_smul r s G.hodgeGen
      map_smul' := fun r s => by simp [smul_smul] }
    ⟨by
      intro r₁ r₂ h
      have h' : r₁ • G.crystal.basis 0 = r₂ • G.crystal.basis 0 := congr_arg Subtype.val h
      have h0 := congr_arg (fun v => G.crystal.basis.repr v 0) h'
      simpa [Module.Basis.repr_self] using h0,
     by
      rintro ⟨w, hw⟩
      rw [G.crystal.hodge_eq_span, Submodule.mem_span_singleton] at hw
      obtain ⟨r, rfl⟩ := hw
      exact ⟨r, Subtype.ext rfl⟩⟩

/-- Forward application of `hodgeEquiv`. -/
@[simp]
theorem hodgeEquiv_apply (G : GaussManinCrystal p σ d H) (r : R) :
    G.hodgeEquiv r = r • G.hodgeGen := by
  unfold hodgeEquiv
  rfl

/-- Criterion for `IsKodairaSpencerIso`: `KS` is an isomorphism iff `r ↦ r • KS(ω₀ ⊗ ω₀)` is
bijective `R → Ω¹`. -/
theorem isKodairaSpencerIso_iff_bijective_smul (G : GaussManinCrystal p σ d H) :
    G.IsKodairaSpencerIso ↔ Function.Bijective (fun r : R => r • G.ksBasisElem) := by
  have heq : (fun r : R => r • G.ksBasisElem) =
      G.kodairaSpencer ∘ (TensorProduct.congr G.hodgeEquiv G.hodgeEquiv ∘
        (TensorProduct.lid R R).symm) := by
    funext r
    simp only [Function.comp_apply, TensorProduct.lid_symm_apply, TensorProduct.congr_tmul,
      hodgeEquiv_apply, one_smul, TensorProduct.tmul_smul, map_smul, ksBasisElem_def]
  rw [isKodairaSpencerIso_def, heq]
  have hbij : Function.Bijective
      (TensorProduct.congr G.hodgeEquiv G.hodgeEquiv ∘ (TensorProduct.lid R R).symm) :=
    (TensorProduct.congr G.hodgeEquiv G.hodgeEquiv).bijective.comp
      (TensorProduct.lid R R).symm.bijective
  exact (Function.Bijective.of_comp_iff G.kodairaSpencer hbij).symm

/-- The dual coordinate `R`-linear functional `Ω¹ →ₗ[R] R` sending `KS(ω₀ ⊗ ω₀) ↦ 1`. -/
noncomputable def ksDualFunctional (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) : Ω →ₗ[R] R :=
  ((TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.congr G.hodgeEquiv.symm G.hodgeEquiv.symm).toLinearMap).comp
    (G.kodairaSpencerEquiv hKS).symm.toLinearMap

/-- `ksDualFunctional` sends `KS(ω₀ ⊗ ω₀)` to `1`. -/
@[simp]
theorem ksDualFunctional_ksBasisElem (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) :
    G.ksDualFunctional hKS G.ksBasisElem = 1 := by
  unfold ksDualFunctional
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ksBasisElem_def]
  have hsymm : (G.kodairaSpencerEquiv hKS).symm
      (G.kodairaSpencer (G.hodgeGen ⊗ₜ[R] G.hodgeGen)) = G.hodgeGen ⊗ₜ[R] G.hodgeGen :=
    (G.kodairaSpencerEquiv hKS).symm_apply_apply _
  rw [hsymm, TensorProduct.congr_tmul]
  have h1 : G.hodgeEquiv.symm G.hodgeGen = 1 := by
    apply G.hodgeEquiv.injective
    simp
  rw [h1, TensorProduct.lid_tmul, one_smul]

/-- Every `α ∈ Ω¹` expands as `(ksDualFunctional α) • KS(ω₀ ⊗ ω₀)`. -/
theorem ksDualFunctional_smul_ksBasisElem (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) (α : Ω) :
    G.ksDualFunctional hKS α • G.ksBasisElem = α := by
  have hbij := (G.isKodairaSpencerIso_iff_bijective_smul).mp hKS
  obtain ⟨r, rfl⟩ := hbij.2 α
  rw [map_smul, smul_eq_mul, G.ksDualFunctional_ksBasisElem, mul_one]

/-- The Kodaira–Spencer inverse sends `α ∈ Ω¹` to `(ksDualFunctional α) • (ω₀ ⊗ ω₀)`. -/
theorem kodairaSpencerEquiv_symm_apply (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) (α : Ω) :
    (G.kodairaSpencerEquiv hKS).symm α =
      G.ksDualFunctional hKS α • (G.hodgeGen ⊗ₜ[R] G.hodgeGen) := by
  apply (G.kodairaSpencerEquiv hKS).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, kodairaSpencerEquiv_apply, ← ksBasisElem_def,
    G.ksDualFunctional_smul_ksBasisElem hKS α]

/-- The Kodaira–Spencer derivation `∂_KS : Derivation R₀ R R`, defined by
`d r = ∂_KS(r) • KS(ω₀ ⊗ ω₀)`. At the Tate cusp, `∂_KS = q d/dq`. -/
noncomputable def ksDerivation (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) : Derivation R₀ R R :=
  (G.ksDualFunctional hKS).compDer d

/-- Evaluation of `ksDerivation`. -/
@[simp]
theorem ksDerivation_apply (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) (r : R) :
    G.ksDerivation hKS r = G.ksDualFunctional hKS (d r) := by
  unfold ksDerivation
  rfl

section UnitRootConnectionCoeff

variable [IsAdicComplete (Ideal.span {p}) R]

/-- The unit-root connection 1-form coefficient `γ_unit ∈ R`, characterized by
`(id ⊗ π_unit)(∇ ω₀) = γ_unit • (KS(ω₀ ⊗ ω₀) ⊗ ω₀)`. -/
noncomputable def unitRootConnectionCoeff (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) : R :=
  TensorProduct.lid R R
    (TensorProduct.map (G.ksDualFunctional hKS)
      (G.hodgeEquiv.symm.toLinearMap.comp G.crystal.unitRootProjection)
      (G.connection (G.crystal.basis 0)))

/-- Exact characterization of `(id ⊗ π_unit)(∇ ω₀)` in terms of `unitRootConnectionCoeff`. -/
theorem tensorMap_unitRootProjection_connection_basis_zero
    (G : GaussManinCrystal p σ d H) (hKS : G.IsKodairaSpencerIso) :
    TensorProduct.map (LinearMap.id : Ω →ₗ[R] Ω) G.crystal.unitRootProjection
        (G.connection (G.crystal.basis 0)) =
      G.unitRootConnectionCoeff hKS • (G.ksBasisElem ⊗ₜ[R] G.hodgeGen) := by
  let e : Ω ⊗[R] G.crystal.hodge →ₗ[R] R :=
    (TensorProduct.lid R R).toLinearMap.comp
      (TensorProduct.map (G.ksDualFunctional hKS) G.hodgeEquiv.symm.toLinearMap)
  have he : ∀ t : Ω ⊗[R] G.crystal.hodge,
      t = e t • (G.ksBasisElem ⊗ₜ[R] G.hodgeGen) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ ih₁ ih₂ =>
      conv_lhs => rw [ih₁, ih₂]
      rw [map_add, add_smul]
    | tmul α w =>
      obtain ⟨r, rfl⟩ := G.hodgeEquiv.surjective w
      have hα := (G.ksDualFunctional_smul_ksBasisElem hKS α).symm
      have heval : e (α ⊗ₜ[R] G.hodgeEquiv r) = G.ksDualFunctional hKS α * r := by
        dsimp only [e]
        rw [LinearMap.comp_apply, TensorProduct.map_tmul]
        change TensorProduct.lid R R
          (G.ksDualFunctional hKS α ⊗ₜ[R] G.hodgeEquiv.symm (G.hodgeEquiv r)) = _
        rw [LinearEquiv.symm_apply_apply, TensorProduct.lid_tmul, smul_eq_mul]
      rw [heval, hodgeEquiv_apply, TensorProduct.tmul_smul, mul_comm, ← smul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← hα, ← TensorProduct.smul_tmul']
  have hcomp : e (TensorProduct.map LinearMap.id G.crystal.unitRootProjection
      (G.connection (G.crystal.basis 0))) = G.unitRootConnectionCoeff hKS := by
    unfold unitRootConnectionCoeff
    dsimp only [e]
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (f := TensorProduct.map _ _),
      ← TensorProduct.map_comp, LinearMap.comp_id]
    rfl
  rw [← hcomp]
  exact he _

end UnitRootConnectionCoeff

end KodairaSpencer

/-! ### Induced Gauss–Manin Connection on `Sym[R]^k H` -/

section SymmetricPowerConnection

variable {R₀ : Type u₀} {R : Type} {Ω : Type w}
variable [CommRing R₀] [CommRing R] [Algebra R₀ R]
variable [AddCommGroup Ω] [Module R₀ Ω] [Module R Ω] [IsScalarTower R₀ R Ω]
variable {p : R} {σ : R →+* R} {d : Derivation R₀ R Ω}
variable {H : Type v} [AddCommGroup H] [Module R₀ H] [Module R H] [IsScalarTower R₀ R H]

private noncomputable def symCountBasis (G : GaussManinCrystal p σ d H)
    (k : ℕ) (s : Sym (Fin 2) k) : Sym[R]^k H :=
  G.crystal.basis.symmetricPower k s

/-- Helper: value of `∇^{Sym^k}` on a basis element `b_sym(s)` of `Sym[R]^k H` indexed by
`s : Sym (Fin 2) k`. If `s` has `a` copies of `0` and `c` copies of `1`, then
`∇(b₀^a b₁^c) = a · (∇ b₀ ⊙ b₀^(a-1) b₁^c) + c · (∇ b₁ ⊙ b₀^a b₁^(c-1))`. -/
private noncomputable def connectionSymBasisVal (G : GaussManinCrystal p σ d H) :
    (k : ℕ) → Sym (Fin 2) k → Ω ⊗[R] Sym[R]^k H
  | 0, _ => 0
  | k + 1, s =>
    let a : ℕ := s.1.count 0
    let c : ℕ := s.1.count 1
    let term0 : Ω ⊗[R] Sym[R]^(k + 1) H :=
      if h0 : (0 : Fin 2) ∈ s then
        (a : R) • tensorConsMul Ω k (G.connection (G.crystal.basis 0))
          (G.crystal.basis.symmetricPower k (s.erase 0 h0))
      else 0
    let term1 : Ω ⊗[R] Sym[R]^(k + 1) H :=
      if h1 : (1 : Fin 2) ∈ s then
        (c : R) • tensorConsMul Ω k (G.connection (G.crystal.basis 1))
          (G.crystal.basis.symmetricPower k (s.erase 1 h1))
      else 0
    term0 + term1

private theorem sym_fill_zero_mem (k : ℕ) : (0 : Fin 2) ∈ Sym.replicate (k + 1) (0 : Fin 2) := by
  simp [Sym.mem_replicate]

private theorem sym_fill_one_notMem (k : ℕ) :
    (1 : Fin 2) ∉ Sym.replicate (k + 1) (0 : Fin 2) := by
  simp [Sym.mem_replicate]

private theorem sym_replicate_erase (k : ℕ) :
    (Sym.replicate (k + 1) (0 : Fin 2)).erase 0 (sym_fill_zero_mem k) =
      Sym.replicate k (0 : Fin 2) := by
  apply Subtype.ext
  change (Multiset.replicate (k + 1) (0 : Fin 2)).erase 0 =
    Multiset.replicate k (0 : Fin 2)
  rw [Multiset.replicate_succ, Multiset.erase_cons_head]

private theorem sym_replicate_count_zero (k : ℕ) :
    (Sym.replicate (k + 1) (0 : Fin 2)).1.count 0 = k + 1 := by
  change Multiset.count (0 : Fin 2) (Multiset.replicate (k + 1) (0 : Fin 2)) = k + 1
  simp

private theorem symmetricPower_basis_replicate_zero (G : GaussManinCrystal p σ d H) (k : ℕ) :
    G.crystal.basis.symmetricPower k (Sym.replicate k (0 : Fin 2)) =
      symPowVec (R := R) k (G.crystal.basis 0) := by
  rw [Module.Basis.symmetricPower_apply, symPowVec_def]
  have hrep : Sym.replicate k (0 : Fin 2) = Sym.ofFn (fun _ : Fin k => (0 : Fin 2)) := by
    apply Sym.coe_injective
    rw [Sym.coe_replicate, Sym.coe_ofFn, List.ofFn_const]
    rfl
  rw [hrep, SymmetricPower.tprodOfSym_ofFn]

/-- The induced Gauss–Manin connection `∇^{Sym^k}` on `Sym[R]^k H`. -/
noncomputable def connectionSym (G : GaussManinCrystal p σ d H) (k : ℕ) :
    Connection d (Sym[R]^k H) where
  toLinearMap :=
    { toFun := fun x =>
        ∑ s ∈ ((G.crystal.basis.symmetricPower k).repr x).support,
          (d ((G.crystal.basis.symmetricPower k).repr x s) ⊗ₜ[R]
              G.crystal.basis.symmetricPower k s +
            ((G.crystal.basis.symmetricPower k).repr x s) •
              G.connectionSymBasisVal k s)
      map_add' := fun x y => by
        let b := G.crystal.basis.symmetricPower k
        let S : Finset (Sym (Fin 2) k) := (b.repr x).support ∪ (b.repr y).support
        have hzero : ∀ (z : Sym[R]^k H) (s : Sym (Fin 2) k), s ∉ (b.repr z).support →
            d (b.repr z s) ⊗ₜ[R] b s + (b.repr z s) • G.connectionSymBasisVal k s = 0 := by
          intro z s hs
          have hz : b.repr z s = 0 := Finsupp.notMem_support_iff.mp hs
          simp [hz]
        have hx : ∑ s ∈ (b.repr x).support,
              (d (b.repr x s) ⊗ₜ[R] b s + (b.repr x s) • G.connectionSymBasisVal k s) =
            ∑ s ∈ S,
              (d (b.repr x s) ⊗ₜ[R] b s + (b.repr x s) • G.connectionSymBasisVal k s) :=
          Finset.sum_subset Finset.subset_union_left (fun s _ hs => hzero x s hs)
        have hy : ∑ s ∈ (b.repr y).support,
              (d (b.repr y s) ⊗ₜ[R] b s + (b.repr y s) • G.connectionSymBasisVal k s) =
            ∑ s ∈ S,
              (d (b.repr y s) ⊗ₜ[R] b s + (b.repr y s) • G.connectionSymBasisVal k s) :=
          Finset.sum_subset Finset.subset_union_right (fun s _ hs => hzero y s hs)
        have hxy : ∑ s ∈ (b.repr (x + y)).support,
              (d (b.repr (x + y) s) ⊗ₜ[R] b s +
                (b.repr (x + y) s) • G.connectionSymBasisVal k s) =
            ∑ s ∈ S,
              (d (b.repr (x + y) s) ⊗ₜ[R] b s +
                (b.repr (x + y) s) • G.connectionSymBasisVal k s) := by
          apply Finset.sum_subset
          · intro s hs
            rw [map_add] at hs
            exact Finsupp.support_add hs
          · intro s _ hs
            exact hzero (x + y) s hs
        change ∑ s ∈ (b.repr (x + y)).support, _ =
          (∑ s ∈ (b.repr x).support, _) + (∑ s ∈ (b.repr y).support, _)
        rw [hx, hy, hxy, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [map_add, Finsupp.add_apply, TensorProduct.add_tmul, add_smul]
        abel
      map_smul' := fun c x => by
        let b := G.crystal.basis.symmetricPower k
        let S : Finset (Sym (Fin 2) k) := (b.repr x).support
        have hcx_smul : c • x = (algebraMap R₀ R c) • x := (algebraMap_smul R c x).symm
        have hcx : ∑ s ∈ (b.repr (c • x)).support,
              (d (b.repr (c • x) s) ⊗ₜ[R] b s +
                (b.repr (c • x) s) • G.connectionSymBasisVal k s) =
            ∑ s ∈ S,
              (d (b.repr (c • x) s) ⊗ₜ[R] b s +
                (b.repr (c • x) s) • G.connectionSymBasisVal k s) := by
          apply Finset.sum_subset
          · intro s hs
            rw [hcx_smul, map_smul] at hs
            exact Finsupp.support_smul hs
          · intro s _ hs
            have hz : b.repr (c • x) s = 0 := Finsupp.notMem_support_iff.mp hs
            rw [hz]
            simp
        change ∑ s ∈ (b.repr (c • x)).support, _ =
          c • ∑ s ∈ (b.repr x).support, _
        rw [hcx, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hsmul : b.repr (c • x) s = c • b.repr x s := by
          rw [hcx_smul, map_smul, Finsupp.smul_apply, algebraMap_smul]
        rw [hsmul, d.map_smul, smul_add, ← TensorProduct.smul_tmul', smul_assoc] }
  leibniz := fun r x => by
    let b := G.crystal.basis.symmetricPower k
    let S : Finset (Sym (Fin 2) k) := (b.repr x).support
    have hrx : ∑ s ∈ (b.repr (r • x)).support,
          (d (b.repr (r • x) s) ⊗ₜ[R] b s +
            (b.repr (r • x) s) • G.connectionSymBasisVal k s) =
        ∑ s ∈ S,
          (d (b.repr (r • x) s) ⊗ₜ[R] b s +
            (b.repr (r • x) s) • G.connectionSymBasisVal k s) := by
      apply Finset.sum_subset
      · intro s hs
        rw [map_smul] at hs
        exact Finsupp.support_smul hs
      · intro s _ hs
        have hz : b.repr (r • x) s = 0 := Finsupp.notMem_support_iff.mp hs
        rw [hz]
        simp
    have hxsum : x = ∑ s ∈ S, (b.repr x s) • b s := by
      conv_lhs => rw [← b.sum_repr x]
      exact (Finset.sum_subset (Finset.subset_univ S) fun s _ hs => by
        rw [Finsupp.notMem_support_iff.mp hs, zero_smul]).symm
    change ∑ s ∈ (b.repr (r • x)).support, _ =
      d r ⊗ₜ[R] x + r • ∑ s ∈ S, _
    rw [hrx, Finset.smul_sum]
    conv_rhs => lhs; rw [hxsum, TensorProduct.tmul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsmul : b.repr (r • x) s = r * b.repr x s := by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hsmul, d.leibniz, TensorProduct.add_tmul, smul_add, smul_smul,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
    abel

/-- Action of `∇^{Sym^k}` on the pure Hodge power `ω₀^{\odot k}`. -/
theorem connectionSym_hodgePow (G : GaussManinCrystal p σ d H) (k : ℕ) :
    G.connectionSym k (symPowVec (R := R) k (G.crystal.basis 0)) =
      match (motive := ∀ n : ℕ, Ω ⊗[R] Sym[R]^n H) k with
      | 0 => 0
      | m + 1 =>
        ((m + 1 : ℕ) : R) •
          tensorConsMul Ω m (G.connection (G.crystal.basis 0))
            (symPowVec (R := R) m (G.crystal.basis 0)) := by
  have hrep : symPowVec (R := R) k (G.crystal.basis 0) =
      G.crystal.basis.symmetricPower k (Sym.replicate k (0 : Fin 2)) :=
    (G.symmetricPower_basis_replicate_zero k).symm
  rw [hrep]
  have hrepr : (G.crystal.basis.symmetricPower k).repr
      (G.crystal.basis.symmetricPower k (Sym.replicate k (0 : Fin 2))) =
      Finsupp.single (Sym.replicate k (0 : Fin 2)) (1 : R) :=
    (G.crystal.basis.symmetricPower k).repr_self _
  change ∑ s ∈ ((G.crystal.basis.symmetricPower k).repr _).support, _ = _
  rw [hrepr]
  by_cases h10 : (1 : R) = 0
  · have : Subsingleton R := subsingleton_of_zero_eq_one h10.symm
    have hsub : Subsingleton (Ω ⊗[R] Sym[R]^k H) := Module.subsingleton R _
    exact Subsingleton.elim _ _
  · have hsupp : (Finsupp.single (Sym.replicate k (0 : Fin 2)) (1 : R)).support =
        {Sym.replicate k (0 : Fin 2)} := by
      ext s
      simp [h10]
    rw [hsupp, Finset.sum_singleton, Finsupp.single_eq_same,
      d.map_one_eq_zero, TensorProduct.zero_tmul, zero_add, one_smul]
    cases k with
    | zero =>
      simp [connectionSymBasisVal]
    | succ m =>
      simp only [connectionSymBasisVal, sym_fill_zero_mem, sym_fill_one_notMem, ↓reduceDIte,
        add_zero, sym_replicate_count_zero, sym_replicate_erase,
        G.symmetricPower_basis_replicate_zero]

/-! ### Graded Modular Space and Diamond Operator -/

/-- The graded `R`-module `V = ⨁ k : ℕ, Sym[R]^k ω` of modular forms of all weights. -/
abbrev GradedModularSpace (G : GaussManinCrystal p σ d H) : Type v :=
  DirectSum ℕ (fun k : ℕ => Sym[R]^k G.crystal.hodge)

/-- **Diamond operator** `⟨a⟩` on `V = ⨁ k, Sym[R]^k ω`, acting by `a^k` on weight `k`. -/
noncomputable def diamondOp (G : GaussManinCrystal p σ d H) (a : R) :
    G.GradedModularSpace →ₗ[R] G.GradedModularSpace :=
  DirectSum.toModule R ℕ G.GradedModularSpace
    (fun k => (a ^ k) • DirectSum.lof R ℕ (fun n => Sym[R]^n G.crystal.hodge) k)

/-- On weight-`k` forms, `diamondOp a` multiplies by `a ^ k`. -/
@[simp]
theorem diamondOp_of (G : GaussManinCrystal p σ d H) (a : R) (k : ℕ)
    (x : Sym[R]^k G.crystal.hodge) :
    G.diamondOp a (DirectSum.of (fun n => Sym[R]^n G.crystal.hodge) k x) =
      a ^ k • DirectSum.of (fun n => Sym[R]^n G.crystal.hodge) k x := by
  unfold diamondOp
  change DirectSum.toModule R ℕ G.GradedModularSpace
      (fun n => (a ^ n) • DirectSum.lof R ℕ (fun m => Sym[R]^m G.crystal.hodge) n)
      (DirectSum.lof R ℕ (fun m => Sym[R]^m G.crystal.hodge) k x) = _
  rw [DirectSum.toModule_lof]
  rfl

/-! ### Katz's Geometric `θ`-Operator on `Sym[R]^k ω` and Graded Ring `V` -/

section KatzOperator

variable [IsAdicComplete (Ideal.span {p}) R]

/-- **Katz's geometric `θ`-operator** in weight `k`:
`Sym^k ω ↪ Sym^k H →[∇^{Sym^k}] Ω¹ ⊗ Sym^k H →[id ⊗ Sym^k(π_unit)] Ω¹ ⊗ Sym^k ω
  →[KS⁻¹ ⊗ id] (ω ⊗ ω) ⊗ Sym^k ω →[symMulTwo] Sym^(k + 2) ω`. -/
noncomputable def katzThetaWeight (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) (k : ℕ) :
    Sym[R]^k G.crystal.hodge →ₗ[R₀] Sym[R]^(k + 2) G.crystal.hodge :=
  (((symMulTwo (R := R) (M := G.crystal.hodge) k).comp
    ((TensorProduct.map (G.kodairaSpencerEquiv hKS).symm.toLinearMap
        (LinearMap.id : Sym[R]^k G.crystal.hodge →ₗ[R] Sym[R]^k G.crystal.hodge)).comp
      (TensorProduct.map (LinearMap.id : Ω →ₗ[R] Ω)
        (SymmetricPower.map (ι := Fin k) G.crystal.unitRootProjection)))).restrictScalars R₀).comp
    ((G.connectionSym k).toLinearMap.comp
      ((SymmetricPower.map (ι := Fin k) G.crystal.hodge.subtype).restrictScalars R₀))

/-- Defining factorization of `katzThetaWeight`. -/
theorem katzThetaWeight_def (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) (k : ℕ) (x : Sym[R]^k G.crystal.hodge) :
    G.katzThetaWeight hKS k x =
      symMulTwo k
        (TensorProduct.map (G.kodairaSpencerEquiv hKS).symm.toLinearMap LinearMap.id
          (TensorProduct.map LinearMap.id
            (SymmetricPower.map (ι := Fin k) G.crystal.unitRootProjection)
            (G.connectionSym k (SymmetricPower.map (ι := Fin k) G.crystal.hodge.subtype x)))) := by
  unfold katzThetaWeight
  rfl

/-- **Explicit Trivialization Formula for Katz's `θ`-Operator**:
`θ_k(f · ω₀^{\odot k}) = (∂_KS(f) + k · γ_unit · f) · ω₀^{\odot (k + 2)}`. -/
theorem katzThetaWeight_smul_hodgePow (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) (k : ℕ) (f : R) :
    G.katzThetaWeight hKS k (f • symPowVec (R := R) k G.hodgeGen) =
      (G.ksDerivation hKS f + (k : R) * G.unitRootConnectionCoeff hKS * f) •
        symPowVec (R := R) (k + 2) G.hodgeGen := by
  have hproj0 : G.crystal.unitRootProjection (G.crystal.basis 0) = G.hodgeGen := by
    rw [G.crystal.unitRootProjection_apply_of_mem G.crystal.basis_zero_mem_hodge]
    rfl
  rw [katzThetaWeight_def, map_smul, symmetricPower_map_symPowVec, Submodule.coe_subtype,
    coe_hodgeGen, (G.connectionSym k).leibniz, map_add, map_add, map_add]
  have hterm1 : symMulTwo k
      (TensorProduct.map (G.kodairaSpencerEquiv hKS).symm.toLinearMap LinearMap.id
        (TensorProduct.map LinearMap.id
          (SymmetricPower.map (ι := Fin k) G.crystal.unitRootProjection)
          (d f ⊗ₜ[R] symPowVec (R := R) k (G.crystal.basis 0)))) =
      G.ksDerivation hKS f • symPowVec (R := R) (k + 2) G.hodgeGen := by
    rw [TensorProduct.map_tmul, LinearMap.id_apply, symmetricPower_map_symPowVec, hproj0,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
      G.kodairaSpencerEquiv_symm_apply hKS (d f), ← TensorProduct.smul_tmul',
      map_smul, symMulTwo_tmul_symPowVec, ksDerivation_apply]
  have hterm2 : symMulTwo k
      (TensorProduct.map (G.kodairaSpencerEquiv hKS).symm.toLinearMap LinearMap.id
        (TensorProduct.map LinearMap.id
          (SymmetricPower.map (ι := Fin k) G.crystal.unitRootProjection)
          (f • G.connectionSym k (symPowVec (R := R) k (G.crystal.basis 0))))) =
      ((k : R) * G.unitRootConnectionCoeff hKS * f) •
        symPowVec (R := R) (k + 2) G.hodgeGen := by
    rw [map_smul, map_smul, map_smul, G.connectionSym_hodgePow k]
    cases k with
    | zero =>
      simp
    | succ m =>
      rw [map_smul, map_smul, map_smul,
        tensorMap_symmetricPower_tensorConsMul G.crystal.unitRootProjection m,
        G.tensorMap_unitRootProjection_connection_basis_zero hKS,
        symmetricPower_map_symPowVec, hproj0,
        map_smul, LinearMap.smul_apply, tensorConsMul_tmul, consMul_symPowVec,
        map_smul, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearEquiv.coe_toLinearMap, G.kodairaSpencerEquiv_symm_apply hKS G.ksBasisElem,
        G.ksDualFunctional_ksBasisElem, one_smul, symMulTwo_tmul_symPowVec,
        smul_smul, smul_smul]
      congr 1
      ring
  rw [hterm1, hterm2, ← add_smul]

/-- **Katz's assembled `θ`-operator** on `V = ⨁ k, Sym[R]^k ω`, shifting weight `k ↦ k + 2`. -/
noncomputable def katzTheta (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) :
    G.GradedModularSpace →+ G.GradedModularSpace :=
  DirectSum.toAddMonoid
    (fun k => (DirectSum.of (fun n => Sym[R]^n G.crystal.hodge) (k + 2)).comp
      (G.katzThetaWeight hKS k).toAddMonoidHom)

/-- `katzTheta` shifts weight-`k` elements into weight `k + 2`. -/
@[simp]
theorem katzTheta_of (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) (k : ℕ) (x : Sym[R]^k G.crystal.hodge) :
    G.katzTheta hKS (DirectSum.of (fun n => Sym[R]^n G.crystal.hodge) k x) =
      DirectSum.of (fun n => Sym[R]^n G.crystal.hodge) (k + 2) (G.katzThetaWeight hKS k x) := by
  unfold katzTheta
  simp

/-- `katzTheta` commutes with `R₀`-scalar multiplication (via `algebraMap R₀ R`). -/
theorem katzTheta_smul_base (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) (c : R₀) (x : G.GradedModularSpace) :
    G.katzTheta hKS ((algebraMap R₀ R c) • x) = (algebraMap R₀ R c) • G.katzTheta hKS x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]
  | of k v =>
    have hsmul : (algebraMap R₀ R c) • DirectSum.of (fun n => Sym[R]^n G.crystal.hodge) k v =
        DirectSum.of (fun n => Sym[R]^n G.crystal.hodge) k ((algebraMap R₀ R c) • v) := by
      exact ((DirectSum.lof R ℕ (fun n => Sym[R]^n G.crystal.hodge) k).map_smul
        (algebraMap R₀ R c) v).symm
    have hsmul2 : (algebraMap R₀ R c) • DirectSum.of (fun n => Sym[R]^n G.crystal.hodge) (k + 2)
          (G.katzThetaWeight hKS k v) =
        DirectSum.of (fun n => Sym[R]^n G.crystal.hodge) (k + 2)
          ((algebraMap R₀ R c) • G.katzThetaWeight hKS k v) := by
      exact ((DirectSum.lof R ℕ (fun n => Sym[R]^n G.crystal.hodge) (k + 2)).map_smul
        (algebraMap R₀ R c) (G.katzThetaWeight hKS k v)).symm
    have hwt : G.katzThetaWeight hKS k ((algebraMap R₀ R c) • v) =
        (algebraMap R₀ R c) • G.katzThetaWeight hKS k v := by
      have h1 : (algebraMap R₀ R c) • v = c • v := algebraMap_smul R c v
      have h2 : (algebraMap R₀ R c) • G.katzThetaWeight hKS k v =
          c • G.katzThetaWeight hKS k v := algebraMap_smul R c _
      rw [h1, h2, map_smul]
    rw [hsmul, G.katzTheta_of, hwt, ← hsmul2, G.katzTheta_of]

/-- **Diamond twist commutation relation**: for `a ∈ R₀`, `⟨a⟩ (θ x) = a² • θ (⟨a⟩ x)` on `V`. -/
theorem diamondOp_katzTheta (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) (a : R₀) (x : G.GradedModularSpace) :
    G.diamondOp (algebraMap R₀ R a) (G.katzTheta hKS x) =
      (algebraMap R₀ R a) ^ 2 • G.katzTheta hKS (G.diamondOp (algebraMap R₀ R a) x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂, smul_add]
  | of k v =>
    rw [G.katzTheta_of, G.diamondOp_of, G.diamondOp_of, ← map_pow (algebraMap R₀ R) a k,
      G.katzTheta_smul_base hKS (a ^ k), map_pow, G.katzTheta_of, smul_smul,
      ← pow_add, add_comm 2 k]

/-- **Eigenform weight shift**: if `x ∈ V` is a weight-`k` diamond eigenform
(`⟨a⟩ x = a^k • x`), then `θ x` is a weight-`(k + 2)` diamond eigenform. -/
theorem diamondOp_katzTheta_of_eigenform (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) {a : R₀} {k : ℕ} {x : G.GradedModularSpace}
    (hx : G.diamondOp (algebraMap R₀ R a) x = (algebraMap R₀ R a) ^ k • x) :
    G.diamondOp (algebraMap R₀ R a) (G.katzTheta hKS x) =
      (algebraMap R₀ R a) ^ (k + 2) • G.katzTheta hKS x := by
  rw [G.diamondOp_katzTheta, hx, ← map_pow (algebraMap R₀ R) a k,
    G.katzTheta_smul_base hKS (a ^ k), map_pow, smul_smul, ← pow_add, add_comm 2 k]

/-- **Leibniz rule for `katzThetaWeight`** on trivialized modular forms of weights `k₁` and `k₂`. -/
theorem katzThetaWeight_mul_hodgePow (G : GaussManinCrystal p σ d H)
    (hKS : G.IsKodairaSpencerIso) (k₁ k₂ : ℕ) (f g : R) :
    G.katzThetaWeight hKS (k₁ + k₂) ((f * g) • symPowVec (R := R) (k₁ + k₂) G.hodgeGen) =
      ((G.ksDerivation hKS f + (k₁ : R) * G.unitRootConnectionCoeff hKS * f) * g +
        f * (G.ksDerivation hKS g + (k₂ : R) * G.unitRootConnectionCoeff hKS * g)) •
        symPowVec (R := R) (k₁ + k₂ + 2) G.hodgeGen := by
  rw [G.katzThetaWeight_smul_hodgePow hKS (k₁ + k₂) (f * g),
    (G.ksDerivation hKS).leibniz f g, Nat.cast_add]
  congr 1
  simp only [smul_eq_mul]
  ring

end KatzOperator

end SymmetricPowerConnection

end GaussManinCrystal

/-! ### Formal `q d/dq` Derivation and Instantiated Tate-Curve Witness -/

section TateWitness

/-- The formal differential operator `θ = q d/dq` on `R⟦X⟧`, defined as `X • d/dX`. -/
noncomputable def thetaDeriv (R : Type u) [CommRing R] : Derivation R R⟦X⟧ R⟦X⟧ :=
  (PowerSeries.X : R⟦X⟧) • (PowerSeries.derivative : Derivation R R⟦X⟧ R⟦X⟧)

/-- Defining formula for `thetaDeriv`. -/
theorem thetaDeriv_def (R : Type u) [CommRing R] :
    thetaDeriv R = (PowerSeries.X : R⟦X⟧) • (PowerSeries.derivative : Derivation R R⟦X⟧ R⟦X⟧) := by
  unfold thetaDeriv
  rfl

/-- On Fourier coefficients, `(q d/dq f).coeff n = n * f.coeff n`. -/
@[simp]
theorem coeff_thetaDeriv {R : Type u} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff n (thetaDeriv R f) = (n : R) * PowerSeries.coeff n f := by
  rw [thetaDeriv_def, smul_apply, smul_eq_mul]
  cases n with
  | zero =>
    simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- `thetaDeriv` commutes with base-change ring homomorphisms `PowerSeries.map φ`. -/
theorem map_thetaDeriv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : R⟦X⟧) :
    PowerSeries.map φ (thetaDeriv R f) = thetaDeriv S (PowerSeries.map φ f) := by
  ext n
  simp [PowerSeries.coeff_map]

/-- The Gauss–Manin–Kodaira system of the Tate curve over `ℤ_[p]⟦q⟧` with `Ω¹ = ℤ_[p]⟦q⟧ · (dq/q)`,
derivation `q d/dq` (`thetaDeriv ℤ_[p]`), canonical Tate crystal,
connection `∇(ω_can) = (dq/q) ⊗ η_can`, `∇(η_can) = 0`, and standard symplectic pairing. -/
noncomputable def tateGaussManinSystem (p : ℕ) [Fact p.Prime] :
    GaussManinCrystal
      (R₀ := ℤ_[p]) (R := ℤ_[p]⟦X⟧) (Ω := ℤ_[p]⟦X⟧)
      (PowerSeries.C (p : ℤ_[p])) (tateFrobeniusLift p)
      (thetaDeriv ℤ_[p]) (Fin 2 → ℤ_[p]⟦X⟧) where
  crystal := tateCurveCrystal p
  connection :=
    { toLinearMap :=
        { toFun := fun v =>
            thetaDeriv ℤ_[p] (v 0) ⊗ₜ[ℤ_[p]⟦X⟧]
              Pi.single 0 (1 : ℤ_[p]⟦X⟧) +
            (thetaDeriv ℤ_[p] (v 1) + v 0) ⊗ₜ[ℤ_[p]⟦X⟧]
              Pi.single 1 (1 : ℤ_[p]⟦X⟧)
          map_add' := fun x y => by
            simp only [Pi.add_apply, map_add, TensorProduct.add_tmul]
            abel
          map_smul' := fun c x => by
            simp only [Pi.smul_apply, RingHom.id_apply, smul_add]
            have h0 : thetaDeriv ℤ_[p] (c • x 0) = c • thetaDeriv ℤ_[p] (x 0) :=
              (thetaDeriv ℤ_[p]).map_smul c (x 0)
            have h1 : thetaDeriv ℤ_[p] (c • x 1) + c • x 0 =
                c • (thetaDeriv ℤ_[p] (x 1) + x 0) := by
              rw [(thetaDeriv ℤ_[p]).map_smul c (x 1), smul_add]
            rw [h0, h1, TensorProduct.smul_tmul', TensorProduct.smul_tmul'] }
      leibniz := fun r v => by
        have hv : v = v 0 • Pi.single 0 (1 : ℤ_[p]⟦X⟧) + v 1 • Pi.single 1 (1 : ℤ_[p]⟦X⟧) := by
          funext i; fin_cases i <;> simp
        have h0 : thetaDeriv ℤ_[p] ((r • v) 0) =
            thetaDeriv ℤ_[p] r * v 0 + r * thetaDeriv ℤ_[p] (v 0) := by
          change thetaDeriv ℤ_[p] (r * v 0) = _
          rw [(thetaDeriv ℤ_[p]).leibniz r (v 0)]
          simp only [smul_eq_mul]; ring
        have h1 : thetaDeriv ℤ_[p] ((r • v) 1) + (r • v) 0 =
            thetaDeriv ℤ_[p] r * v 1 + r * (thetaDeriv ℤ_[p] (v 1) + v 0) := by
          change thetaDeriv ℤ_[p] (r * v 1) + r * v 0 = _
          rw [(thetaDeriv ℤ_[p]).leibniz r (v 1)]
          simp only [smul_eq_mul]; ring
        change thetaDeriv ℤ_[p] ((r • v) 0) ⊗ₜ[ℤ_[p]⟦X⟧] Pi.single 0 (1 : ℤ_[p]⟦X⟧) +
            (thetaDeriv ℤ_[p] ((r • v) 1) + (r • v) 0) ⊗ₜ[ℤ_[p]⟦X⟧] Pi.single 1 (1 : ℤ_[p]⟦X⟧) =
          thetaDeriv ℤ_[p] r ⊗ₜ[ℤ_[p]⟦X⟧] v +
            r • (thetaDeriv ℤ_[p] (v 0) ⊗ₜ[ℤ_[p]⟦X⟧] Pi.single 0 (1 : ℤ_[p]⟦X⟧) +
              (thetaDeriv ℤ_[p] (v 1) + v 0) ⊗ₜ[ℤ_[p]⟦X⟧] Pi.single 1 (1 : ℤ_[p]⟦X⟧))
        rw [h0, h1]
        conv_rhs => lhs; rw [hv]
        simp only [mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
          smul_add, TensorProduct.smul_tmul', smul_eq_mul]
        have hcomm0 : v 0 * thetaDeriv ℤ_[p] r = thetaDeriv ℤ_[p] r * v 0 := mul_comm _ _
        have hcomm1 : v 1 * thetaDeriv ℤ_[p] r = thetaDeriv ℤ_[p] r * v 1 := mul_comm _ _
        rw [hcomm0, hcomm1]
        abel }
  pairing :=
    { toFun := fun x =>
        { toFun := fun y => x 0 * y 1 - x 1 * y 0
          map_add' := fun y₁ y₂ => by simp only [Pi.add_apply]; ring
          map_smul' := fun r y => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun x₁ x₂ => by
        apply LinearMap.ext; intro y
        change (x₁ 0 + x₂ 0) * y 1 - (x₁ 1 + x₂ 1) * y 0 =
          (x₁ 0 * y 1 - x₁ 1 * y 0) + (x₂ 0 * y 1 - x₂ 1 * y 0)
        ring
      map_smul' := fun r x => by
        apply LinearMap.ext; intro y
        change (r * x 0) * y 1 - (r * x 1) * y 0 = r * (x 0 * y 1 - x 1 * y 0)
        ring }
  pairing_alternating := fun x => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    ring
  pairing_basis_unit := by
    change IsUnit ((tateCurveCrystal p).basis 0 0 * (tateCurveCrystal p).basis 1 1 -
      (tateCurveCrystal p).basis 0 1 * (tateCurveCrystal p).basis 1 0)
    simp [tateCurveCrystal_basis]

/-- On the Tate curve system, `KS(ω_can ⊗ ω_can) = 1` (representing `dq/q`). -/
@[simp]
theorem tateGaussManinSystem_ksBasisElem (p : ℕ) [Fact p.Prime] :
    (tateGaussManinSystem p).ksBasisElem = 1 := by
  rw [GaussManinCrystal.ksBasisElem_def, GaussManinCrystal.kodairaSpencer_tmul,
    GaussManinCrystal.coe_hodgeGen]
  have hb0 : (tateGaussManinSystem p).crystal.basis 0 = Pi.single 0 (1 : ℤ_[p]⟦X⟧) := by
    change (tateCurveCrystal p).basis 0 = _
    simp [tateCurveCrystal_basis]
  have hconn : (tateGaussManinSystem p).connection ((tateGaussManinSystem p).crystal.basis 0) =
      (1 : ℤ_[p]⟦X⟧) ⊗ₜ[ℤ_[p]⟦X⟧] (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) := by
    rw [hb0]
    change thetaDeriv ℤ_[p] ((Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0) ⊗ₜ[ℤ_[p]⟦X⟧]
        (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) +
      (thetaDeriv ℤ_[p] ((Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 1) +
        (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0) ⊗ₜ[ℤ_[p]⟦X⟧]
        (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) = _
    simp
  rw [hconn, hb0, GaussManinCrystal.pairOmega_tmul]
  change ((Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0 *
      (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 1 -
    (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 1 *
      (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0) • (1 : ℤ_[p]⟦X⟧) = 1
  simp

/-- The Kodaira–Spencer map on the Tate curve is an isomorphism. -/
theorem tateGaussManinSystem_isKodairaSpencerIso (p : ℕ) [Fact p.Prime] :
    (tateGaussManinSystem p).IsKodairaSpencerIso := by
  rw [GaussManinCrystal.isKodairaSpencerIso_iff_bijective_smul,
    tateGaussManinSystem_ksBasisElem]
  have hid : (fun r : ℤ_[p]⟦X⟧ => r • (1 : ℤ_[p]⟦X⟧)) = id := by
    funext r
    simp
  rw [hid]
  exact Function.bijective_id

/-- The Kodaira–Spencer derivation on the Tate curve is `q d/dq`. -/
theorem tateGaussManinSystem_ksDerivation (p : ℕ) [Fact p.Prime] (f : ℤ_[p]⟦X⟧) :
    (tateGaussManinSystem p).ksDerivation (tateGaussManinSystem_isKodairaSpencerIso p) f =
      thetaDeriv ℤ_[p] f := by
  have hdual : ∀ α : ℤ_[p]⟦X⟧,
      (tateGaussManinSystem p).ksDualFunctional (tateGaussManinSystem_isKodairaSpencerIso p) α =
        α := by
    intro α
    have h := (tateGaussManinSystem p).ksDualFunctional_smul_ksBasisElem
      (tateGaussManinSystem_isKodairaSpencerIso p) α
    simpa [tateGaussManinSystem_ksBasisElem] using h
  rw [GaussManinCrystal.ksDerivation_apply, hdual]

/-- On the canonical Tate curve system, the unit-root connection coefficient vanishes (`γ = 0`). -/
@[simp]
theorem tateGaussManinSystem_unitRootConnectionCoeff (p : ℕ) [Fact p.Prime] :
    (tateGaussManinSystem p).unitRootConnectionCoeff
      (tateGaussManinSystem_isKodairaSpencerIso p) = 0 := by
  unfold GaussManinCrystal.unitRootConnectionCoeff
  have hb0 : (tateGaussManinSystem p).crystal.basis 0 = Pi.single 0 (1 : ℤ_[p]⟦X⟧) := by
    change (tateCurveCrystal p).basis 0 = _
    simp [tateCurveCrystal_basis]
  have hb1 : (tateGaussManinSystem p).crystal.basis 1 = Pi.single 1 (1 : ℤ_[p]⟦X⟧) := by
    change (tateCurveCrystal p).basis 1 = _
    simp [tateCurveCrystal_basis]
  have hconn : (tateGaussManinSystem p).connection ((tateGaussManinSystem p).crystal.basis 0) =
      (1 : ℤ_[p]⟦X⟧) ⊗ₜ[ℤ_[p]⟦X⟧] (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) := by
    rw [hb0]
    change thetaDeriv ℤ_[p] ((Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0) ⊗ₜ[ℤ_[p]⟦X⟧]
        (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) +
      (thetaDeriv ℤ_[p] ((Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 1) +
        (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0) ⊗ₜ[ℤ_[p]⟦X⟧]
        (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) = _
    simp
  rw [hconn, TensorProduct.map_tmul]
  have hproj : (tateGaussManinSystem p).crystal.unitRootProjection
      (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) = 0 := by
    have hgen : (tateGaussManinSystem p).crystal.unitRootGenerator =
        (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) := by
      rw [OrdinaryHodgeCrystal.unitRootGenerator_def, hb0, hb1]
      have hlam : (tateGaussManinSystem p).crystal.unitRootSlopeParam = 0 :=
        tateCurveCrystal_unitRootSlopeParam p
      rw [hlam, zero_smul, add_zero]
    rw [← hgen]
    exact (tateGaussManinSystem p).crystal.unitRootProjection_unitRootGenerator
  simp [hproj]

/-- **Tate-Cusp Identity**: On the Tate curve, Katz's geometric weight-`k` operator `θ_k` acts on
`q`-expansions literally as `q d/dq`. -/
theorem tateGaussManinSystem_theta_eq_qDeriv (p : ℕ) [Fact p.Prime] (k : ℕ) (f : ℤ_[p]⟦X⟧) :
    (tateGaussManinSystem p).katzThetaWeight (tateGaussManinSystem_isKodairaSpencerIso p) k
        (f • symPowVec (R := ℤ_[p]⟦X⟧) k (tateGaussManinSystem p).hodgeGen) =
      thetaDeriv ℤ_[p] f •
        symPowVec (R := ℤ_[p]⟦X⟧) (k + 2) (tateGaussManinSystem p).hodgeGen := by
  rw [(tateGaussManinSystem p).katzThetaWeight_smul_hodgePow
    (tateGaussManinSystem_isKodairaSpencerIso p) k f,
    tateGaussManinSystem_ksDerivation, tateGaussManinSystem_unitRootConnectionCoeff]
  simp

/-- A twisted Tate-curve Gauss–Manin–Kodaira system over `ℤ_[p]⟦q⟧` with connection
`∇(ω_can) = (dq/q) ⊗ (ω_can + η_can)` and `∇(η_can) = 0`, yielding `KS(ω_can ⊗ ω_can) = dq/q`
and non-vanishing unit-root connection coefficient `γ_unit = 1 ≠ 0`. -/
noncomputable def twistedTateGaussManinSystem (p : ℕ) [Fact p.Prime] :
    GaussManinCrystal
      (R₀ := ℤ_[p]) (R := ℤ_[p]⟦X⟧) (Ω := ℤ_[p]⟦X⟧)
      (PowerSeries.C (p : ℤ_[p])) (tateFrobeniusLift p)
      (thetaDeriv ℤ_[p]) (Fin 2 → ℤ_[p]⟦X⟧) where
  crystal := tateCurveCrystal p
  connection :=
    { toLinearMap :=
        { toFun := fun v =>
            (thetaDeriv ℤ_[p] (v 0) + v 0) ⊗ₜ[ℤ_[p]⟦X⟧]
              Pi.single 0 (1 : ℤ_[p]⟦X⟧) +
            (thetaDeriv ℤ_[p] (v 1) + v 0) ⊗ₜ[ℤ_[p]⟦X⟧]
              Pi.single 1 (1 : ℤ_[p]⟦X⟧)
          map_add' := fun x y => by
            simp only [Pi.add_apply, map_add, TensorProduct.add_tmul]
            abel
          map_smul' := fun c x => by
            simp only [Pi.smul_apply, RingHom.id_apply, smul_add]
            have h0 : thetaDeriv ℤ_[p] (c • x 0) + c • x 0 =
                c • (thetaDeriv ℤ_[p] (x 0) + x 0) := by
              rw [(thetaDeriv ℤ_[p]).map_smul c (x 0), smul_add]
            have h1 : thetaDeriv ℤ_[p] (c • x 1) + c • x 0 =
                c • (thetaDeriv ℤ_[p] (x 1) + x 0) := by
              rw [(thetaDeriv ℤ_[p]).map_smul c (x 1), smul_add]
            rw [h0, h1, TensorProduct.smul_tmul', TensorProduct.smul_tmul'] }
      leibniz := fun r v => by
        have hv : v = v 0 • Pi.single 0 (1 : ℤ_[p]⟦X⟧) + v 1 • Pi.single 1 (1 : ℤ_[p]⟦X⟧) := by
          funext i; fin_cases i <;> simp
        have h0 : thetaDeriv ℤ_[p] ((r • v) 0) + (r • v) 0 =
            thetaDeriv ℤ_[p] r * v 0 + r * (thetaDeriv ℤ_[p] (v 0) + v 0) := by
          change thetaDeriv ℤ_[p] (r * v 0) + r * v 0 = _
          rw [(thetaDeriv ℤ_[p]).leibniz r (v 0)]
          simp only [smul_eq_mul]; ring
        have h1 : thetaDeriv ℤ_[p] ((r • v) 1) + (r • v) 0 =
            thetaDeriv ℤ_[p] r * v 1 + r * (thetaDeriv ℤ_[p] (v 1) + v 0) := by
          change thetaDeriv ℤ_[p] (r * v 1) + r * v 0 = _
          rw [(thetaDeriv ℤ_[p]).leibniz r (v 1)]
          simp only [smul_eq_mul]; ring
        change (thetaDeriv ℤ_[p] ((r • v) 0) + (r • v) 0) ⊗ₜ[ℤ_[p]⟦X⟧]
              Pi.single 0 (1 : ℤ_[p]⟦X⟧) +
            (thetaDeriv ℤ_[p] ((r • v) 1) + (r • v) 0) ⊗ₜ[ℤ_[p]⟦X⟧]
              Pi.single 1 (1 : ℤ_[p]⟦X⟧) =
          thetaDeriv ℤ_[p] r ⊗ₜ[ℤ_[p]⟦X⟧] v +
            r • ((thetaDeriv ℤ_[p] (v 0) + v 0) ⊗ₜ[ℤ_[p]⟦X⟧] Pi.single 0 (1 : ℤ_[p]⟦X⟧) +
              (thetaDeriv ℤ_[p] (v 1) + v 0) ⊗ₜ[ℤ_[p]⟦X⟧] Pi.single 1 (1 : ℤ_[p]⟦X⟧))
        rw [h0, h1]
        conv_rhs => lhs; rw [hv]
        simp only [mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
          smul_add, TensorProduct.smul_tmul', smul_eq_mul]
        have hcomm0 : v 0 * thetaDeriv ℤ_[p] r = thetaDeriv ℤ_[p] r * v 0 := mul_comm _ _
        have hcomm1 : v 1 * thetaDeriv ℤ_[p] r = thetaDeriv ℤ_[p] r * v 1 := mul_comm _ _
        rw [hcomm0, hcomm1]
        abel }
  pairing := (tateGaussManinSystem p).pairing
  pairing_alternating := (tateGaussManinSystem p).pairing_alternating
  pairing_basis_unit := (tateGaussManinSystem p).pairing_basis_unit

/-- On `twistedTateGaussManinSystem`, `KS(ω_can ⊗ ω_can) = 1`. -/
@[simp]
theorem twistedTateGaussManinSystem_ksBasisElem (p : ℕ) [Fact p.Prime] :
    (twistedTateGaussManinSystem p).ksBasisElem = 1 := by
  rw [GaussManinCrystal.ksBasisElem_def, GaussManinCrystal.kodairaSpencer_tmul,
    GaussManinCrystal.coe_hodgeGen]
  have hb0 : (twistedTateGaussManinSystem p).crystal.basis 0 = Pi.single 0 (1 : ℤ_[p]⟦X⟧) := by
    change (tateCurveCrystal p).basis 0 = _
    simp [tateCurveCrystal_basis]
  have hconn : (twistedTateGaussManinSystem p).connection
      ((twistedTateGaussManinSystem p).crystal.basis 0) =
      (1 : ℤ_[p]⟦X⟧) ⊗ₜ[ℤ_[p]⟦X⟧] (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) +
      (1 : ℤ_[p]⟦X⟧) ⊗ₜ[ℤ_[p]⟦X⟧] (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) := by
    rw [hb0]
    change (thetaDeriv ℤ_[p] ((Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0) +
          (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0) ⊗ₜ[ℤ_[p]⟦X⟧]
        (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) +
      (thetaDeriv ℤ_[p] ((Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 1) +
        (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0) ⊗ₜ[ℤ_[p]⟦X⟧]
        (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) = _
    simp
  rw [hconn, hb0, map_add, GaussManinCrystal.pairOmega_tmul,
    GaussManinCrystal.pairOmega_tmul]
  change ((Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0 *
      (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 1 -
    (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 1 *
      (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0) • (1 : ℤ_[p]⟦X⟧) +
    ((Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0 *
      (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 1 -
    (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 1 *
      (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0) • (1 : ℤ_[p]⟦X⟧) = 1
  simp

/-- The Kodaira–Spencer map on `twistedTateGaussManinSystem` is an isomorphism. -/
theorem twistedTateGaussManinSystem_isKodairaSpencerIso (p : ℕ) [Fact p.Prime] :
    (twistedTateGaussManinSystem p).IsKodairaSpencerIso := by
  rw [GaussManinCrystal.isKodairaSpencerIso_iff_bijective_smul,
    twistedTateGaussManinSystem_ksBasisElem]
  have hid : (fun r : ℤ_[p]⟦X⟧ => r • (1 : ℤ_[p]⟦X⟧)) = id := by
    funext r
    simp
  rw [hid]
  exact Function.bijective_id

/-- On `twistedTateGaussManinSystem`, the unit-root connection coefficient equals `1`. -/
@[simp]
theorem twistedTateGaussManinSystem_unitRootConnectionCoeff (p : ℕ) [Fact p.Prime] :
    (twistedTateGaussManinSystem p).unitRootConnectionCoeff
      (twistedTateGaussManinSystem_isKodairaSpencerIso p) = 1 := by
  unfold GaussManinCrystal.unitRootConnectionCoeff
  have hb0 : (twistedTateGaussManinSystem p).crystal.basis 0 = Pi.single 0 (1 : ℤ_[p]⟦X⟧) := by
    change (tateCurveCrystal p).basis 0 = _
    simp [tateCurveCrystal_basis]
  have hb1 : (twistedTateGaussManinSystem p).crystal.basis 1 = Pi.single 1 (1 : ℤ_[p]⟦X⟧) := by
    change (tateCurveCrystal p).basis 1 = _
    simp [tateCurveCrystal_basis]
  have hconn : (twistedTateGaussManinSystem p).connection
      ((twistedTateGaussManinSystem p).crystal.basis 0) =
      (1 : ℤ_[p]⟦X⟧) ⊗ₜ[ℤ_[p]⟦X⟧] (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) +
      (1 : ℤ_[p]⟦X⟧) ⊗ₜ[ℤ_[p]⟦X⟧] (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) := by
    rw [hb0]
    change (thetaDeriv ℤ_[p] ((Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0) +
          (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0) ⊗ₜ[ℤ_[p]⟦X⟧]
        (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) +
      (thetaDeriv ℤ_[p] ((Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 1) +
        (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) 0) ⊗ₜ[ℤ_[p]⟦X⟧]
        (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) = _
    simp
  have hproj0 : (twistedTateGaussManinSystem p).crystal.unitRootProjection
      (Pi.single 0 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) =
      (twistedTateGaussManinSystem p).hodgeGen := by
    rw [← hb0]
    exact (twistedTateGaussManinSystem p).crystal.unitRootProjection_apply_of_mem
      (twistedTateGaussManinSystem p).crystal.basis_zero_mem_hodge
  have hproj1 : (twistedTateGaussManinSystem p).crystal.unitRootProjection
      (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) = 0 := by
    have hgen : (twistedTateGaussManinSystem p).crystal.unitRootGenerator =
        (Pi.single 1 (1 : ℤ_[p]⟦X⟧) : Fin 2 → ℤ_[p]⟦X⟧) := by
      rw [OrdinaryHodgeCrystal.unitRootGenerator_def, hb0, hb1]
      have hlam : (twistedTateGaussManinSystem p).crystal.unitRootSlopeParam = 0 :=
        tateCurveCrystal_unitRootSlopeParam p
      rw [hlam, zero_smul, add_zero]
    rw [← hgen]
    exact (twistedTateGaussManinSystem p).crystal.unitRootProjection_unitRootGenerator
  have hdual1 : (twistedTateGaussManinSystem p).ksDualFunctional
      (twistedTateGaussManinSystem_isKodairaSpencerIso p) 1 = 1 := by
    have h := (twistedTateGaussManinSystem p).ksDualFunctional_smul_ksBasisElem
      (twistedTateGaussManinSystem_isKodairaSpencerIso p) 1
    simpa [twistedTateGaussManinSystem_ksBasisElem] using h
  have hheq : (twistedTateGaussManinSystem p).hodgeEquiv.symm
      (twistedTateGaussManinSystem p).hodgeGen = 1 := by
    apply (twistedTateGaussManinSystem p).hodgeEquiv.injective
    simp
  rw [hconn, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hproj0, hproj1, map_zero,
    TensorProduct.tmul_zero, add_zero, hdual1, hheq, TensorProduct.lid_tmul, smul_eq_mul, mul_one]

/-- Non-vanishing witness for the unit-root connection coefficient on
`twistedTateGaussManinSystem`. -/
theorem twistedTateGaussManinSystem_unitRootConnectionCoeff_ne_zero (p : ℕ) [Fact p.Prime] :
    (twistedTateGaussManinSystem p).unitRootConnectionCoeff
      (twistedTateGaussManinSystem_isKodairaSpencerIso p) ≠ 0 := by
  rw [twistedTateGaussManinSystem_unitRootConnectionCoeff]
  exact one_ne_zero

end TateWitness

end PaperLib.PadicModularTheta
