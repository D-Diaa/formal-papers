module

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic

/-!
# Port-Hamiltonian Operators, Linear Port Potentials, and Bundled Structures

In Lean under standard Lean axioms, coordinate algebraic and differential-geometric definitions for
finite-dimensional port-Hamiltonian systems on $\mathbb{R}^n$ (`Fin n → ℝ`) coupled to an
$m$-dimensional port space $\mathbb{R}^m$ (`Fin m → ℝ`).

## Main declarations

- **Extended & interface block matrices**: `PaperLib.Dynamics.extendedPortMatrix`,
  `PaperLib.Dynamics.interfacePortMatrix`, together with `_def` and `@[simp, grind =]` block entry
  lemmas.
- **Drift & collocated output maps**: `PaperLib.Dynamics.losslessPortDrift`,
  `PaperLib.Dynamics.portHamiltonianDrift`, `PaperLib.Dynamics.portHamiltonianDrift_zero_right`,
  `PaperLib.Dynamics.portOutput`.
- **Extended & Dirac bundle linear maps**: `PaperLib.Dynamics.extendedPortLinearMap`,
  `PaperLib.Dynamics.portBundleLinearMap`.
- **Separable observables & linear port potentials**: `PaperLib.Dynamics.separableObservable`,
  `PaperLib.Dynamics.linearPortPotential`, `PaperLib.Dynamics.linearPortPotentialEquiv`.
- **Bundled port-Hamiltonian structures**: `PaperLib.Dynamics.PortHamiltonian`,
  `PaperLib.Dynamics.PortHamiltonian.drift`, `PaperLib.Dynamics.PortHamiltonian.output`,
  `PaperLib.Dynamics.DissipativePortHamiltonian`,
  `PaperLib.Dynamics.DissipativePortHamiltonian.drift`.
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix

/-! ### Extended and interface port block matrices -/

section BlockMatrices

variable {n m : ℕ}

/-- Extended $(n + m) \times (n + m)$ block interconnection matrix
$\begin{pmatrix} J & g \\ -g^\top & 0 \end{pmatrix}$ indexed by `Fin n ⊕ Fin m`. -/
@[expose] noncomputable def extendedPortMatrix (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks J g (-g.transpose) 0

/-- Definitional block representation of `PaperLib.Dynamics.extendedPortMatrix`. -/
theorem extendedPortMatrix_def (J : Matrix (Fin n) (Fin n) ℝ) (g : Matrix (Fin n) (Fin m) ℝ) :
    extendedPortMatrix J g = Matrix.fromBlocks J g (-g.transpose) 0 := rfl

@[simp, grind =] theorem extendedPortMatrix_inl_inl (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (i j : Fin n) :
    extendedPortMatrix J g (Sum.inl i) (Sum.inl j) = J i j := rfl

@[simp, grind =] theorem extendedPortMatrix_inl_inr (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (k : Fin m) :
    extendedPortMatrix J g (Sum.inl i) (Sum.inr k) = g i k := rfl

@[simp, grind =] theorem extendedPortMatrix_inr_inl (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (k : Fin m) (j : Fin n) :
    extendedPortMatrix J g (Sum.inr k) (Sum.inl j) = -g j k := rfl

@[simp, grind =] theorem extendedPortMatrix_inr_inr (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (k l : Fin m) :
    extendedPortMatrix J g (Sum.inr k) (Sum.inr l) = 0 := rfl

/-- Pure port-interface block matrix $\begin{pmatrix} 0 & g \\ -g^\top & 0 \end{pmatrix}$ on
`Fin n ⊕ Fin m`, obtained from `PaperLib.Dynamics.extendedPortMatrix` at vanishing internal
interconnection `J = 0`. -/
@[expose] noncomputable def interfacePortMatrix (g : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  extendedPortMatrix 0 g

/-- Definitional expansion of `PaperLib.Dynamics.interfacePortMatrix` as
`extendedPortMatrix 0 g`. -/
theorem interfacePortMatrix_def (g : Matrix (Fin n) (Fin m) ℝ) :
    interfacePortMatrix g = extendedPortMatrix 0 g := rfl

@[simp, grind =] theorem interfacePortMatrix_inl_inl (g : Matrix (Fin n) (Fin m) ℝ)
    (i j : Fin n) : interfacePortMatrix g (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp, grind =] theorem interfacePortMatrix_inl_inr (g : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin n) (k : Fin m) : interfacePortMatrix g (Sum.inl i) (Sum.inr k) = g i k := rfl

@[simp, grind =] theorem interfacePortMatrix_inr_inl (g : Matrix (Fin n) (Fin m) ℝ)
    (k : Fin m) (j : Fin n) : interfacePortMatrix g (Sum.inr k) (Sum.inl j) = -g j k := rfl

@[simp, grind =] theorem interfacePortMatrix_inr_inr (g : Matrix (Fin n) (Fin m) ℝ)
    (k l : Fin m) : interfacePortMatrix g (Sum.inr k) (Sum.inr l) = 0 := rfl

end BlockMatrices

/-! ### Port-Hamiltonian drift vector fields and collocated port output -/

section DriftAndOutput

variable {n m : ℕ}

/-- State-velocity drift $J(x)\,\nabla H(x) + g(x)\,u$ of a lossless port-Hamiltonian system at
state `x : Fin n → ℝ` and port input `u : Fin m → ℝ`. -/
@[expose] noncomputable def losslessPortDrift (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  (J x).mulVec (grad H x) + (g x).mulVec u

/-- Definitional expansion of `PaperLib.Dynamics.losslessPortDrift`. -/
theorem losslessPortDrift_def (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    losslessPortDrift J g H x u = (J x).mulVec (grad H x) + (g x).mulVec u := rfl

@[simp, grind =] theorem losslessPortDrift_apply (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) :
    losslessPortDrift J g H x u i = ((J x).mulVec (grad H x)) i + ((g x).mulVec u) i := rfl

/-- State-velocity drift $(J(x) - R(x))\,\nabla H(x) + g(x)\,u$ of a resistive port-Hamiltonian
system with interconnection field `J`, dissipation field `R`, and input matrix field `g`. -/
@[expose] noncomputable def portHamiltonianDrift (J R : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  (J x - R x).mulVec (grad H x) + (g x).mulVec u

/-- Definitional expansion of `PaperLib.Dynamics.portHamiltonianDrift`. -/
theorem portHamiltonianDrift_def (J R : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    portHamiltonianDrift J R g H x u = (J x - R x).mulVec (grad H x) + (g x).mulVec u := rfl

@[simp, grind =] theorem portHamiltonianDrift_apply
    (J R : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (i : Fin n) :
    portHamiltonianDrift J R g H x u i =
      ((J x - R x).mulVec (grad H x)) i + ((g x).mulVec u) i := rfl

/-- At zero resistive dissipation `R = 0`, `PaperLib.Dynamics.portHamiltonianDrift` reduces to
`PaperLib.Dynamics.losslessPortDrift`. -/
@[simp] theorem portHamiltonianDrift_zero_right (J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ) (H : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    portHamiltonianDrift J 0 g H x u = losslessPortDrift J g H x u := by
  rw [portHamiltonianDrift_def, losslessPortDrift_def, Pi.zero_apply, sub_zero]

/-- Collocated power-conjugate port output $y = g(x)^\top \nabla H(x)$ at state `x`. -/
@[expose] noncomputable def portOutput (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  (g x).transpose.mulVec (grad H x)

/-- Definitional expansion of `PaperLib.Dynamics.portOutput`. -/
theorem portOutput_def (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    portOutput g H x = (g x).transpose.mulVec (grad H x) := rfl

@[simp, grind =] theorem portOutput_apply (g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ)
    (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (k : Fin m) :
    portOutput g H x k = ((g x).transpose.mulVec (grad H x)) k := rfl

end DriftAndOutput

/-! ### Extended state–port linear maps -/

section PortLinearMaps

variable {n m : ℕ}

/-- Linear operator on `(Fin n → ℝ) × (Fin m → ℝ)` induced by the extended skew-symmetric block
matrix $\begin{pmatrix} J & g \\ -g^\top & 0 \end{pmatrix}$, mapping
`(α, u) ↦ (J *ᵥ α + g *ᵥ u, -gᵀ *ᵥ α)`. -/
@[expose] noncomputable def extendedPortLinearMap (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) where
  toFun p := (J.mulVec p.1 + g.mulVec p.2, -g.transpose.mulVec p.1)
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.neg_apply,
      Matrix.mulVec_add] <;> ring
  map_smul' c p := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, Matrix.mulVec_smul, smul_eq_mul] <;> ring

@[simp, grind =] theorem extendedPortLinearMap_apply (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    extendedPortLinearMap J g p = (J.mulVec p.1 + g.mulVec p.2, -g.transpose.mulVec p.1) := rfl

/-- First (state) component of `PaperLib.Dynamics.extendedPortLinearMap`. -/
theorem extendedPortLinearMap_fst (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    (extendedPortLinearMap J g p).1 = J.mulVec p.1 + g.mulVec p.2 := rfl

/-- Second (port) component of `PaperLib.Dynamics.extendedPortLinearMap`. -/
theorem extendedPortLinearMap_snd (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    (extendedPortLinearMap J g p).2 = -g.transpose.mulVec p.1 := rfl

/-- Positive-output port bundle linear map on `(Fin n → ℝ) × (Fin m → ℝ)` sending an effort–input
pair `(α, u)` to the flow–output pair `(J *ᵥ α + g *ᵥ u, gᵀ *ᵥ α)`. -/
@[expose] noncomputable def portBundleLinearMap (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) :
    ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin m → ℝ)) where
  toFun p := (J.mulVec p.1 + g.mulVec p.2, g.transpose.mulVec p.1)
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mulVec_add]; ring
  map_smul' c p := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.add_apply,
      Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul]; ring

@[simp, grind =] theorem portBundleLinearMap_apply (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    portBundleLinearMap J g p = (J.mulVec p.1 + g.mulVec p.2, g.transpose.mulVec p.1) := rfl

/-- First (state-velocity) component of `PaperLib.Dynamics.portBundleLinearMap`. -/
theorem portBundleLinearMap_fst (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    (portBundleLinearMap J g p).1 = J.mulVec p.1 + g.mulVec p.2 := rfl

/-- Second (collocated-output) component of `PaperLib.Dynamics.portBundleLinearMap`. -/
theorem portBundleLinearMap_snd (J : Matrix (Fin n) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin m) ℝ) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    (portBundleLinearMap J g p).2 = g.transpose.mulVec p.1 := rfl

end PortLinearMaps

/-! ### Separable observables and linear port potentials -/

section SeparablePotentials

variable {n m : ℕ}

/-- Additively separable observable $F(x) + F_c(\xi)$ on the extended state–environment space
`(Fin n → ℝ) × (Fin m → ℝ)`. -/
@[expose] noncomputable def separableObservable (F : (Fin n → ℝ) → ℝ) (Fc : (Fin m → ℝ) → ℝ)
    (z : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  F z.1 + Fc z.2

/-- Definitional expansion of `PaperLib.Dynamics.separableObservable`. -/
theorem separableObservable_def (F : (Fin n → ℝ) → ℝ) (Fc : (Fin m → ℝ) → ℝ) :
    separableObservable F Fc = fun z ↦ F z.1 + Fc z.2 := rfl

@[simp, grind =] theorem separableObservable_apply (F : (Fin n → ℝ) → ℝ)
    (Fc : (Fin m → ℝ) → ℝ) (z : (Fin n → ℝ) × (Fin m → ℝ)) :
    separableObservable F Fc z = F z.1 + Fc z.2 := rfl

/-- Linear port potential $\xi \mapsto u \cdot \xi$ on `Fin m → ℝ` associated with a constant port
input vector `u : Fin m → ℝ`. -/
@[expose] noncomputable def linearPortPotential (u : Fin m → ℝ) (ξ : Fin m → ℝ) : ℝ :=
  dotProduct u ξ

/-- Definitional expansion of `PaperLib.Dynamics.linearPortPotential`. -/
theorem linearPortPotential_def (u : Fin m → ℝ) :
    linearPortPotential u = fun ξ ↦ dotProduct u ξ := rfl

@[simp, grind =] theorem linearPortPotential_apply (u ξ : Fin m → ℝ) :
    linearPortPotential u ξ = dotProduct u ξ := rfl

end SeparablePotentials

/-- Canonical linear equivalence `(Fin m → ℝ) ≃ₗ[ℝ] ((Fin m → ℝ) →ₗ[ℝ] ℝ)` identifying each port
input vector `u` with its linear port potential `ξ ↦ u ⬝ᵥ ξ`, with inverse evaluating a linear
functional on the standard coordinate basis `i ↦ L (Pi.single i 1)`. -/
@[expose] noncomputable def linearPortPotentialEquiv (m : ℕ) :
    (Fin m → ℝ) ≃ₗ[ℝ] ((Fin m → ℝ) →ₗ[ℝ] ℝ) where
  toFun u :=
    { toFun := linearPortPotential u
      map_add' := fun ξ η ↦ by simp only [linearPortPotential_apply, dotProduct_add]
      map_smul' := fun c ξ ↦ by
        simp only [linearPortPotential_apply, dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
  map_add' u v := LinearMap.ext fun ξ ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      linearPortPotential_apply, add_dotProduct]
  map_smul' c u := LinearMap.ext fun ξ ↦ by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      linearPortPotential_apply, smul_dotProduct, smul_eq_mul]
  invFun L i := L (Pi.single i 1)
  left_inv u := by
    ext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, linearPortPotential_apply, dotProduct_single,
      mul_one]
  right_inv L := LinearMap.ext fun ξ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, linearPortPotential_apply, dotProduct]
    have hξ : ξ = ∑ i : Fin m, ξ i • Pi.single i (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hξ, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

@[simp, grind =] theorem linearPortPotentialEquiv_apply {m : ℕ} (u ξ : Fin m → ℝ) :
    linearPortPotentialEquiv m u ξ = dotProduct u ξ := rfl

@[simp, grind =] theorem linearPortPotentialEquiv_symm_apply {m : ℕ}
    (L : (Fin m → ℝ) →ₗ[ℝ] ℝ) (i : Fin m) :
    (linearPortPotentialEquiv m).symm L i = L (Pi.single i 1) := rfl

/-! ### Bundled lossless and dissipative port-Hamiltonian structures -/

section BundledStructures

/-- Lossless input–state–output port-Hamiltonian structure on state space `Fin n → ℝ` with port
dimension `m`, consisting of a smooth Hamiltonian `H`, a skew-symmetric interconnection operator
field `J`, and a port input matrix field `g`. -/
@[ext]
structure PortHamiltonian (n m : ℕ) where
  /-- Smooth energy (Hamiltonian) storage function $H : \mathbb{R}^n \to \mathbb{R}$. -/
  H : (Fin n → ℝ) → ℝ
  /-- State-dependent internal interconnection matrix field $J(x) \in \mathbb{R}^{n \times n}$. -/
  J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- State-dependent port input matrix field $g(x) \in \mathbb{R}^{n \times m}$. -/
  g : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ
  /-- Smoothness ($C^\infty$) of the Hamiltonian storage function `H`. -/
  smooth_H : ContDiff ℝ (⊤ : ℕ∞) H
  /-- Pointwise skew-symmetry $J(x)^\top = -J(x)$ of the interconnection operator field `J`. -/
  skew_J : IsSkewSymmetricOperatorField J

/-- State-velocity drift vector field $J(x)\,\nabla H(x) + g(x)\,u$ of a lossless
`PaperLib.Dynamics.PortHamiltonian` structure `P`. -/
@[expose] noncomputable def PortHamiltonian.drift {n m : ℕ} (P : PortHamiltonian n m)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  losslessPortDrift P.J P.g P.H x u

/-- Definitional expansion of `PaperLib.Dynamics.PortHamiltonian.drift`. -/
theorem PortHamiltonian.drift_def {n m : ℕ} (P : PortHamiltonian n m)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.drift x u = losslessPortDrift P.J P.g P.H x u := rfl

@[simp, grind =] theorem PortHamiltonian.drift_apply {n m : ℕ} (P : PortHamiltonian n m)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.drift x u = losslessPortDrift P.J P.g P.H x u := rfl

/-- Collocated power-conjugate port output $y = g(x)^\top \nabla H(x)$ of a lossless
`PaperLib.Dynamics.PortHamiltonian` structure `P`. -/
@[expose] noncomputable def PortHamiltonian.output {n m : ℕ} (P : PortHamiltonian n m)
    (x : Fin n → ℝ) : Fin m → ℝ :=
  portOutput P.g P.H x

/-- Definitional expansion of `PaperLib.Dynamics.PortHamiltonian.output`. -/
theorem PortHamiltonian.output_def {n m : ℕ} (P : PortHamiltonian n m) (x : Fin n → ℝ) :
    P.output x = portOutput P.g P.H x := rfl

@[simp, grind =] theorem PortHamiltonian.output_apply {n m : ℕ} (P : PortHamiltonian n m)
    (x : Fin n → ℝ) : P.output x = portOutput P.g P.H x := rfl

/-- Dissipative input–state–output port-Hamiltonian structure on state space `Fin n → ℝ` with port
dimension `m`, extending `PaperLib.Dynamics.PortHamiltonian` by a symmetric positive-semidefinite
resistive dissipation matrix field `R`. -/
@[ext]
structure DissipativePortHamiltonian (n m : ℕ) extends PortHamiltonian n m where
  /-- State-dependent resistive dissipation matrix field $R(x) \in \mathbb{R}^{n \times n}$. -/
  R : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Pointwise symmetry $R(x)^\top = R(x)$ of the resistive dissipation matrix field `R`. -/
  symm_R : ∀ x, (R x).transpose = R x
  /-- Pointwise positive semidefiniteness $v^\top R(x)\,v \ge 0$ of `R`. -/
  psd_R : ∀ x v, 0 ≤ dotProduct v ((R x).mulVec v)

/-- State-velocity drift vector field $(J(x) - R(x))\,\nabla H(x) + g(x)\,u$ of a
`PaperLib.Dynamics.DissipativePortHamiltonian` structure `P`. -/
@[expose] noncomputable def DissipativePortHamiltonian.drift {n m : ℕ}
    (P : DissipativePortHamiltonian n m) (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  portHamiltonianDrift P.J P.R P.g P.H x u

/-- Definitional expansion of `PaperLib.Dynamics.DissipativePortHamiltonian.drift`. -/
theorem DissipativePortHamiltonian.drift_def {n m : ℕ}
    (P : DissipativePortHamiltonian n m) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.drift x u = portHamiltonianDrift P.J P.R P.g P.H x u := rfl

@[simp, grind =] theorem DissipativePortHamiltonian.drift_apply {n m : ℕ}
    (P : DissipativePortHamiltonian n m) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    P.drift x u = portHamiltonianDrift P.J P.R P.g P.H x u := rfl

end BundledStructures

end PaperLib.Dynamics
