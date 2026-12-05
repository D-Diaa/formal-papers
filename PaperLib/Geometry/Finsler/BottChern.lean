module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Bott–Chern Connection, Bianchi Identities, and Landsberg–Berwald Curvatures

Frame-coordinate theory of the Bott–Chern (Chern) connection $\nabla^{\mathrm{BC}}$ and Cartan
connection $\widehat{\nabla}^{\mathrm{BC}} = \nabla^{\mathrm{BC}} + H$ on the horizontal bundle
$H(SM)$ of the projective sphere bundle $SM$ of an $n$-dimensional Finsler manifold, modeled
directly on `Fin n` and `Fin (n - 1)` without proxy structs.

With respect to an adapted local orthonormal frame $\{\mathbf{e}_1, \dots, \mathbf{e}_n\}$ of
$H(SM)$ where $\mathbf{e}_n = \ell$ is the distinguished radial direction (`radialIdx`) and
$\{\mathbf{e}_{n+1}, \dots, \mathbf{e}_{2n-1}\}$ is the vertical frame indexed by
$\alpha, \beta, \gamma \in \{1, \dots, n - 1\}$ (`sphereIdx`):

- The Cartan endomorphism $H = (H_{ij\gamma}\omega^{n+\gamma})$ is symmetric in $(i, j)$, symmetric
  across sphere indices $(\alpha, \gamma)$, and vanishes radially ($H_{nj\gamma} = 0$), with trace
  $\eta_\gamma = \mathrm{tr}[H_\gamma] = \sum_{i=1}^n H_{ii\gamma}$.
- The Bott–Chern connection matrix $\bm{\omega} = (\omega^i_j)$ is uniquely determined by
  torsion-freeness $d\omega^i = \omega^j \wedge \omega^i_j$ and almost metric compatibility
  $\omega^i_j + \omega^j_i = -2 H_{ij\gamma}\omega^{n+\gamma}$, with horizontal part given by the
  Koszul formula and Cartan symmetrization $\widehat{\omega}^i_j = \omega^i_j + H_{ij\gamma}
  \omega^{n+\gamma}$ fully skew-symmetric.
- From the first and second Bianchi identities for the Chern–Riemann curvature $R^i_{j\,kl}$ and
  Chern–Minkowski curvature $P^i_{j\,k\gamma}$, we prove $P^i_{n\,k\gamma} = -H_{ki\gamma|n}$, the
  explicit Christoffel-type expansion of $P^i_{j\,k\gamma}$, the Landsberg and mean Landsberg
  curvatures $L^i_{k\gamma} = P^i_{n\,k\gamma}$ and $\mathbf{J}_\gamma = \sum_i L^i_{i\gamma}$, the
  strict Berwald $\subsetneq$ Landsberg $\subsetneq$ weak Landsberg hierarchy, and the curvature
  trace identities for $\sum_i R^i_{i\,kl}$ and $\sum_i P^i_{i\,k\gamma}$.

## Main declarations

- **Adapted sphere-bundle indices**: `radialIdx`, `sphereIdx`, `sphereIdx_ne_radialIdx`,
  `sphereIdx_injective`, `eq_radialIdx_or_exists_sphereIdx`, `sum_fin_eq_sum_sphere_add_radial`,
  `sum_fin_eq_sum_sphere_of_radial_eq_zero`.
- **Cartan endomorphism & trace**: `IsCartanEndomorphism`, `cartanEndoTrace`,
  `cartanEndoTrace_eq_sum_sphere`, `cartanEndoTrace_eq_neg_classical`,
  `cartanEndoTrace_eq_zero_iff_neg`.
- **Bott–Chern & Cartan connections**: `BottChernConnection`, `IsTorsionFree`,
  `IsAlmostMetricCompatible`, `IsMetricCompatible`, `IsBottChern`,
  `BottChernConnection.horiz_eq_koszul`, `BottChernConnection.unique`,
  `BottChernConnection.koszul`, `BottChernConnection.isBottChern_koszul`,
  `existsUnique_isBottChern`, `cartanConnection`, `cartanConnection_isSkewSymm`,
  `IsAlmostMetricCompatible.sum_vert_diag`, `IsAlmostMetricCompatible.vert_radial_diag`,
  `IsAlmostMetricCompatible.vert_radial_skew`, `IsBottChern.vert_sphere_radial_of_hilbert`.
- **Curvature, Bianchi identities, Landsberg & Berwald**: `BottChernCurvature`,
  `IsRSkewInLastTwo`, `SatisfiesFirstBianchi`, `SatisfiesSecondBianchi`,
  `SatisfiesSecondBianchi.covH_symm`, `BottChernCurvature.P_eq_christoffel_combination`,
  `BottChernCurvature.P_radial_eq_covH_radial`, `BottChernCurvature.P_eq_covH_formula`,
  `landsbergTensor`, `meanLandsberg`, `IsBerwald`, `IsLandsberg`, `IsWeakLandsberg`,
  `IsBerwald.isLandsberg`, `IsLandsberg.isWeakLandsberg`, `P_eq_of_isLandsberg`,
  `trace_P_eq`, `trace_P_eq_neg_trace_covH_of_isLandsberg`, `isLandsberg_iff_covH_radial_eq_zero`,
  `isBerwald_iff_covH_eq_zero`, `trace_R_eq_zero_of_skew`,
  `trace_R_eq_cartanEndoTrace_mul_R`.
- **Witnesses**: `zero_flat_witness`, `exists_nonzero_isCartanEndomorphism`,
  `exists_not_isCartanEndomorphism`, `exists_isBottChern_nonzero`, `exists_not_isBottChern`,
  `exists_landsberg_not_berwald`, `exists_weakLandsberg_not_landsberg`,
  `exists_not_satisfiesFirstBianchi`, `exists_not_satisfiesSecondBianchi`.
-/

@[expose] public section

namespace FinslerGeometry

/-! ### 1. Adapted Sphere-Bundle Frame Index Helpers -/

section FrameIndices

variable {n : ℕ}

/-- Distinguished radial frame index `n - 1 : Fin n` ($\mathbf{e}_n = \ell$) for `0 < n`. -/
def radialIdx (hn : 0 < n) : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- Definitional formula for `FinslerGeometry.radialIdx`. -/
theorem radialIdx_def (hn : 0 < n) : radialIdx hn = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := rfl

@[simp, grind =]
theorem radialIdx_val (hn : 0 < n) : (radialIdx hn).val = n - 1 := rfl

/-- Embed a tangential/vertical sphere index `α : Fin (n - 1)` into `Fin n`. -/
def sphereIdx (α : Fin (n - 1)) : Fin n := ⟨α.val, lt_of_lt_of_le α.isLt (Nat.sub_le n 1)⟩

/-- Definitional formula for `FinslerGeometry.sphereIdx`. -/
theorem sphereIdx_def (α : Fin (n - 1)) :
    sphereIdx α = ⟨α.val, lt_of_lt_of_le α.isLt (Nat.sub_le n 1)⟩ := rfl

@[simp, grind =]
theorem sphereIdx_val (α : Fin (n - 1)) : (sphereIdx α).val = α.val := rfl

/-- Every sphere index is distinct from the radial index. -/
theorem sphereIdx_ne_radialIdx (hn : 0 < n) (α : Fin (n - 1)) : sphereIdx α ≠ radialIdx hn :=
  fun h ↦ Nat.ne_of_lt α.isLt (congrArg (Fin.val (n := n)) h)

/-- The radial index is distinct from every sphere index. -/
theorem radialIdx_ne_sphereIdx (hn : 0 < n) (α : Fin (n - 1)) : radialIdx hn ≠ sphereIdx α :=
  (sphereIdx_ne_radialIdx hn α).symm

/-- The embedding `sphereIdx : Fin (n - 1) → Fin n` is injective. -/
theorem sphereIdx_injective : Function.Injective (@sphereIdx n) :=
  fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)

@[simp, grind =]
theorem sphereIdx_inj {α β : Fin (n - 1)} : sphereIdx α = sphereIdx β ↔ α = β :=
  sphereIdx_injective.eq_iff

/-- Every index `i : Fin n` (`0 < n`) is either `radialIdx hn` or `sphereIdx α`. -/
theorem eq_radialIdx_or_exists_sphereIdx (hn : 0 < n) (i : Fin n) :
    i = radialIdx hn ∨ ∃ α : Fin (n - 1), i = sphereIdx α := by
  by_cases h : i.val = n - 1
  · exact Or.inl (Fin.ext h)
  · exact Or.inr ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩

/-- Split a sum over `Fin n` (`0 < n`) into the sphere-index sum plus the radial term. -/
theorem sum_fin_eq_sum_sphere_add_radial {M : Type*} [AddCommMonoid M]
    (hn : 0 < n) (f : Fin n → M) :
    (∑ i : Fin n, f i) = (∑ α : Fin (n - 1), f (sphereIdx α)) + f (radialIdx hn) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m => rw [Fin.sum_univ_castSucc]; rfl

/-- When `f (radialIdx hn) = 0`, the sum over `Fin n` reduces to the sum over `Fin (n - 1)`. -/
theorem sum_fin_eq_sum_sphere_of_radial_eq_zero {M : Type*} [AddCommMonoid M]
    (hn : 0 < n) {f : Fin n → M} (hf : f (radialIdx hn) = 0) :
    (∑ i : Fin n, f i) = ∑ α : Fin (n - 1), f (sphereIdx α) := by
  rw [sum_fin_eq_sum_sphere_add_radial hn f, hf, add_zero]

end FrameIndices

/-! ### 2. Cartan Endomorphism and Cartan-Type $1$-Form Trace -/

section CartanEndomorphism

variable {n : ℕ}

/-- Frame-component characterization of a Cartan endomorphism $H_{ij\gamma}$ (`0 < n`): symmetric
in $(i, j)$, symmetric across sphere indices $(\alpha, \beta)$ in the first and third slots, and
vanishing radially ($H_{nj\gamma} = 0$). -/
def IsCartanEndomorphism (hn : 0 < n) (H : Fin n → Fin n → Fin (n - 1) → ℝ) : Prop :=
  (∀ i j γ, H i j γ = H j i γ) ∧
  (∀ α j β, H (sphereIdx α) j β = H (sphereIdx β) j α) ∧
  (∀ j γ, H (radialIdx hn) j γ = 0)

@[simp, grind =]
theorem isCartanEndomorphism_iff (hn : 0 < n) (H : Fin n → Fin n → Fin (n - 1) → ℝ) :
    IsCartanEndomorphism hn H ↔
      (∀ i j γ, H i j γ = H j i γ) ∧
      (∀ α j β, H (sphereIdx α) j β = H (sphereIdx β) j α) ∧
      (∀ j γ, H (radialIdx hn) j γ = 0) := Iff.rfl

section IsCartanEndomorphismAPI

variable {hn : 0 < n} {H : Fin n → Fin n → Fin (n - 1) → ℝ}

/-- Symmetry in the first two horizontal indices of a Cartan endomorphism. -/
theorem IsCartanEndomorphism.symm (hH : IsCartanEndomorphism hn H)
    (i j : Fin n) (γ : Fin (n - 1)) : H i j γ = H j i γ := hH.1 i j γ

/-- Symmetry between the first (sphere) index and vertical index of a Cartan endomorphism. -/
theorem IsCartanEndomorphism.symm_sphere_left (hH : IsCartanEndomorphism hn H)
    (α : Fin (n - 1)) (j : Fin n) (β : Fin (n - 1)) :
    H (sphereIdx α) j β = H (sphereIdx β) j α := hH.2.1 α j β

/-- Symmetry between the second (sphere) index and vertical index of a Cartan endomorphism. -/
theorem IsCartanEndomorphism.symm_sphere_right (hH : IsCartanEndomorphism hn H)
    (i : Fin n) (α β : Fin (n - 1)) : H i (sphereIdx α) β = H i (sphereIdx β) α := by
  rw [hH.symm i (sphereIdx α) β, hH.symm_sphere_left α i β, hH.symm (sphereIdx β) i α]

/-- Radial vanishing in the first horizontal index of a Cartan endomorphism. -/
theorem IsCartanEndomorphism.radial_left (hH : IsCartanEndomorphism hn H)
    (j : Fin n) (γ : Fin (n - 1)) : H (radialIdx hn) j γ = 0 := hH.2.2 j γ

/-- Radial vanishing in the second horizontal index of a Cartan endomorphism. -/
theorem IsCartanEndomorphism.radial_right (hH : IsCartanEndomorphism hn H)
    (i : Fin n) (γ : Fin (n - 1)) : H i (radialIdx hn) γ = 0 := by
  rw [hH.symm i (radialIdx hn) γ, hH.radial_left i γ]

/-- Negation preserves `IsCartanEndomorphism`. -/
theorem IsCartanEndomorphism.neg (hH : IsCartanEndomorphism hn H) :
    IsCartanEndomorphism hn (fun i j γ ↦ -H i j γ) :=
  ⟨fun i j γ ↦ congrArg Neg.neg (hH.symm i j γ),
   fun α j β ↦ congrArg Neg.neg (hH.symm_sphere_left α j β),
   fun j γ ↦ by simp [hH.radial_left j γ]⟩

/-- Addition preserves `IsCartanEndomorphism`. -/
theorem IsCartanEndomorphism.add {H₂ : Fin n → Fin n → Fin (n - 1) → ℝ}
    (hH : IsCartanEndomorphism hn H) (hH₂ : IsCartanEndomorphism hn H₂) :
    IsCartanEndomorphism hn (fun i j γ ↦ H i j γ + H₂ i j γ) :=
  ⟨fun i j γ ↦ congrArg₂ (· + ·) (hH.symm i j γ) (hH₂.symm i j γ),
   fun α j β ↦ congrArg₂ (· + ·) (hH.symm_sphere_left α j β) (hH₂.symm_sphere_left α j β),
   fun j γ ↦ by simp [hH.radial_left, hH₂.radial_left]⟩

/-- Scalar multiplication preserves `IsCartanEndomorphism`. -/
theorem IsCartanEndomorphism.smul (hH : IsCartanEndomorphism hn H) (c : ℝ) :
    IsCartanEndomorphism hn (fun i j γ ↦ c * H i j γ) :=
  ⟨fun i j γ ↦ congrArg (c * ·) (hH.symm i j γ),
   fun α j β ↦ congrArg (c * ·) (hH.symm_sphere_left α j β),
   fun j γ ↦ by simp [hH.radial_left]⟩

end IsCartanEndomorphismAPI

/-- The zero tensor is a Cartan endomorphism. -/
theorem isCartanEndomorphism_zero (hn : 0 < n) :
    IsCartanEndomorphism hn (fun _ _ _ ↦ (0 : ℝ)) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Component $\eta_\gamma = \mathrm{tr}[H_\gamma] = \sum_{i=1}^n H_{ii\gamma}$ of the Cartan-type
$1$-form $\eta = \mathrm{tr}[H]$. -/
def cartanEndoTrace (H : Fin n → Fin n → Fin (n - 1) → ℝ) (γ : Fin (n - 1)) : ℝ :=
  ∑ i : Fin n, H i i γ

/-- Definitional formula for `FinslerGeometry.cartanEndoTrace`. -/
theorem cartanEndoTrace_def (H : Fin n → Fin n → Fin (n - 1) → ℝ) :
    cartanEndoTrace H = fun γ ↦ ∑ i : Fin n, H i i γ := rfl

@[simp, grind =]
theorem cartanEndoTrace_apply (H : Fin n → Fin n → Fin (n - 1) → ℝ) (γ : Fin (n - 1)) :
    cartanEndoTrace H γ = ∑ i : Fin n, H i i γ := rfl

/-- The Cartan-type trace of the zero tensor vanishes identically. -/
theorem cartanEndoTrace_zero (γ : Fin (n - 1)) :
    cartanEndoTrace (fun _ _ _ ↦ (0 : ℝ)) γ = 0 := by simp [cartanEndoTrace]

/-- Negation law for the Cartan-type trace: $\mathrm{tr}[-H] = -\mathrm{tr}[H]$. -/
theorem cartanEndoTrace_neg (H : Fin n → Fin n → Fin (n - 1) → ℝ) (γ : Fin (n - 1)) :
    cartanEndoTrace (fun i j δ ↦ -H i j δ) γ = -cartanEndoTrace H γ := by
  simp [cartanEndoTrace, Finset.sum_neg_distrib]

/-- Additivity of the Cartan-type trace. -/
theorem cartanEndoTrace_add (H₁ H₂ : Fin n → Fin n → Fin (n - 1) → ℝ) (γ : Fin (n - 1)) :
    cartanEndoTrace (fun i j δ ↦ H₁ i j δ + H₂ i j δ) γ =
      cartanEndoTrace H₁ γ + cartanEndoTrace H₂ γ := by
  simp [cartanEndoTrace, Finset.sum_add_distrib]

/-- Scalar homogeneity of the Cartan-type trace. -/
theorem cartanEndoTrace_smul (c : ℝ) (H : Fin n → Fin n → Fin (n - 1) → ℝ) (γ : Fin (n - 1)) :
    cartanEndoTrace (fun i j δ ↦ c * H i j δ) γ = c * cartanEndoTrace H γ := by
  simp [cartanEndoTrace, Finset.mul_sum]

/-- For a Cartan endomorphism $H$, the radial term $H_{nn\gamma}$ vanishes, so
$\eta_\gamma = \sum_{\alpha=1}^{n-1} H_{\alpha\alpha\gamma}$. -/
theorem cartanEndoTrace_eq_sum_sphere {hn : 0 < n} {H : Fin n → Fin n → Fin (n - 1) → ℝ}
    (hH : IsCartanEndomorphism hn H) (γ : Fin (n - 1)) :
    cartanEndoTrace H γ = ∑ α : Fin (n - 1), H (sphereIdx α) (sphereIdx α) γ :=
  sum_fin_eq_sum_sphere_of_radial_eq_zero hn (hH.radial_left (radialIdx hn) γ)

/-- Relation between the Cartan-type trace $\eta_\gamma = \sum_i H_{ii\gamma}$ and the classical
Cartan $1$-form coefficient $I_\gamma = \sum_i A_{ii\gamma}$ under $H_{ij\gamma} = -A_{ij\gamma}$:
$\eta_\gamma = -I_\gamma$ and $I_\gamma = -\eta_\gamma$. -/
theorem cartanEndoTrace_eq_neg_classical {H A : Fin n → Fin n → Fin (n - 1) → ℝ}
    (hHA : ∀ i j γ, H i j γ = -A i j γ) (γ : Fin (n - 1)) :
    cartanEndoTrace H γ = -cartanEndoTrace A γ ∧ cartanEndoTrace A γ = -cartanEndoTrace H γ := by
  have h1 : cartanEndoTrace H γ = -cartanEndoTrace A γ := by
    simp only [cartanEndoTrace_apply, hHA, Finset.sum_neg_distrib]
  exact ⟨h1, by linarith⟩

/-- The Cartan-type trace vanishes iff the classical Cartan trace (opposite sign) vanishes. -/
theorem cartanEndoTrace_eq_zero_iff_neg (H : Fin n → Fin n → Fin (n - 1) → ℝ) :
    cartanEndoTrace H = 0 ↔ cartanEndoTrace (fun i j γ ↦ -H i j γ) = 0 := by
  constructor <;> intro h <;> ext γ
  · rw [cartanEndoTrace_neg, congrFun h γ]; simp
  · have hγ := congrFun h γ
    rw [cartanEndoTrace_neg] at hγ
    simpa using neg_eq_zero.mp hγ

end CartanEndomorphism

/-! ### 3. Bott–Chern Connection and Cartan Connection -/

section Connection

/-- Horizontal and vertical frame components of a linear connection on $H(SM)$ in an adapted
orthonormal frame: `horiz i j k` $= \omega^i_j(\mathbf{e}_k)$ and
`vert i j γ` $= \omega^i_j(\mathbf{e}_{n+\gamma})$ (upper index `i`, lower index `j`). -/
@[ext]
structure BottChernConnection (n : ℕ) where
  /-- Horizontal connection coefficients $\omega^i_j(\mathbf{e}_k)$. -/
  horiz : Fin n → Fin n → Fin n → ℝ
  /-- Vertical connection coefficients $\omega^i_j(\mathbf{e}_{n+\gamma})$. -/
  vert : Fin n → Fin n → Fin (n - 1) → ℝ

/-- The flat (identically zero) connection in frame coordinates. -/
def BottChernConnection.zero (n : ℕ) : BottChernConnection n := ⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ 0⟩

/-- Definitional formula for `BottChernConnection.zero`. -/
theorem BottChernConnection.zero_def (n : ℕ) :
    BottChernConnection.zero n = ⟨fun _ _ _ ↦ 0, fun _ _ _ ↦ 0⟩ := rfl

variable {n : ℕ}

@[simp, grind =]
theorem BottChernConnection.zero_horiz (i j k : Fin n) :
    (BottChernConnection.zero n).horiz i j k = 0 := rfl

@[simp, grind =]
theorem BottChernConnection.zero_vert (i j : Fin n) (γ : Fin (n - 1)) :
    (BottChernConnection.zero n).vert i j γ = 0 := rfl

/-- Torsion-freeness $d\omega^i = \sum_j \omega^j \wedge \omega^i_j$ in frame components:
$\omega^i_j(\mathbf{e}_k) - \omega^i_k(\mathbf{e}_j) = d\omega^i(\mathbf{e}_j, \mathbf{e}_k)$ and
$\omega^i_j(\mathbf{e}_{n+\gamma}) = d\omega^i(\mathbf{e}_j, \mathbf{e}_{n+\gamma})$. -/
def IsTorsionFree (conn : BottChernConnection n)
    (dωHH : Fin n → Fin n → Fin n → ℝ) (dωHV : Fin n → Fin n → Fin (n - 1) → ℝ) : Prop :=
  (∀ i j k, conn.horiz i j k - conn.horiz i k j = dωHH i j k) ∧
  (∀ i j γ, conn.vert i j γ = dωHV i j γ)

@[simp, grind =]
theorem isTorsionFree_iff (conn : BottChernConnection n)
    (dωHH : Fin n → Fin n → Fin n → ℝ) (dωHV : Fin n → Fin n → Fin (n - 1) → ℝ) :
    IsTorsionFree conn dωHH dωHV ↔
      (∀ i j k, conn.horiz i j k - conn.horiz i k j = dωHH i j k) ∧
      (∀ i j γ, conn.vert i j γ = dωHV i j γ) := Iff.rfl

/-- Almost metric compatibility $\omega^i_j + \omega^j_i = -2 H_{ij\gamma}\omega^{n+\gamma}$. -/
def IsAlmostMetricCompatible (conn : BottChernConnection n)
    (H : Fin n → Fin n → Fin (n - 1) → ℝ) : Prop :=
  (∀ i j k, conn.horiz i j k + conn.horiz j i k = 0) ∧
  (∀ i j γ, conn.vert i j γ + conn.vert j i γ = -2 * H i j γ)

@[simp, grind =]
theorem isAlmostMetricCompatible_iff (conn : BottChernConnection n)
    (H : Fin n → Fin n → Fin (n - 1) → ℝ) :
    IsAlmostMetricCompatible conn H ↔
      (∀ i j k, conn.horiz i j k + conn.horiz j i k = 0) ∧
      (∀ i j γ, conn.vert i j γ + conn.vert j i γ = -2 * H i j γ) := Iff.rfl

/-- Full metric compatibility $\omega^i_j + \omega^j_i = 0$ on horizontal and vertical vectors. -/
def IsMetricCompatible (conn : BottChernConnection n) : Prop :=
  (∀ i j k, conn.horiz i j k + conn.horiz j i k = 0) ∧
  (∀ i j γ, conn.vert i j γ + conn.vert j i γ = 0)

@[simp, grind =]
theorem isMetricCompatible_iff (conn : BottChernConnection n) :
    IsMetricCompatible conn ↔
      (∀ i j k, conn.horiz i j k + conn.horiz j i k = 0) ∧
      (∀ i j γ, conn.vert i j γ + conn.vert j i γ = 0) := Iff.rfl

/-- Full metric compatibility is almost metric compatibility for $H = 0$. -/
theorem isMetricCompatible_iff_isAlmostMetricCompatible_zero (conn : BottChernConnection n) :
    IsMetricCompatible conn ↔ IsAlmostMetricCompatible conn (fun _ _ _ ↦ 0) := by
  simp [IsMetricCompatible, IsAlmostMetricCompatible]

/-- Bott–Chern connection structure equations: torsion-freeness and almost metric compatibility. -/
def IsBottChern (conn : BottChernConnection n)
    (dωHH : Fin n → Fin n → Fin n → ℝ) (dωHV : Fin n → Fin n → Fin (n - 1) → ℝ)
    (H : Fin n → Fin n → Fin (n - 1) → ℝ) : Prop :=
  IsTorsionFree conn dωHH dωHV ∧ IsAlmostMetricCompatible conn H

@[simp, grind =]
theorem isBottChern_iff (conn : BottChernConnection n)
    (dωHH : Fin n → Fin n → Fin n → ℝ) (dωHV : Fin n → Fin n → Fin (n - 1) → ℝ)
    (H : Fin n → Fin n → Fin (n - 1) → ℝ) :
    IsBottChern conn dωHH dωHV H ↔
      IsTorsionFree conn dωHH dωHV ∧ IsAlmostMetricCompatible conn H := Iff.rfl

/-- Explicit Koszul construction of the Bott–Chern connection from `dωHH` and `dωHV`. -/
noncomputable def BottChernConnection.koszul
    (dωHH : Fin n → Fin n → Fin n → ℝ) (dωHV : Fin n → Fin n → Fin (n - 1) → ℝ) :
    BottChernConnection n :=
  ⟨fun i j k ↦ (1 / 2 : ℝ) * (dωHH i j k + dωHH j k i - dωHH k i j), dωHV⟩

/-- Definitional formula for `BottChernConnection.koszul`. -/
theorem BottChernConnection.koszul_def
    (dωHH : Fin n → Fin n → Fin n → ℝ) (dωHV : Fin n → Fin n → Fin (n - 1) → ℝ) :
    BottChernConnection.koszul dωHH dωHV =
      ⟨fun i j k ↦ (1 / 2 : ℝ) * (dωHH i j k + dωHH j k i - dωHH k i j), dωHV⟩ := rfl

@[simp, grind =]
theorem BottChernConnection.koszul_horiz
    (dωHH : Fin n → Fin n → Fin n → ℝ) (dωHV : Fin n → Fin n → Fin (n - 1) → ℝ)
    (i j k : Fin n) :
    (BottChernConnection.koszul dωHH dωHV).horiz i j k =
      (1 / 2 : ℝ) * (dωHH i j k + dωHH j k i - dωHH k i j) := rfl

@[simp, grind =]
theorem BottChernConnection.koszul_vert
    (dωHH : Fin n → Fin n → Fin n → ℝ) (dωHV : Fin n → Fin n → Fin (n - 1) → ℝ)
    (i j : Fin n) (γ : Fin (n - 1)) :
    (BottChernConnection.koszul dωHH dωHV).vert i j γ = dωHV i j γ := rfl

section BottChernExistenceUniqueness

variable {dωHH : Fin n → Fin n → Fin n → ℝ} {dωHV H : Fin n → Fin n → Fin (n - 1) → ℝ}

/-- Horizontal components of any Bott–Chern connection are uniquely given by the Koszul formula
$\omega^i_j(\mathbf{e}_k) = \frac{1}{2}(d\omega^i(\mathbf{e}_j, \mathbf{e}_k) +
d\omega^j(\mathbf{e}_k, \mathbf{e}_i) - d\omega^k(\mathbf{e}_i, \mathbf{e}_j))$. -/
theorem BottChernConnection.horiz_eq_koszul {conn : BottChernConnection n}
    (hbc : IsBottChern conn dωHH dωHV H) (i j k : Fin n) :
    conn.horiz i j k = (1 / 2 : ℝ) * (dωHH i j k + dωHH j k i - dωHH k i j) := by
  linarith [hbc.1.1 i j k, hbc.1.1 j k i, hbc.1.1 k i j,
    hbc.2.1 i j k, hbc.2.1 i k j, hbc.2.1 j k i]

/-- Uniqueness of the Bott–Chern connection for fixed `(dωHH, dωHV, H)`. -/
theorem BottChernConnection.unique {conn₁ conn₂ : BottChernConnection n}
    (h₁ : IsBottChern conn₁ dωHH dωHV H) (h₂ : IsBottChern conn₂ dωHH dωHV H) :
    conn₁ = conn₂ := by
  ext i j k
  · rw [BottChernConnection.horiz_eq_koszul h₁ i j k,
      BottChernConnection.horiz_eq_koszul h₂ i j k]
  · rw [h₁.1.2 i j k, h₂.1.2 i j k]

/-- Existence of the Bott–Chern connection via `BottChernConnection.koszul` under skew-symmetry
of `dωHH` in its last two indices and `dωHV i j γ + dωHV j i γ = -2 * H i j γ`. -/
theorem BottChernConnection.isBottChern_koszul
    (hdHH : ∀ i j k, dωHH i j k = -dωHH i k j)
    (hdHV : ∀ i j γ, dωHV i j γ + dωHV j i γ = -2 * H i j γ) :
    IsBottChern (BottChernConnection.koszul dωHH dωHV) dωHH dωHV H := by
  refine ⟨⟨fun i j k ↦ ?_, fun _ _ _ ↦ rfl⟩, ⟨fun i j k ↦ ?_, hdHV⟩⟩
  · simp only [BottChernConnection.koszul_horiz]
    linarith [hdHH i j k, hdHH j k i, hdHH k i j]
  · simp only [BottChernConnection.koszul_horiz]
    linarith [hdHH i j k, hdHH j k i, hdHH k i j]

/-- Existence and uniqueness of the Bott–Chern connection for compatible structure data. -/
theorem existsUnique_isBottChern
    (hdHH : ∀ i j k, dωHH i j k = -dωHH i k j)
    (hdHV : ∀ i j γ, dωHV i j γ + dωHV j i γ = -2 * H i j γ) :
    ∃! conn : BottChernConnection n, IsBottChern conn dωHH dωHV H :=
  ⟨BottChernConnection.koszul dωHH dωHV,
   BottChernConnection.isBottChern_koszul hdHH hdHV,
   fun _ hc ↦ BottChernConnection.unique hc (BottChernConnection.isBottChern_koszul hdHH hdHV)⟩

end BottChernExistenceUniqueness

/-- The Cartan connection $\widehat{\nabla}^{\mathrm{BC}} = \nabla^{\mathrm{BC}} + H$ with
$\widehat{\omega}^i_j = \omega^i_j + H_{ij\gamma}\omega^{n+\gamma}$. -/
def cartanConnection (conn : BottChernConnection n)
    (H : Fin n → Fin n → Fin (n - 1) → ℝ) : BottChernConnection n :=
  ⟨conn.horiz, fun i j γ ↦ conn.vert i j γ + H i j γ⟩

/-- Definitional formula for `FinslerGeometry.cartanConnection`. -/
theorem cartanConnection_def (conn : BottChernConnection n)
    (H : Fin n → Fin n → Fin (n - 1) → ℝ) :
    cartanConnection conn H = ⟨conn.horiz, fun i j γ ↦ conn.vert i j γ + H i j γ⟩ := rfl

@[simp, grind =]
theorem cartanConnection_horiz (conn : BottChernConnection n)
    (H : Fin n → Fin n → Fin (n - 1) → ℝ) (i j k : Fin n) :
    (cartanConnection conn H).horiz i j k = conn.horiz i j k := rfl

@[simp, grind =]
theorem cartanConnection_vert (conn : BottChernConnection n)
    (H : Fin n → Fin n → Fin (n - 1) → ℝ) (i j : Fin n) (γ : Fin (n - 1)) :
    (cartanConnection conn H).vert i j γ = conn.vert i j γ + H i j γ := rfl

section AlmostMetricAPI

variable {conn : BottChernConnection n} {H : Fin n → Fin n → Fin (n - 1) → ℝ}

/-- Diagonal horizontal components $\omega^i_i(\mathbf{e}_k) = 0$ under almost metric
compatibility. -/
theorem IsAlmostMetricCompatible.horiz_diag_eq_zero (hm : IsAlmostMetricCompatible conn H)
    (i k : Fin n) : conn.horiz i i k = 0 := by linarith [hm.1 i i k]

/-- Diagonal vertical components $\omega^i_i(\mathbf{e}_{n+\gamma}) = -H_{ii\gamma}$ under almost
metric compatibility. -/
theorem IsAlmostMetricCompatible.vert_diag_eq_neg (hm : IsAlmostMetricCompatible conn H)
    (i : Fin n) (γ : Fin (n - 1)) : conn.vert i i γ = -H i i γ := by linarith [hm.2 i i γ]

/-- Vertical trace identity $\sum_{i=1}^n \omega^i_i(\mathbf{e}_{n+\gamma}) = -\eta_\gamma$. -/
theorem IsAlmostMetricCompatible.sum_vert_diag (hm : IsAlmostMetricCompatible conn H)
    (γ : Fin (n - 1)) : (∑ i : Fin n, conn.vert i i γ) = -cartanEndoTrace H γ := by
  simp only [cartanEndoTrace_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hm.vert_diag_eq_neg i γ

/-- For almost metric-compatible `conn` and symmetric `H`, the Cartan connection
`cartanConnection conn H` is fully metric compatible (skew-symmetric in both horizontal and
vertical parts). -/
theorem cartanConnection_isSkewSymm (hm : IsAlmostMetricCompatible conn H)
    (hHsymm : ∀ i j γ, H i j γ = H j i γ) : IsMetricCompatible (cartanConnection conn H) := by
  refine ⟨hm.1, fun i j γ ↦ ?_⟩
  simp only [cartanConnection_vert]
  linarith [hm.2 i j γ, hHsymm i j γ]

/-- Radial horizontal diagonal vanishing $\omega^n_n(\mathbf{e}_k) = 0$. -/
theorem IsAlmostMetricCompatible.horiz_radial_diag (hn : 0 < n)
    (hm : IsAlmostMetricCompatible conn H) (k : Fin n) :
    conn.horiz (radialIdx hn) (radialIdx hn) k = 0 := hm.horiz_diag_eq_zero (radialIdx hn) k

/-- Radial vertical diagonal vanishing $\omega^n_n(\mathbf{e}_{n+\gamma}) = 0$ for a Cartan
endomorphism $H$. -/
theorem IsAlmostMetricCompatible.vert_radial_diag {hn : 0 < n}
    (hm : IsAlmostMetricCompatible conn H) (hH : IsCartanEndomorphism hn H) (γ : Fin (n - 1)) :
    conn.vert (radialIdx hn) (radialIdx hn) γ = 0 := by
  rw [hm.vert_diag_eq_neg (radialIdx hn) γ, hH.radial_left (radialIdx hn) γ, neg_zero]

/-- Skew-symmetry $\omega^n_j(\mathbf{e}_k) = -\omega^j_n(\mathbf{e}_k)$ of radial horizontal
components. -/
theorem IsAlmostMetricCompatible.horiz_radial_skew (hn : 0 < n)
    (hm : IsAlmostMetricCompatible conn H) (j k : Fin n) :
    conn.horiz (radialIdx hn) j k = -conn.horiz j (radialIdx hn) k := by
  linarith [hm.1 (radialIdx hn) j k]

/-- Skew-symmetry $\omega^n_j(\mathbf{e}_{n+\gamma}) = -\omega^j_n(\mathbf{e}_{n+\gamma})$ of
radial vertical components when $H$ is a Cartan endomorphism. -/
theorem IsAlmostMetricCompatible.vert_radial_skew {hn : 0 < n}
    (hm : IsAlmostMetricCompatible conn H) (hH : IsCartanEndomorphism hn H)
    (j : Fin n) (γ : Fin (n - 1)) :
    conn.vert (radialIdx hn) j γ = -conn.vert j (radialIdx hn) γ := by
  linarith [hm.2 (radialIdx hn) j γ, hH.radial_left j γ]

/-- Under the Hilbert-form identity $d\omega^n(\mathbf{e}_\alpha, \mathbf{e}_{n+\gamma}) =
\delta_{\alpha\gamma}$ and `IsCartanEndomorphism hn H`, a Bott–Chern connection satisfies
$\omega^n_\alpha(\mathbf{e}_{n+\gamma}) = \delta_{\alpha\gamma}$ and
$\omega^\alpha_n(\mathbf{e}_{n+\gamma}) = -\delta_{\alpha\gamma}$. -/
theorem IsBottChern.vert_sphere_radial_of_hilbert {hn : 0 < n}
    {dωHH : Fin n → Fin n → Fin n → ℝ} {dωHV : Fin n → Fin n → Fin (n - 1) → ℝ}
    (hbc : IsBottChern conn dωHH dωHV H) (hH : IsCartanEndomorphism hn H)
    (hhilb : ∀ α γ, dωHV (radialIdx hn) (sphereIdx α) γ = if α = γ then 1 else 0)
    (α γ : Fin (n - 1)) :
    conn.vert (radialIdx hn) (sphereIdx α) γ = (if α = γ then 1 else 0) ∧
    conn.vert (sphereIdx α) (radialIdx hn) γ = -(if α = γ then 1 else 0) := by
  have h1 : conn.vert (radialIdx hn) (sphereIdx α) γ = if α = γ then 1 else 0 := by
    rw [hbc.1.2 (radialIdx hn) (sphereIdx α) γ, hhilb α γ]
  exact ⟨h1, by linarith [hbc.2.vert_radial_skew hH (sphereIdx α) γ]⟩

end AlmostMetricAPI

end Connection

/-! ### 4. Bott–Chern Curvature, Bianchi Identities, Landsberg and Berwald Tensors -/

section Curvature

/-- Horizontal Chern–Riemann curvature `R i j k l` $= R^i_{j\,kl}$ and mixed horizontal-vertical
Chern–Minkowski curvature `P i j k γ` $= P^i_{j\,k\gamma}$ of a Bott–Chern connection in an
adapted orthonormal frame (the vertical-vertical curvature $Q$ vanishes identically). -/
@[ext]
structure BottChernCurvature (n : ℕ) where
  /-- Horizontal Chern–Riemann curvature components $R^i_{j\,kl}$. -/
  R : Fin n → Fin n → Fin n → Fin n → ℝ
  /-- Mixed horizontal-vertical Chern–Minkowski curvature components $P^i_{j\,k\gamma}$. -/
  P : Fin n → Fin n → Fin n → Fin (n - 1) → ℝ

/-- The identically zero curvature tensor. -/
def BottChernCurvature.zero (n : ℕ) : BottChernCurvature n :=
  ⟨fun _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩

/-- Definitional formula for `BottChernCurvature.zero`. -/
theorem BottChernCurvature.zero_def (n : ℕ) :
    BottChernCurvature.zero n = ⟨fun _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩ := rfl

variable {n : ℕ}

@[simp, grind =]
theorem BottChernCurvature.zero_R (i j k l : Fin n) :
    (BottChernCurvature.zero n).R i j k l = 0 := rfl

@[simp, grind =]
theorem BottChernCurvature.zero_P (i j k : Fin n) (γ : Fin (n - 1)) :
    (BottChernCurvature.zero n).P i j k γ = 0 := rfl

/-- Skew-symmetry $R^i_{j\,kl} = -R^i_{j\,lk}$ in the last two indices. -/
def IsRSkewInLastTwo (curv : BottChernCurvature n) : Prop :=
  ∀ i j k l, curv.R i j k l = -curv.R i j l k

@[simp, grind =]
theorem isRSkewInLastTwo_iff (curv : BottChernCurvature n) :
    IsRSkewInLastTwo curv ↔ ∀ i j k l, curv.R i j k l = -curv.R i j l k := Iff.rfl

/-- First Bianchi identities: cyclic sum $R^i_{j\,kl} + R^i_{k\,lj} + R^i_{l\,jk} = 0$ and
symmetry $P^i_{j\,k\gamma} = P^i_{k\,j\gamma}$. -/
def SatisfiesFirstBianchi (curv : BottChernCurvature n) : Prop :=
  (∀ i j k l, curv.R i j k l + curv.R i k l j + curv.R i l j k = 0) ∧
  (∀ i j k γ, curv.P i j k γ = curv.P i k j γ)

@[simp, grind =]
theorem satisfiesFirstBianchi_iff (curv : BottChernCurvature n) :
    SatisfiesFirstBianchi curv ↔
      (∀ i j k l, curv.R i j k l + curv.R i k l j + curv.R i l j k = 0) ∧
      (∀ i j k γ, curv.P i j k γ = curv.P i k j γ) := Iff.rfl

/-- Cyclic algebraic Bianchi identity for `curv.R`. -/
theorem SatisfiesFirstBianchi.R_cyclic {curv : BottChernCurvature n}
    (h1 : SatisfiesFirstBianchi curv) (i j k l : Fin n) :
    curv.R i j k l + curv.R i k l j + curv.R i l j k = 0 := h1.1 i j k l

/-- Symmetry $P^i_{j\,k\gamma} = P^i_{k\,j\gamma}$ in the two lower horizontal indices. -/
theorem SatisfiesFirstBianchi.P_symm {curv : BottChernCurvature n}
    (h1 : SatisfiesFirstBianchi curv) (i j k : Fin n) (γ : Fin (n - 1)) :
    curv.P i j k γ = curv.P i k j γ := h1.2 i j k γ

/-- Second Bianchi identities induced by almost metric compatibility (`covH i j γ k` denotes
$H_{ij\gamma|k}$):
- $R^i_{j\,kl} + R^j_{i\,kl} = 2 \sum_\gamma H_{ij\gamma} R^\gamma_{n\,kl}$,
- $P^i_{j\,k\gamma} + P^j_{i\,k\gamma} = -2 H_{ij\gamma|k} +
  2 \sum_\beta H_{ij\beta} P^\beta_{n\,k\gamma}$. -/
def SatisfiesSecondBianchi (hn : 0 < n) (curv : BottChernCurvature n)
    (H : Fin n → Fin n → Fin (n - 1) → ℝ)
    (covH : Fin n → Fin n → Fin (n - 1) → Fin n → ℝ) : Prop :=
  (∀ i j k l, curv.R i j k l + curv.R j i k l =
    2 * ∑ γ : Fin (n - 1), H i j γ * curv.R (sphereIdx γ) (radialIdx hn) k l) ∧
  (∀ i j k γ, curv.P i j k γ + curv.P j i k γ =
    -2 * covH i j γ k +
      2 * ∑ β : Fin (n - 1), H i j β * curv.P (sphereIdx β) (radialIdx hn) k γ)

@[simp, grind =]
theorem satisfiesSecondBianchi_iff (hn : 0 < n) (curv : BottChernCurvature n)
    (H : Fin n → Fin n → Fin (n - 1) → ℝ)
    (covH : Fin n → Fin n → Fin (n - 1) → Fin n → ℝ) :
    SatisfiesSecondBianchi hn curv H covH ↔
      (∀ i j k l, curv.R i j k l + curv.R j i k l =
        2 * ∑ γ : Fin (n - 1), H i j γ * curv.R (sphereIdx γ) (radialIdx hn) k l) ∧
      (∀ i j k γ, curv.P i j k γ + curv.P j i k γ =
        -2 * covH i j γ k +
          2 * ∑ β : Fin (n - 1), H i j β * curv.P (sphereIdx β) (radialIdx hn) k γ) := Iff.rfl

/-- Components $L^i_{k\gamma} = P^i_{n\,k\gamma}$ of the Landsberg curvature tensor. -/
def landsbergTensor (hn : 0 < n) (curv : BottChernCurvature n)
    (i k : Fin n) (γ : Fin (n - 1)) : ℝ := curv.P i (radialIdx hn) k γ

/-- Definitional formula for `FinslerGeometry.landsbergTensor`. -/
theorem landsbergTensor_def (hn : 0 < n) (curv : BottChernCurvature n) :
    landsbergTensor hn curv = fun i k γ ↦ curv.P i (radialIdx hn) k γ := rfl

@[simp, grind =]
theorem landsbergTensor_apply (hn : 0 < n) (curv : BottChernCurvature n)
    (i k : Fin n) (γ : Fin (n - 1)) :
    landsbergTensor hn curv i k γ = curv.P i (radialIdx hn) k γ := rfl

/-- Components $\mathbf{J}_\gamma = \sum_{i=1}^n L^i_{i\gamma}$ of the mean Landsberg
curvature. -/
def meanLandsberg (hn : 0 < n) (curv : BottChernCurvature n) (γ : Fin (n - 1)) : ℝ :=
  ∑ i : Fin n, landsbergTensor hn curv i i γ

/-- Definitional formula for `FinslerGeometry.meanLandsberg`. -/
theorem meanLandsberg_def (hn : 0 < n) (curv : BottChernCurvature n) :
    meanLandsberg hn curv = fun γ ↦ ∑ i : Fin n, landsbergTensor hn curv i i γ := rfl

@[simp, grind =]
theorem meanLandsberg_apply (hn : 0 < n) (curv : BottChernCurvature n) (γ : Fin (n - 1)) :
    meanLandsberg hn curv γ = ∑ i : Fin n, landsbergTensor hn curv i i γ := rfl

/-- Berwald condition: vanishing of the Chern–Minkowski curvature $P = 0$. -/
def IsBerwald (curv : BottChernCurvature n) : Prop := ∀ i j k γ, curv.P i j k γ = 0

@[simp, grind =]
theorem isBerwald_iff (curv : BottChernCurvature n) :
    IsBerwald curv ↔ ∀ i j k γ, curv.P i j k γ = 0 := Iff.rfl

/-- Landsberg condition: vanishing of the Landsberg curvature $L^i_{k\gamma} = 0$. -/
def IsLandsberg (hn : 0 < n) (curv : BottChernCurvature n) : Prop :=
  ∀ i k γ, landsbergTensor hn curv i k γ = 0

@[simp, grind =]
theorem isLandsberg_iff (hn : 0 < n) (curv : BottChernCurvature n) :
    IsLandsberg hn curv ↔ ∀ i k γ, landsbergTensor hn curv i k γ = 0 := Iff.rfl

/-- Weak Landsberg condition: vanishing of the mean Landsberg curvature $\mathbf{J}_\gamma = 0$. -/
def IsWeakLandsberg (hn : 0 < n) (curv : BottChernCurvature n) : Prop :=
  ∀ γ, meanLandsberg hn curv γ = 0

@[simp, grind =]
theorem isWeakLandsberg_iff (hn : 0 < n) (curv : BottChernCurvature n) :
    IsWeakLandsberg hn curv ↔ ∀ γ, meanLandsberg hn curv γ = 0 := Iff.rfl

/-- Every Berwald curvature is Landsberg. -/
theorem IsBerwald.isLandsberg (hn : 0 < n) {curv : BottChernCurvature n}
    (hb : IsBerwald curv) : IsLandsberg hn curv := fun i k γ ↦ hb i (radialIdx hn) k γ

/-- Every Landsberg curvature is weak Landsberg. -/
theorem IsLandsberg.isWeakLandsberg {hn : 0 < n} {curv : BottChernCurvature n}
    (hl : IsLandsberg hn curv) : IsWeakLandsberg hn curv := fun γ ↦ by
  simp only [meanLandsberg_apply]
  exact Finset.sum_eq_zero fun i _ ↦ hl i i γ

/-- By the first Bianchi symmetry $P^i_{i\,n\gamma} = P^i_{n\,i\gamma}$, the radial trace of $P$
equals the mean Landsberg curvature $\mathbf{J}_\gamma$. -/
theorem sum_P_diag_radial_eq_meanLandsberg (hn : 0 < n) {curv : BottChernCurvature n}
    (h1 : SatisfiesFirstBianchi curv) (γ : Fin (n - 1)) :
    (∑ i : Fin n, curv.P i i (radialIdx hn) γ) = meanLandsberg hn curv γ := by
  simp only [meanLandsberg_apply, landsbergTensor_apply]
  exact Finset.sum_congr rfl fun i _ ↦ h1.P_symm i i (radialIdx hn) γ

/-- By the first Bianchi symmetry, the two horizontal traces of `curv.P` coincide. -/
theorem trace_P_swap_eq {curv : BottChernCurvature n} (h1 : SatisfiesFirstBianchi curv)
    (k : Fin n) (γ : Fin (n - 1)) :
    (∑ i : Fin n, curv.P i k i γ) = ∑ i : Fin n, curv.P i i k γ :=
  Finset.sum_congr rfl fun i _ ↦ h1.P_symm i k i γ

/-- If `curv.R` is skew-symmetric in its first two indices, its trace $\sum_i R^i_{i\,kl}$
vanishes. -/
theorem trace_R_eq_zero_of_skew {curv : BottChernCurvature n} {k l : Fin n}
    (hskew : ∀ i j, curv.R i j k l + curv.R j i k l = 0) :
    (∑ i : Fin n, curv.R i i k l) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by linarith [hskew i i]

section BianchiConsequences

variable {hn : 0 < n} {curv : BottChernCurvature n}
variable {H : Fin n → Fin n → Fin (n - 1) → ℝ}
variable {covH : Fin n → Fin n → Fin (n - 1) → Fin n → ℝ}

/-- Horizontal second Bianchi symmetry relation for $R^i_{j\,kl} + R^j_{i\,kl}$. -/
theorem SatisfiesSecondBianchi.R_add_symm (h2 : SatisfiesSecondBianchi hn curv H covH)
    (i j k l : Fin n) :
    curv.R i j k l + curv.R j i k l =
      2 * ∑ γ : Fin (n - 1), H i j γ * curv.R (sphereIdx γ) (radialIdx hn) k l := h2.1 i j k l

/-- Mixed second Bianchi symmetry relation for $P^i_{j\,k\gamma} + P^j_{i\,k\gamma}$. -/
theorem SatisfiesSecondBianchi.P_add_symm (h2 : SatisfiesSecondBianchi hn curv H covH)
    (i j k : Fin n) (γ : Fin (n - 1)) :
    curv.P i j k γ + curv.P j i k γ =
      -2 * covH i j γ k +
        2 * ∑ β : Fin (n - 1), H i j β * curv.P (sphereIdx β) (radialIdx hn) k γ := h2.2 i j k γ

/-- Symmetry $H_{ij\gamma|k} = H_{ji\gamma|k}$ follows from the mixed second Bianchi identity and
symmetry of $H$ in its first two indices. -/
theorem SatisfiesSecondBianchi.covH_symm (h2 : SatisfiesSecondBianchi hn curv H covH)
    (hHsymm : ∀ i j γ, H i j γ = H j i γ) (i j : Fin n) (γ : Fin (n - 1)) (k : Fin n) :
    covH i j γ k = covH j i γ k := by
  have hij := h2.P_add_symm i j k γ
  have hji := h2.P_add_symm j i k γ
  have hsum : (∑ β : Fin (n - 1), H i j β * curv.P (sphereIdx β) (radialIdx hn) k γ) =
      ∑ β : Fin (n - 1), H j i β * curv.P (sphereIdx β) (radialIdx hn) k γ :=
    Finset.sum_congr rfl fun β _ ↦ by rw [hHsymm i j β]
  linarith

/-- Christoffel-type cyclic combination solving for $P^i_{j\,k\gamma}$ from the first and second
Bianchi identities. -/
theorem BottChernCurvature.P_eq_christoffel_combination
    (h1 : SatisfiesFirstBianchi curv) (h2 : SatisfiesSecondBianchi hn curv H covH)
    (i j k : Fin n) (γ : Fin (n - 1)) :
    curv.P i j k γ =
      -covH i j γ k - covH k i γ j + covH j k γ i
        + (∑ β : Fin (n - 1), H i j β * curv.P (sphereIdx β) (radialIdx hn) k γ)
        + (∑ β : Fin (n - 1), H k i β * curv.P (sphereIdx β) (radialIdx hn) j γ)
        - (∑ β : Fin (n - 1), H j k β * curv.P (sphereIdx β) (radialIdx hn) i γ) := by
  linarith [h2.P_add_symm i j k γ, h2.P_add_symm k i j γ, h2.P_add_symm j k i γ,
    h1.P_symm i j k γ, h1.P_symm j i k γ, h1.P_symm k i j γ]

/-- Vanishing of the doubly radial component $P^n_{n\,k\gamma} = 0$. -/
theorem BottChernCurvature.P_radial_radial_eq_zero
    (h2 : SatisfiesSecondBianchi hn curv H covH) (hH : IsCartanEndomorphism hn H)
    (hcovRad : ∀ j γ k, covH (radialIdx hn) j γ k = 0) (k : Fin n) (γ : Fin (n - 1)) :
    curv.P (radialIdx hn) (radialIdx hn) k γ = 0 := by
  have h := h2.P_add_symm (radialIdx hn) (radialIdx hn) k γ
  simp only [hcovRad, hH.radial_left, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at h
  linarith

/-- Radial skew-symmetry $P^i_{n\,k\gamma} = -P^n_{i\,k\gamma}$. -/
theorem BottChernCurvature.P_radial_skew
    (h2 : SatisfiesSecondBianchi hn curv H covH) (hH : IsCartanEndomorphism hn H)
    (hcovRad : ∀ j γ k, covH (radialIdx hn) j γ k = 0) (i k : Fin n) (γ : Fin (n - 1)) :
    curv.P i (radialIdx hn) k γ = -curv.P (radialIdx hn) i k γ := by
  have h := h2.P_add_symm i (radialIdx hn) k γ
  have hcr : covH i (radialIdx hn) γ k = 0 := by
    rw [h2.covH_symm hH.symm i (radialIdx hn) γ k, hcovRad]
  simp only [hcr, hH.radial_right, zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at h
  linarith

/-- Symmetry $P^i_{n\,k\gamma} = P^k_{n\,i\gamma}$ of the Landsberg components. -/
theorem BottChernCurvature.P_radial_symm
    (h1 : SatisfiesFirstBianchi curv) (h2 : SatisfiesSecondBianchi hn curv H covH)
    (hH : IsCartanEndomorphism hn H) (hcovRad : ∀ j γ k, covH (radialIdx hn) j γ k = 0)
    (i k : Fin n) (γ : Fin (n - 1)) :
    curv.P i (radialIdx hn) k γ = curv.P k (radialIdx hn) i γ := by
  rw [curv.P_radial_skew h2 hH hcovRad i k γ, h1.P_symm (radialIdx hn) i k γ,
    ← curv.P_radial_skew h2 hH hcovRad k i γ]

/-- Vanishing of the radial-horizontal mixed curvature $P^i_{n\,n\gamma} = 0$. -/
theorem BottChernCurvature.P_radial_right_eq_zero
    (h1 : SatisfiesFirstBianchi curv) (h2 : SatisfiesSecondBianchi hn curv H covH)
    (hH : IsCartanEndomorphism hn H) (hcovRad : ∀ j γ k, covH (radialIdx hn) j γ k = 0)
    (i : Fin n) (γ : Fin (n - 1)) :
    curv.P i (radialIdx hn) (radialIdx hn) γ = 0 := by
  rw [curv.P_radial_skew h2 hH hcovRad i (radialIdx hn) γ,
    h1.P_symm (radialIdx hn) i (radialIdx hn) γ,
    curv.P_radial_radial_eq_zero h2 hH hcovRad i γ, neg_zero]

/-- Radial Chern–Minkowski curvature identity $P^i_{n\,k\gamma} = -H_{ki\gamma|n}$. -/
theorem BottChernCurvature.P_radial_eq_covH_radial
    (h1 : SatisfiesFirstBianchi curv) (h2 : SatisfiesSecondBianchi hn curv H covH)
    (hH : IsCartanEndomorphism hn H) (hcovRad : ∀ j γ k, covH (radialIdx hn) j γ k = 0)
    (i k : Fin n) (γ : Fin (n - 1)) :
    curv.P i (radialIdx hn) k γ = -covH k i γ (radialIdx hn) := by
  have hcomb := curv.P_eq_christoffel_combination h1 h2 i (radialIdx hn) k γ
  have hcr : covH i (radialIdx hn) γ k = 0 := by
    rw [h2.covH_symm hH.symm i (radialIdx hn) γ k, hcovRad]
  have hPrr : ∀ β : Fin (n - 1), curv.P (sphereIdx β) (radialIdx hn) (radialIdx hn) γ = 0 :=
    fun β ↦ curv.P_radial_right_eq_zero h1 h2 hH hcovRad (sphereIdx β) γ
  simp only [hcr, hcovRad, hH.radial_left, hH.radial_right, hPrr, zero_mul, mul_zero,
    Finset.sum_const_zero] at hcomb
  linarith

/-- Explicit formula for $P^i_{j\,k\gamma}$ in terms of $H$ and $H_{ab\gamma|c}$:
$$P^i_{j\,k\gamma} = -\sum_\beta H_{ij\beta} H_{k\beta\gamma|n}
  - \sum_\beta H_{ki\beta} H_{j\beta\gamma|n} + \sum_\beta H_{jk\beta} H_{i\beta\gamma|n}
  - H_{ij\gamma|k} - H_{ki\gamma|j} + H_{jk\gamma|i}.$$ -/
theorem BottChernCurvature.P_eq_covH_formula
    (h1 : SatisfiesFirstBianchi curv) (h2 : SatisfiesSecondBianchi hn curv H covH)
    (hH : IsCartanEndomorphism hn H) (hcovRad : ∀ j γ k, covH (radialIdx hn) j γ k = 0)
    (i j k : Fin n) (γ : Fin (n - 1)) :
    curv.P i j k γ =
      -(∑ β : Fin (n - 1), H i j β * covH k (sphereIdx β) γ (radialIdx hn))
        - (∑ β : Fin (n - 1), H k i β * covH j (sphereIdx β) γ (radialIdx hn))
        + (∑ β : Fin (n - 1), H j k β * covH i (sphereIdx β) γ (radialIdx hn))
        - covH i j γ k - covH k i γ j + covH j k γ i := by
  have hcomb := curv.P_eq_christoffel_combination h1 h2 i j k γ
  have hrad : ∀ (m : Fin n) (β : Fin (n - 1)),
      curv.P (sphereIdx β) (radialIdx hn) m γ = -covH m (sphereIdx β) γ (radialIdx hn) :=
    fun m β ↦ curv.P_radial_eq_covH_radial h1 h2 hH hcovRad (sphereIdx β) m γ
  simp only [hrad, mul_neg, Finset.sum_neg_distrib] at hcomb
  linarith

/-- Under the second Bianchi identity with `IsCartanEndomorphism` and radially vanishing `covH`,
the mean Landsberg trace reduces to the tangential sphere sum
$\mathbf{J}_\gamma = \sum_{\alpha=1}^{n-1} L^\alpha_{\alpha\gamma}$. -/
theorem meanLandsberg_eq_sum_sphere
    (h2 : SatisfiesSecondBianchi hn curv H covH) (hH : IsCartanEndomorphism hn H)
    (hcovRad : ∀ j γ k, covH (radialIdx hn) j γ k = 0) (γ : Fin (n - 1)) :
    meanLandsberg hn curv γ =
      ∑ α : Fin (n - 1), landsbergTensor hn curv (sphereIdx α) (sphereIdx α) γ :=
  sum_fin_eq_sum_sphere_of_radial_eq_zero hn
    (curv.P_radial_radial_eq_zero h2 hH hcovRad (radialIdx hn) γ)

/-- For a Landsberg curvature satisfying the first and second Bianchi identities,
$P^i_{j\,k\gamma} = -H_{ij\gamma|k} - H_{ki\gamma|j} + H_{jk\gamma|i}$. -/
theorem P_eq_of_isLandsberg
    (h1 : SatisfiesFirstBianchi curv) (h2 : SatisfiesSecondBianchi hn curv H covH)
    (hl : IsLandsberg hn curv) (i j k : Fin n) (γ : Fin (n - 1)) :
    curv.P i j k γ = -covH i j γ k - covH k i γ j + covH j k γ i := by
  have hcomb := curv.P_eq_christoffel_combination h1 h2 i j k γ
  have hzero : ∀ (m : Fin n) (β : Fin (n - 1)), curv.P (sphereIdx β) (radialIdx hn) m γ = 0 :=
    fun m β ↦ hl (sphereIdx β) m γ
  simp only [hzero, mul_zero, Finset.sum_const_zero] at hcomb
  linarith

/-- Trace identity $\sum_i P^i_{i\,k\gamma} = -\sum_i H_{ii\gamma|k} +
\sum_\beta \eta_\beta L^\beta_{k\gamma}$ from the second Bianchi identity. -/
theorem trace_P_eq (h2 : SatisfiesSecondBianchi hn curv H covH) (k : Fin n) (γ : Fin (n - 1)) :
    (∑ i : Fin n, curv.P i i k γ) =
      -(∑ i : Fin n, covH i i γ k) +
        ∑ β : Fin (n - 1), cartanEndoTrace H β * landsbergTensor hn curv (sphereIdx β) k γ := by
  have hdiag : ∀ i : Fin n, curv.P i i k γ =
      -covH i i γ k + ∑ β : Fin (n - 1), H i i β * landsbergTensor hn curv (sphereIdx β) k γ := by
    intro i
    have hi := h2.P_add_symm i i k γ
    simp only [landsbergTensor_apply]
    linarith
  simp_rw [hdiag, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [cartanEndoTrace_apply, Finset.sum_mul]

/-- For a Landsberg curvature satisfying the second Bianchi identity,
$\sum_i P^i_{i\,k\gamma} = -\sum_i H_{ii\gamma|k}$. -/
theorem trace_P_eq_neg_trace_covH_of_isLandsberg
    (h2 : SatisfiesSecondBianchi hn curv H covH) (hl : IsLandsberg hn curv)
    (k : Fin n) (γ : Fin (n - 1)) :
    (∑ i : Fin n, curv.P i i k γ) = -∑ i : Fin n, covH i i γ k := by
  rw [trace_P_eq h2 k γ]
  have hzero : (∑ β : Fin (n - 1),
      cartanEndoTrace H β * landsbergTensor hn curv (sphereIdx β) k γ) = 0 :=
    Finset.sum_eq_zero fun β _ ↦ by rw [hl (sphereIdx β) k γ, mul_zero]
  rw [hzero, add_zero]

/-- Landsberg characterization: under the Bianchi identities, `IsLandsberg hn curv` holds iff
$H_{ki\gamma|n} = 0$ identically. -/
theorem isLandsberg_iff_covH_radial_eq_zero
    (h1 : SatisfiesFirstBianchi curv) (h2 : SatisfiesSecondBianchi hn curv H covH)
    (hH : IsCartanEndomorphism hn H) (hcovRad : ∀ j γ k, covH (radialIdx hn) j γ k = 0) :
    IsLandsberg hn curv ↔ ∀ i k γ, covH k i γ (radialIdx hn) = 0 := by
  simp only [isLandsberg_iff, landsbergTensor_apply,
    curv.P_radial_eq_covH_radial h1 h2 hH hcovRad, neg_eq_zero]

/-- Berwald characterization: under the Bianchi identities, `IsBerwald curv` holds iff
$H_{ij\gamma|k} = 0$ identically. -/
theorem isBerwald_iff_covH_eq_zero
    (h1 : SatisfiesFirstBianchi curv) (h2 : SatisfiesSecondBianchi hn curv H covH)
    (hH : IsCartanEndomorphism hn H) (hcovRad : ∀ j γ k, covH (radialIdx hn) j γ k = 0) :
    IsBerwald curv ↔ ∀ i j γ k, covH i j γ k = 0 := by
  constructor
  · intro hb i j γ k
    have hp := h2.P_add_symm i j k γ
    simp only [isBerwald_iff] at hb
    simp only [hb, mul_zero, Finset.sum_const_zero, add_zero] at hp
    linarith
  · intro hcov i j k γ
    rw [curv.P_eq_covH_formula h1 h2 hH hcovRad i j k γ]
    simp only [hcov, mul_zero, Finset.sum_const_zero, neg_zero, sub_zero, add_zero]

/-- Trace identity $\sum_i R^i_{i\,kl} = \sum_\gamma \eta_\gamma R^\gamma_{n\,kl}$ from the
second Bianchi identity. -/
theorem trace_R_eq_cartanEndoTrace_mul_R
    (h2 : SatisfiesSecondBianchi hn curv H covH) (k l : Fin n) :
    (∑ i : Fin n, curv.R i i k l) =
      ∑ γ : Fin (n - 1), cartanEndoTrace H γ * curv.R (sphereIdx γ) (radialIdx hn) k l := by
  have hdiag : ∀ i : Fin n, curv.R i i k l =
      ∑ γ : Fin (n - 1), H i i γ * curv.R (sphereIdx γ) (radialIdx hn) k l := fun i ↦ by
    linarith [h2.R_add_symm i i k l]
  simp_rw [hdiag]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [cartanEndoTrace_apply, Finset.sum_mul]

end BianchiConsequences

end Curvature

/-! ### 5. Non-Vacuity and Separating Witnesses -/

section Witnesses

private theorem three_pos : (0 : ℕ) < 3 := by decide

private def v0 : Fin (3 - 1) := ⟨0, by decide⟩

private def v1 : Fin (3 - 1) := ⟨1, by decide⟩

private def sampleCartanH : Fin 3 → Fin 3 → Fin (3 - 1) → ℝ :=
  fun i j γ ↦ if i = sphereIdx v0 ∧ j = sphereIdx v0 ∧ γ = v0 then 1 else 0

private theorem isCartanEndomorphism_sampleCartanH :
    IsCartanEndomorphism three_pos sampleCartanH := by
  refine ⟨fun i j γ ↦ ?_, fun α j β ↦ ?_, fun j γ ↦ ?_⟩
  · by_cases hi : i = sphereIdx v0 <;> by_cases hj : j = sphereIdx v0 <;>
      simp [sampleCartanH, hi, hj]
  · by_cases hα : α = v0 <;> by_cases hβ : β = v0 <;> by_cases hj : j = sphereIdx v0 <;>
      simp [sampleCartanH, hα, hβ, hj]
  · simp [sampleCartanH, radialIdx_ne_sphereIdx three_pos]

/-- Positive non-vacuity witness on `n = 3`: the flat zero connection and zero curvature satisfy
all structure, Bianchi, Berwald, Landsberg, and weak Landsberg predicates simultaneously. -/
theorem zero_flat_witness :
    let H : Fin 3 → Fin 3 → Fin (3 - 1) → ℝ := fun _ _ _ ↦ 0
    let covH : Fin 3 → Fin 3 → Fin (3 - 1) → Fin 3 → ℝ := fun _ _ _ _ ↦ 0
    IsCartanEndomorphism three_pos H ∧
    IsBottChern (BottChernConnection.zero 3) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) H ∧
    IsRSkewInLastTwo (BottChernCurvature.zero 3) ∧
    SatisfiesFirstBianchi (BottChernCurvature.zero 3) ∧
    SatisfiesSecondBianchi three_pos (BottChernCurvature.zero 3) H covH ∧
    IsBerwald (BottChernCurvature.zero 3) ∧
    IsLandsberg three_pos (BottChernCurvature.zero 3) ∧
    IsWeakLandsberg three_pos (BottChernCurvature.zero 3) := by
  refine ⟨isCartanEndomorphism_zero three_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩, ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩⟩
  · intro _ _ _ _; simp
  · exact ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ rfl⟩
  · exact ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  · intro _ _ _ _; rfl
  · intro _ _ _; rfl
  · intro _; simp [meanLandsberg]

/-- Positive witness on `n = 3`: there exists a nonzero Cartan endomorphism with nonzero
Cartan-type trace. -/
theorem exists_nonzero_isCartanEndomorphism :
    ∃ (H : Fin 3 → Fin 3 → Fin (3 - 1) → ℝ) (γ : Fin (3 - 1)),
      IsCartanEndomorphism three_pos H ∧ cartanEndoTrace H γ ≠ 0 := by
  refine ⟨sampleCartanH, v0, isCartanEndomorphism_sampleCartanH, ?_⟩
  rw [cartanEndoTrace_eq_sum_sphere isCartanEndomorphism_sampleCartanH, Fin.sum_univ_two]
  have hv0 : (0 : Fin 2) = v0 := rfl
  have hv1 : (1 : Fin 2) ≠ v0 := by decide
  simp [sampleCartanH, hv0, hv1]

/-- Negative witness: a constant nonzero tensor on `n = 3` fails `IsCartanEndomorphism` because
its radial component does not vanish. -/
theorem exists_not_isCartanEndomorphism :
    ∃ H : Fin 3 → Fin 3 → Fin (3 - 1) → ℝ, ¬ IsCartanEndomorphism three_pos H := by
  refine ⟨fun _ _ _ ↦ 1, fun hH ↦ ?_⟩
  have h0 := hH.radial_left 0 v0
  linarith

/-- Positive witness of a nontrivial Bott–Chern connection on `n = 3` with a nonzero Cartan
endomorphism whose associated Cartan connection is metric compatible. -/
theorem exists_isBottChern_nonzero :
    ∃ (conn : BottChernConnection 3) (dωHH : Fin 3 → Fin 3 → Fin 3 → ℝ)
      (dωHV H : Fin 3 → Fin 3 → Fin (3 - 1) → ℝ),
      IsCartanEndomorphism three_pos H ∧
      IsBottChern conn dωHH dωHV H ∧
      IsMetricCompatible (cartanConnection conn H) ∧
      ∃ i j γ, conn.vert i j γ ≠ 0 := by
  let dωHH : Fin 3 → Fin 3 → Fin 3 → ℝ := fun _ _ _ ↦ 0
  let dωHV : Fin 3 → Fin 3 → Fin (3 - 1) → ℝ := fun i j γ ↦ -sampleCartanH i j γ
  let conn := BottChernConnection.koszul dωHH dωHV
  have hbc : IsBottChern conn dωHH dωHV sampleCartanH :=
    BottChernConnection.isBottChern_koszul (fun _ _ _ ↦ by simp [dωHH])
      (fun i j γ ↦ by simp only [dωHV]; linarith [isCartanEndomorphism_sampleCartanH.symm i j γ])
  refine ⟨conn, dωHH, dωHV, sampleCartanH, isCartanEndomorphism_sampleCartanH, hbc,
    cartanConnection_isSkewSymm hbc.2 isCartanEndomorphism_sampleCartanH.symm,
    sphereIdx v0, sphereIdx v0, v0, ?_⟩
  simp [conn, dωHV, sampleCartanH]

/-- Negative witness on `n = 3`: a constant nonzero connection fails `IsTorsionFree` (for zero
`dωHV`), `IsAlmostMetricCompatible` (for zero `H`), `IsMetricCompatible`, and `IsBottChern`. -/
theorem exists_not_isBottChern :
    ∃ conn : BottChernConnection 3,
      ¬ IsTorsionFree conn (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) ∧
      ¬ IsAlmostMetricCompatible conn (fun _ _ _ ↦ 0) ∧
      ¬ IsMetricCompatible conn ∧
      ¬ IsBottChern conn (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  let conn : BottChernConnection 3 := ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ 1⟩
  refine ⟨conn, ?_, ?_, ?_, ?_⟩
  · intro htf; linarith [htf.2 0 0 v0]
  · intro hm; linarith [hm.1 0 0 0]
  · intro hm; linarith [hm.1 0 0 0]
  · intro hbc; linarith [hbc.2.1 0 0 0]

/-- Separating witness on `n = 3`: a curvature satisfying first and second Bianchi identities
that is Landsberg yet not Berwald (`IsLandsberg` is strictly weaker than `IsBerwald`). -/
theorem exists_landsberg_not_berwald :
    ∃ (curv : BottChernCurvature 3) (H : Fin 3 → Fin 3 → Fin (3 - 1) → ℝ)
      (covH : Fin 3 → Fin 3 → Fin (3 - 1) → Fin 3 → ℝ),
      IsRSkewInLastTwo curv ∧ SatisfiesFirstBianchi curv ∧
      SatisfiesSecondBianchi three_pos curv H covH ∧ IsCartanEndomorphism three_pos H ∧
      (∀ j γ k, covH (radialIdx three_pos) j γ k = 0) ∧
      IsLandsberg three_pos curv ∧ ¬ IsBerwald curv := by
  let P0 : Fin 3 → Fin 3 → Fin 3 → Fin (3 - 1) → ℝ :=
    fun i j k γ ↦ if i = sphereIdx v0 ∧ j = sphereIdx v0 ∧ k = sphereIdx v0 ∧ γ = v0 then 1 else 0
  let curv : BottChernCurvature 3 := ⟨fun _ _ _ _ ↦ 0, P0⟩
  let H : Fin 3 → Fin 3 → Fin (3 - 1) → ℝ := fun _ _ _ ↦ 0
  let covH : Fin 3 → Fin 3 → Fin (3 - 1) → Fin 3 → ℝ := fun i j γ k ↦ -P0 i j k γ
  refine ⟨curv, H, covH, fun _ _ _ _ ↦ by simp [curv], ?_, ?_, isCartanEndomorphism_zero three_pos,
    fun j γ k ↦ by simp [covH, P0, radialIdx_ne_sphereIdx three_pos],
    fun i k γ ↦ by simp [landsbergTensor, curv, P0, radialIdx_ne_sphereIdx three_pos], ?_⟩
  · refine ⟨fun _ _ _ _ ↦ by simp [curv], fun i j k γ ↦ ?_⟩
    by_cases hi : i = sphereIdx v0 <;> by_cases hj : j = sphereIdx v0 <;>
      by_cases hk : k = sphereIdx v0 <;> simp [curv, P0, hi, hj, hk]
  · refine ⟨fun _ _ _ _ ↦ by simp [curv, H], fun i j k γ ↦ ?_⟩
    have hsym : P0 j i k γ = P0 i j k γ := by
      by_cases hi : i = sphereIdx v0 <;> by_cases hj : j = sphereIdx v0 <;>
        by_cases hk : k = sphereIdx v0 <;> simp [P0, hi, hj, hk]
    simp only [curv, H, covH, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, hsym]
    linarith
  · intro hb
    have h0 := hb (sphereIdx v0) (sphereIdx v0) (sphereIdx v0) v0
    simp [curv, P0] at h0

/-- Separating witness on `n = 3`: a curvature that is weak Landsberg yet not Landsberg
(`IsWeakLandsberg` is strictly weaker than `IsLandsberg`). -/
theorem exists_weakLandsberg_not_landsberg :
    ∃ curv : BottChernCurvature 3,
      IsWeakLandsberg three_pos curv ∧ ¬ IsLandsberg three_pos curv := by
  let P1 : Fin 3 → Fin 3 → Fin 3 → Fin (3 - 1) → ℝ := fun i j k _ ↦
    if i = sphereIdx v0 ∧ j = radialIdx three_pos ∧ k = sphereIdx v0 then 1
    else if i = sphereIdx v1 ∧ j = radialIdx three_pos ∧ k = sphereIdx v1 then -1
    else 0
  let curv : BottChernCurvature 3 := ⟨fun _ _ _ _ ↦ 0, P1⟩
  refine ⟨curv, fun γ ↦ ?_, fun hl ↦ ?_⟩
  · rw [meanLandsberg_apply, sum_fin_eq_sum_sphere_add_radial three_pos, Fin.sum_univ_two]
    have hv0 : (0 : Fin 2) = v0 := rfl
    have hv1 : (1 : Fin 2) = v1 := rfl
    have hne10 : sphereIdx v1 ≠ sphereIdx v0 := by decide
    have hne20 : radialIdx three_pos ≠ sphereIdx v0 := radialIdx_ne_sphereIdx three_pos v0
    have hne21 : radialIdx three_pos ≠ sphereIdx v1 := radialIdx_ne_sphereIdx three_pos v1
    simp [landsbergTensor, curv, P1, hv0, hv1, hne10, hne20, hne21]
  · have h0 := hl (sphereIdx v0) (sphereIdx v0) v0
    simp [landsbergTensor, curv, P1] at h0

/-- Negative witness: a non-symmetric Chern–Minkowski tensor on `n = 3` fails the first Bianchi
identity. -/
theorem exists_not_satisfiesFirstBianchi :
    ∃ curv : BottChernCurvature 3, ¬ SatisfiesFirstBianchi curv := by
  let curv : BottChernCurvature 3 :=
    ⟨fun _ _ _ _ ↦ 0, fun _ j k _ ↦ if j = 0 ∧ k = 1 then 1 else 0⟩
  refine ⟨curv, fun h1 ↦ ?_⟩
  have hsym := h1.P_symm 0 0 1 v0
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  simp [curv, h01] at hsym

/-- Negative witness: a constant nonzero curvature on `n = 3` with zero `H` and `covH` fails
`IsRSkewInLastTwo`, `SatisfiesSecondBianchi`, and `IsWeakLandsberg`. -/
theorem exists_not_satisfiesSecondBianchi :
    ∃ (curv : BottChernCurvature 3) (H : Fin 3 → Fin 3 → Fin (3 - 1) → ℝ)
      (covH : Fin 3 → Fin 3 → Fin (3 - 1) → Fin 3 → ℝ),
      ¬ IsRSkewInLastTwo curv ∧
      ¬ SatisfiesSecondBianchi three_pos curv H covH ∧
      ¬ IsWeakLandsberg three_pos curv := by
  refine ⟨⟨fun _ _ _ _ ↦ 1, fun _ _ _ _ ↦ 1⟩, fun _ _ _ ↦ 0, fun _ _ _ _ ↦ 0, ?_, ?_, ?_⟩
  · intro hsk; linarith [hsk 0 0 0 0]
  · intro h2
    have h0 := h2.R_add_symm 0 0 0 0
    simp only [zero_mul, Finset.sum_const_zero, mul_zero] at h0
    linarith
  · intro hwl
    have h0 := hwl v0
    simp [meanLandsberg, landsbergTensor] at h0

end Witnesses

end FinslerGeometry
