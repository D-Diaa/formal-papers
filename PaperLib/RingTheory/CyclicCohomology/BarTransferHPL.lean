module

public import PaperLib.Algebra.Homology.LinearContraction
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Homology.Contraction.Linear.Normalization
public import TauCeti.Algebra.Homology.SquareZero

import Mathlib.Tactic.Abel

/-!
# Transferred BV Differentials, Horizontal Bar Connections, and Formal Bar Transport

This module develops two reusable homological transfer bridges built directly on
`TauCeti.LinearSpecialContraction`:

1. **Transferred BV / Periodic Differential Without Infinite Series**
   (`LinearSpecialContraction.transferredBV`, `LinearSpecialContraction.transferPeriodic`,
   `LinearSpecialContraction.transferPeriodicCompare`,
   `LinearSpecialContraction.transferPeriodicCompareHomologyEquiv`):
   given any special contraction `(I, Π, h)` of `(B, b)` onto `(K, δ)` with `b² = 0`, an
   anticommuting square-zero operator `Δ` on `K` (`δ² = 0`, `Δ² = 0`, `δ Δ + Δ δ = 0`), and a
   scalar `u`, sets `Δ_B = I Δ Π`, `d_B = -b + u • Δ_B`, `d_K = -δ + u • Δ`, `H = -h` and
   establishes a `LinearSpecialContraction` of `(B, d_B)` onto `(K, d_K)` with zero perturbation
   series (`Δ_B ∘ h = 0` and `h ∘ Δ_B = 0`), together with homotopy-equivalence comparison between
   any two contractions onto `(K, δ)`.
2. **Horizontal Connection Correction `∇_B = ∇_B⁰ + H E` and Formal Bar Transport**
   (`IsCovariantDeriv`, `LinearSpecialContraction.uncorrectedConn`,
   `LinearSpecialContraction.connDefect`, `LinearSpecialContraction.horizontalConn`,
   `LinearSpecialContraction.isCovariantDeriv_horizontalConn`,
   `LinearSpecialContraction.horizontalConn_comm_dB`,
   `LinearSpecialContraction.horizontalConn_comp_incl`,
   `LinearSpecialContraction.proj_comp_horizontalConn`, `formalBarTransport`,
   `formalBarTransportInv`, `formalBarTransportHomologyEquiv`):
   given a base derivation `D : Derivation k R₀ R₀` with covariant derivatives `dBConn` on `B` and
   `connK` on `K` satisfying `[connK, d_K] = 0`, defines `∇_B⁰ = I connK Π + Q dBConn Q`,
   `E = [∇_B⁰, d_B]`, and `∇_B = ∇_B⁰ + H E`, proving the Leibniz rule, `E I = 0`, `Π E = 0`,
   `Q E = E`, `d_B E + E d_B = 0`, `[∇_B, d_B] = 0`, `∇_B I = I connK`, `Π ∇_B = connK Π`, and
   deducing formal bar transport `𝒯 = Iₜ T Π₀`, `𝒮 = I₀ T⁻¹ Πₜ` with `d_{B,t} 𝒯 = 𝒯 d_{B,0}`,
   `∇_{B,t} 𝒯 = 𝒯 ∂₀`, and `𝒮 𝒯 = I₀ Π₀`.

## Main declarations

* `TauCeti.zeroDiffHomologyEquiv`.
* `TauCeti.LinearSpecialContraction.transferredBV`,
  `TauCeti.LinearSpecialContraction.transferPeriodic`,
  `TauCeti.LinearSpecialContraction.transferPeriodicCompare`,
  `TauCeti.LinearSpecialContraction.transferPeriodicCompareHomologyEquiv`.
* `TauCeti.IsCovariantDeriv`, `TauCeti.covariantCommutator`,
  `TauCeti.LinearSpecialContraction.complProj`,
  `TauCeti.LinearSpecialContraction.uncorrectedConn`,
  `TauCeti.LinearSpecialContraction.connDefect`,
  `TauCeti.LinearSpecialContraction.horizontalConn`,
  `TauCeti.LinearSpecialContraction.isCovariantDeriv_horizontalConn`,
  `TauCeti.LinearSpecialContraction.horizontalConn_comm_dB`,
  `TauCeti.LinearSpecialContraction.horizontalConn_comp_incl`,
  `TauCeti.LinearSpecialContraction.proj_comp_horizontalConn`,
  `TauCeti.formalBarTransport`, `TauCeti.formalBarTransportInv`,
  `TauCeti.formalBarTransportHomologyEquiv`.
* Positive and negative `[Nontrivial]` witnesses:
  `TauCeti.exists_nontrivial_transferPeriodic_witness`,
  `TauCeti.horizontalConn_comm_dB_counterexample`.
-/

@[expose] public section

noncomputable section

namespace TauCeti

/-! ### 1. Zero-Differential Homology Equivalence -/

/-- The homology of the zero differential on `J` is canonically `R`-linearly equivalent to `J`. -/
def zeroDiffHomologyEquiv (R J : Type*) [Ring R] [AddCommGroup J] [Module R J] :
    (0 : Module.End R J).homology (by ext; simp) ≃ₗ[R] J :=
  (Submodule.quotEquivOfEqBot _ (by
      ext z
      simp)).trans
    (LinearEquiv.ofTop _ (LinearMap.ker_zero (R := R) (M := J) (M₂ := J)))

/-! ### 2. Transferred BV / Periodic Differential Without Infinite Series -/

section TransferredBV

variable {R B K : Type*} [CommRing R] [AddCommGroup B] [Module R B]
  [AddCommGroup K] [Module R K]
  {b : Module.End R B} {δ : Module.End R K}

/-- The transferred BV operator `Δ_B := I ∘ Δ ∘ Π` on `B` induced by a special contraction `c`
and an endomorphism `Δ` on `K`. -/
def LinearSpecialContraction.transferredBV (c : LinearSpecialContraction b δ)
    (Δ : Module.End R K) : Module.End R B :=
  c.incl ∘ₗ Δ ∘ₗ c.proj

theorem LinearSpecialContraction.transferredBV_def (c : LinearSpecialContraction b δ)
    (Δ : Module.End R K) :
    c.transferredBV Δ = c.incl ∘ₗ Δ ∘ₗ c.proj := rfl

@[simp, grind =]
theorem LinearSpecialContraction.transferredBV_comp_incl (c : LinearSpecialContraction b δ)
    (Δ : Module.End R K) :
    c.transferredBV Δ ∘ₗ c.incl = c.incl ∘ₗ Δ := by
  rw [transferredBV_def, LinearMap.comp_assoc, LinearMap.comp_assoc, c.proj_comp_incl,
    LinearMap.comp_id]

@[simp, grind =]
theorem LinearSpecialContraction.proj_comp_transferredBV (c : LinearSpecialContraction b δ)
    (Δ : Module.End R K) :
    c.proj ∘ₗ c.transferredBV Δ = Δ ∘ₗ c.proj := by
  rw [transferredBV_def, ← LinearMap.comp_assoc, c.proj_comp_incl, LinearMap.id_comp]

@[simp, grind =]
theorem LinearSpecialContraction.transferredBV_comp_homotopy (c : LinearSpecialContraction b δ)
    (Δ : Module.End R K) :
    c.transferredBV Δ ∘ₗ c.homotopy = 0 := by
  rw [transferredBV_def, LinearMap.comp_assoc, LinearMap.comp_assoc, c.proj_comp_homotopy,
    LinearMap.comp_zero, LinearMap.comp_zero]

@[simp, grind =]
theorem LinearSpecialContraction.homotopy_comp_transferredBV (c : LinearSpecialContraction b δ)
    (Δ : Module.End R K) :
    c.homotopy ∘ₗ c.transferredBV Δ = 0 := by
  rw [transferredBV_def, ← LinearMap.comp_assoc, c.homotopy_comp_incl, LinearMap.zero_comp]

/-- If `Δ² = 0`, then `Δ_B = I Δ Π` squares to zero. -/
theorem LinearSpecialContraction.transferredBV_comp_self (c : LinearSpecialContraction b δ)
    {Δ : Module.End R K} (hΔ : Δ ∘ₗ Δ = 0) :
    c.transferredBV Δ ∘ₗ c.transferredBV Δ = 0 := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, transferredBV_def]
  have hpi : c.proj (c.incl (Δ (c.proj x))) = Δ (c.proj x) :=
    LinearMap.congr_fun c.proj_comp_incl _
  have h0 : Δ (Δ (c.proj x)) = 0 := LinearMap.congr_fun hΔ (c.proj x)
  rw [hpi, h0, map_zero]

/-- If `δ Δ + Δ δ = 0`, then `b Δ_B + Δ_B b = 0`. -/
theorem LinearSpecialContraction.diff_comp_transferredBV_add (c : LinearSpecialContraction b δ)
    {Δ : Module.End R K} (hanti : δ ∘ₗ Δ + Δ ∘ₗ δ = 0) :
    b ∘ₗ c.transferredBV Δ + c.transferredBV Δ ∘ₗ b = 0 := by
  ext x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, transferredBV_def]
  have h1 : b (c.incl (Δ (c.proj x))) = c.incl (δ (Δ (c.proj x))) :=
    LinearMap.congr_fun c.dM_comp_incl _
  have h2 : c.proj (b x) = δ (c.proj x) := LinearMap.congr_fun c.proj_comp_dM x
  have h0 : δ (Δ (c.proj x)) + Δ (δ (c.proj x)) = 0 := LinearMap.congr_fun hanti (c.proj x)
  rw [h1, h2, ← map_add, h0, map_zero]

/-- The periodic / BV-deformed differential `d_B := -b + u • Δ_B` squares to zero whenever
`b² = 0`, `Δ² = 0`, and `δ Δ + Δ δ = 0`. -/
theorem LinearSpecialContraction.neg_diff_add_smul_transferredBV_sq
    (c : LinearSpecialContraction b δ) {Δ : Module.End R K} (hb : b ∘ₗ b = 0)
    (hΔ : Δ ∘ₗ Δ = 0) (hanti : δ ∘ₗ Δ + Δ ∘ₗ δ = 0) (u : R) :
    (-b + u • c.transferredBV Δ) ∘ₗ (-b + u • c.transferredBV Δ) = 0 := by
  have h1 := c.transferredBV_comp_self hΔ
  have h2 := c.diff_comp_transferredBV_add hanti
  ext x
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, map_add, map_neg, map_smul]
  have hbx : b (b x) = 0 := LinearMap.congr_fun hb x
  have h1x : c.transferredBV Δ (c.transferredBV Δ x) = 0 := LinearMap.congr_fun h1 x
  have h2x : b (c.transferredBV Δ x) + c.transferredBV Δ (b x) = 0 := LinearMap.congr_fun h2 x
  rw [hbx, h1x, smul_zero, neg_zero, zero_add, add_zero, ← smul_neg, ← smul_add,
    ← neg_add, add_comm, h2x, neg_zero, smul_zero]

/-- Similarly `d_K := -δ + u • Δ` squares to zero. -/
theorem neg_diff_add_smul_sq {δ Δ : Module.End R K} (hδ : δ ∘ₗ δ = 0)
    (hΔ : Δ ∘ₗ Δ = 0) (hanti : δ ∘ₗ Δ + Δ ∘ₗ δ = 0) (u : R) :
    (-δ + u • Δ) ∘ₗ (-δ + u • Δ) = 0 := by
  ext y
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, map_add, map_neg, map_smul]
  have hδy : δ (δ y) = 0 := LinearMap.congr_fun hδ y
  have hΔy : Δ (Δ y) = 0 := LinearMap.congr_fun hΔ y
  have hay : δ (Δ y) + Δ (δ y) = 0 := LinearMap.congr_fun hanti y
  rw [hδy, hΔy, smul_zero, neg_zero, zero_add, add_zero, ← smul_neg, ← smul_add,
    ← neg_add, add_comm, hay, neg_zero, smul_zero]

/-- **Transferred BV / Periodic Differential Without Infinite Series (`thm:v5-bar-transfer`).**
Because `Δ_B ∘ h = 0` and `h ∘ Δ_B = 0` identically, the homotopy `H = -h` together with the
*unmodified* maps `(I, Π)` forms a `LinearSpecialContraction` from `(B, -b + u • Δ_B)` onto
`(K, -δ + u • Δ)` with zero perturbation series and zero convergence hypotheses. -/
def LinearSpecialContraction.transferPeriodic (c : LinearSpecialContraction b δ)
    (Δ : Module.End R K) (u : R) :
    LinearSpecialContraction (-b + u • c.transferredBV Δ) (-δ + u • Δ) where
  incl := c.incl
  proj := c.proj
  homotopy := -c.homotopy
  dM_comp_incl := by
    simp only [LinearMap.add_comp, LinearMap.neg_comp, LinearMap.smul_comp,
      LinearMap.comp_add, LinearMap.comp_neg, LinearMap.comp_smul,
      c.dM_comp_incl, c.transferredBV_comp_incl]
  proj_comp_dM := by
    simp only [LinearMap.comp_add, LinearMap.comp_neg, LinearMap.comp_smul,
      LinearMap.add_comp, LinearMap.neg_comp, LinearMap.smul_comp,
      c.proj_comp_dM, c.proj_comp_transferredBV]
  proj_comp_incl := c.proj_comp_incl
  dM_comp_homotopy_add_homotopy_comp_dM := by
    simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.neg_comp, LinearMap.comp_neg,
      LinearMap.smul_comp, LinearMap.comp_smul, neg_neg, c.transferredBV_comp_homotopy,
      c.homotopy_comp_transferredBV, smul_zero, neg_zero, add_zero,
      c.dM_comp_homotopy_add_homotopy_comp_dM]
  homotopy_comp_incl := by rw [LinearMap.neg_comp, c.homotopy_comp_incl, neg_zero]
  proj_comp_homotopy := by rw [LinearMap.comp_neg, c.proj_comp_homotopy, neg_zero]
  homotopy_comp_homotopy := by
    rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, c.homotopy_comp_homotopy]

@[simp, grind =]
theorem LinearSpecialContraction.transferPeriodic_incl (c : LinearSpecialContraction b δ)
    (Δ : Module.End R K) (u : R) :
    (c.transferPeriodic Δ u).incl = c.incl := rfl

@[simp, grind =]
theorem LinearSpecialContraction.transferPeriodic_proj (c : LinearSpecialContraction b δ)
    (Δ : Module.End R K) (u : R) :
    (c.transferPeriodic Δ u).proj = c.proj := rfl

@[simp, grind =]
theorem LinearSpecialContraction.transferPeriodic_homotopy (c : LinearSpecialContraction b δ)
    (Δ : Module.End R K) (u : R) :
    (c.transferPeriodic Δ u).homotopy = -c.homotopy := rfl

/-- Comparison chain map `I₂ ∘ Π₁` between the periodic complexes of two special contractions
`c₁, c₂` onto the same target `(K, δ)`. -/
def LinearSpecialContraction.transferPeriodicCompare {B₁ B₂ : Type*}
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
    {b₁ : Module.End R B₁} {b₂ : Module.End R B₂}
    (c₁ : LinearSpecialContraction b₁ δ) (c₂ : LinearSpecialContraction b₂ δ) :
    B₁ →ₗ[R] B₂ :=
  c₂.incl ∘ₗ c₁.proj

theorem LinearSpecialContraction.transferPeriodicCompare_chainMap {B₁ B₂ : Type*}
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
    {b₁ : Module.End R B₁} {b₂ : Module.End R B₂}
    (c₁ : LinearSpecialContraction b₁ δ) (c₂ : LinearSpecialContraction b₂ δ)
    (Δ : Module.End R K) (u : R) :
    c₁.transferPeriodicCompare c₂ ∘ₗ (-b₁ + u • c₁.transferredBV Δ) =
      (-b₂ + u • c₂.transferredBV Δ) ∘ₗ c₁.transferPeriodicCompare c₂ := by
  ext x
  simp only [transferPeriodicCompare, LinearMap.comp_apply]
  have h1 := LinearMap.congr_fun (c₁.transferPeriodic Δ u).proj_comp_dM x
  have h2 := LinearMap.congr_fun (c₂.transferPeriodic Δ u).dM_comp_incl (c₁.proj x)
  simp only [LinearMap.comp_apply, transferPeriodic_proj, transferPeriodic_incl] at h1 h2
  rw [h1, ← h2]

/-- The comparison map `I₂ ∘ Π₁` and its reverse `I₁ ∘ Π₂` are mutually inverse chain homotopy
equivalences: `1 - (I₁ ∘ Π₂) ∘ (I₂ ∘ Π₁) = d₁ H₁ + H₁ d₁`. -/
theorem LinearSpecialContraction.transferPeriodicCompare_comp_symm {B₁ B₂ : Type*}
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
    {b₁ : Module.End R B₁} {b₂ : Module.End R B₂}
    (c₁ : LinearSpecialContraction b₁ δ) (c₂ : LinearSpecialContraction b₂ δ)
    (Δ : Module.End R K) (u : R) :
    LinearMap.id - c₂.transferPeriodicCompare c₁ ∘ₗ c₁.transferPeriodicCompare c₂ =
      (-b₁ + u • c₁.transferredBV Δ) ∘ₗ (-c₁.homotopy) +
        (-c₁.homotopy) ∘ₗ (-b₁ + u • c₁.transferredBV Δ) := by
  have hcomp : c₂.transferPeriodicCompare c₁ ∘ₗ c₁.transferPeriodicCompare c₂ =
      c₁.incl ∘ₗ c₁.proj := by
    ext x
    simp only [transferPeriodicCompare, LinearMap.comp_apply]
    have hpi : c₂.proj (c₂.incl (c₁.proj x)) = c₁.proj x :=
      LinearMap.congr_fun c₂.proj_comp_incl (c₁.proj x)
    rw [hpi]
  rw [hcomp]
  exact ((c₁.transferPeriodic Δ u).dM_comp_homotopy_add_homotopy_comp_dM).symm

/-- Canonical homology isomorphism between any two transferred periodic complexes on `(K, δ, Δ)`. -/
def LinearSpecialContraction.transferPeriodicCompareHomologyEquiv {B₁ B₂ : Type*}
    [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
    {b₁ : Module.End R B₁} {b₂ : Module.End R B₂}
    (c₁ : LinearSpecialContraction b₁ δ) (c₂ : LinearSpecialContraction b₂ δ)
    (Δ : Module.End R K) (u : R)
    (hb₁ : b₁ ∘ₗ b₁ = 0) (hb₂ : b₂ ∘ₗ b₂ = 0)
    (hΔ : Δ ∘ₗ Δ = 0) (hanti : δ ∘ₗ Δ + Δ ∘ₗ δ = 0) :
    (-b₁ + u • c₁.transferredBV Δ).homology
        (c₁.neg_diff_add_smul_transferredBV_sq hb₁ hΔ hanti u) ≃ₗ[R]
      (-b₂ + u • c₂.transferredBV Δ).homology
        (c₂.neg_diff_add_smul_transferredBV_sq hb₂ hΔ hanti u) :=
  ((c₁.transferPeriodic Δ u).toHomologyEquiv
      (c₁.neg_diff_add_smul_transferredBV_sq hb₁ hΔ hanti u)).trans
    ((c₂.transferPeriodic Δ u).toHomologyEquiv
      (c₂.neg_diff_add_smul_transferredBV_sq hb₂ hΔ hanti u)).symm

end TransferredBV

/-! ### 3. Horizontal Connection Correction `∇_B = ∇_B⁰ + H E` and Formal Bar Transport -/

section HorizontalConnection

variable {k R₀ B K : Type*} [CommRing k] [CommRing R₀] [Algebra k R₀]
  [AddCommGroup B] [Module k B] [Module R₀ B] [IsScalarTower k R₀ B]
  [AddCommGroup K] [Module k K] [Module R₀ K] [IsScalarTower k R₀ K]

/-- A `k`-linear operator `conn : Module.End k M` is a covariant derivative along a derivation
`D : Derivation k R₀ R₀` if it satisfies the Leibniz rule `conn (r • x) = D r • x + r • conn x`. -/
def IsCovariantDeriv (D : Derivation k R₀ R₀) {M : Type*} [AddCommGroup M] [Module k M]
    [Module R₀ M] (conn : Module.End k M) : Prop :=
  ∀ (r : R₀) (x : M), conn (r • x) = D r • x + r • conn x

theorem isCovariantDeriv_def (D : Derivation k R₀ R₀) {M : Type*} [AddCommGroup M] [Module k M]
    [Module R₀ M] (conn : Module.End k M) :
    IsCovariantDeriv D conn = ∀ (r : R₀) (x : M), conn (r • x) = D r • x + r • conn x := rfl

/-- The commutator `[conn, f] := conn ∘ f - f ∘ conn` of a covariant derivative `conn` with an
`R₀`-linear endomorphism `f` is `R₀`-linear. -/
def covariantCommutator {D : Derivation k R₀ R₀} {M : Type*} [AddCommGroup M] [Module k M]
    [Module R₀ M] {conn : Module.End k M}
    (hconn : IsCovariantDeriv D conn) (f : Module.End R₀ M) : Module.End R₀ M where
  toFun x := conn (f x) - f (conn x)
  map_add' x y := by simp only [map_add]; abel
  map_smul' r x := by
    simp only [RingHom.id_apply, map_smul, hconn r (f x), hconn r x, map_add, smul_sub]
    abel

@[simp, grind =]
theorem covariantCommutator_apply {D : Derivation k R₀ R₀} {M : Type*} [AddCommGroup M]
    [Module k M] [Module R₀ M] {conn : Module.End k M}
    (hconn : IsCovariantDeriv D conn) (f : Module.End R₀ M) (x : M) :
    covariantCommutator hconn f x = conn (f x) - f (conn x) := rfl

variable {dB : Module.End R₀ B} {dK : Module.End R₀ K}

/-- The complementary idempotent `Q := 1 - I Π` of a special contraction `c`. -/
def LinearSpecialContraction.complProj (c : LinearSpecialContraction dB dK) :
    Module.End R₀ B :=
  LinearMap.id - c.incl ∘ₗ c.proj

@[grind =]
theorem LinearSpecialContraction.complProj_def (c : LinearSpecialContraction dB dK) :
    c.complProj = LinearMap.id - c.incl ∘ₗ c.proj := rfl

@[simp, grind =]
theorem LinearSpecialContraction.complProj_comp_incl (c : LinearSpecialContraction dB dK) :
    c.complProj ∘ₗ c.incl = 0 := by
  rw [complProj_def, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc,
    c.proj_comp_incl, LinearMap.comp_id, sub_self]

@[simp, grind =]
theorem LinearSpecialContraction.proj_comp_complProj (c : LinearSpecialContraction dB dK) :
    c.proj ∘ₗ c.complProj = 0 := by
  rw [complProj_def, LinearMap.comp_sub, LinearMap.comp_id, ← LinearMap.comp_assoc,
    c.proj_comp_incl, LinearMap.id_comp, sub_self]

@[simp, grind =]
theorem LinearSpecialContraction.complProj_comp_complProj (c : LinearSpecialContraction dB dK) :
    c.complProj ∘ₗ c.complProj = c.complProj := by
  ext x
  simp only [LinearMap.comp_apply, complProj_def, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub]
  have hpi : c.proj (c.incl (c.proj x)) = c.proj x :=
    LinearMap.congr_fun c.proj_comp_incl (c.proj x)
  rw [hpi, sub_self, sub_zero]

@[simp, grind =]
theorem LinearSpecialContraction.complProj_comp_homotopy (c : LinearSpecialContraction dB dK) :
    c.complProj ∘ₗ c.homotopy = c.homotopy := by
  rw [complProj_def, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc,
    c.proj_comp_homotopy, LinearMap.comp_zero, sub_zero]

@[simp, grind =]
theorem LinearSpecialContraction.homotopy_comp_complProj (c : LinearSpecialContraction dB dK) :
    c.homotopy ∘ₗ c.complProj = c.homotopy := by
  rw [complProj_def, LinearMap.comp_sub, LinearMap.comp_id, ← LinearMap.comp_assoc,
    c.homotopy_comp_incl, LinearMap.zero_comp, sub_zero]

theorem LinearSpecialContraction.dB_comp_complProj (c : LinearSpecialContraction dB dK) :
    dB ∘ₗ c.complProj = c.complProj ∘ₗ dB := by
  ext x
  simp only [LinearMap.comp_apply, complProj_def, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub]
  have h1 : dB (c.incl (c.proj x)) = c.incl (dK (c.proj x)) :=
    LinearMap.congr_fun c.dM_comp_incl (c.proj x)
  have h2 : c.proj (dB x) = dK (c.proj x) :=
    LinearMap.congr_fun c.proj_comp_dM x
  rw [h1, h2]

/-- The split uncorrected connection `∇_B⁰ := I ∘ connK ∘ Π + Q ∘ baseConnB ∘ Q` along `D`. -/
def LinearSpecialContraction.uncorrectedConn (c : LinearSpecialContraction dB dK)
    (baseConnB : Module.End k B) (connK : Module.End k K) : Module.End k B :=
  (c.incl.restrictScalars k) ∘ₗ connK ∘ₗ (c.proj.restrictScalars k) +
    (c.complProj.restrictScalars k) ∘ₗ baseConnB ∘ₗ (c.complProj.restrictScalars k)

theorem LinearSpecialContraction.uncorrectedConn_apply (c : LinearSpecialContraction dB dK)
    (baseConnB : Module.End k B) (connK : Module.End k K) (x : B) :
    c.uncorrectedConn baseConnB connK x =
      c.incl (connK (c.proj x)) + c.complProj (baseConnB (c.complProj x)) := rfl

/-- The uncorrected split connection satisfies the Leibniz rule along `D`. -/
theorem LinearSpecialContraction.isCovariantDeriv_uncorrectedConn
    {D : Derivation k R₀ R₀} (c : LinearSpecialContraction dB dK)
    {baseConnB : Module.End k B} {connK : Module.End k K}
    (hbaseB : IsCovariantDeriv D baseConnB) (hconnK : IsCovariantDeriv D connK) :
    IsCovariantDeriv D (c.uncorrectedConn baseConnB connK) := by
  intro r x
  simp only [uncorrectedConn_apply, map_smul, hconnK r (c.proj x), hbaseB r (c.complProj x),
    map_add, smul_add]
  have hsplit : c.incl (c.proj x) + c.complProj x = x := by
    simp [complProj_def]
  have hQ2 : c.complProj (c.complProj x) = c.complProj x :=
    LinearMap.congr_fun c.complProj_comp_complProj x
  rw [hQ2]
  calc (D r • c.incl (c.proj x) + r • c.incl (connK (c.proj x))) +
        (D r • c.complProj x + r • c.complProj (baseConnB (c.complProj x)))
      = D r • (c.incl (c.proj x) + c.complProj x) +
          (r • c.incl (connK (c.proj x)) + r • c.complProj (baseConnB (c.complProj x))) := by
        rw [smul_add]; abel
    _ = D r • x +
          (r • c.incl (connK (c.proj x)) + r • c.complProj (baseConnB (c.complProj x))) := by
        rw [hsplit]

/-- The chain-map defect `E := [∇_B⁰, d_B]` as an `R₀`-linear endomorphism of `B`. -/
def LinearSpecialContraction.connDefect {D : Derivation k R₀ R₀}
    (c : LinearSpecialContraction dB dK)
    {baseConnB : Module.End k B} {connK : Module.End k K}
    (hbaseB : IsCovariantDeriv D baseConnB) (hconnK : IsCovariantDeriv D connK) :
    Module.End R₀ B :=
  covariantCommutator (c.isCovariantDeriv_uncorrectedConn hbaseB hconnK) dB

@[simp]
theorem LinearSpecialContraction.connDefect_apply {D : Derivation k R₀ R₀}
    (c : LinearSpecialContraction dB dK)
    {baseConnB : Module.End k B} {connK : Module.End k K}
    (hbaseB : IsCovariantDeriv D baseConnB) (hconnK : IsCovariantDeriv D connK) (x : B) :
    c.connDefect hbaseB hconnK x =
      c.uncorrectedConn baseConnB connK (dB x) - dB (c.uncorrectedConn baseConnB connK x) := rfl

theorem LinearSpecialContraction.connDefect_comp_incl {D : Derivation k R₀ R₀}
    (c : LinearSpecialContraction dB dK)
    {baseConnB : Module.End k B} {connK : Module.End k K}
    (hbaseB : IsCovariantDeriv D baseConnB) (hconnK : IsCovariantDeriv D connK)
    (hcommK : ∀ y : K, connK (dK y) = dK (connK y)) :
    c.connDefect hbaseB hconnK ∘ₗ c.incl = 0 := by
  ext y
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, connDefect_apply, uncorrectedConn_apply]
  have h1 : dB (c.incl y) = c.incl (dK y) := LinearMap.congr_fun c.dM_comp_incl y
  have h2 : c.proj (c.incl (dK y)) = dK y := LinearMap.congr_fun c.proj_comp_incl (dK y)
  have h3 : c.proj (c.incl y) = y := LinearMap.congr_fun c.proj_comp_incl y
  have h4 : c.complProj (c.incl (dK y)) = 0 := LinearMap.congr_fun c.complProj_comp_incl (dK y)
  have h5 : c.complProj (c.incl y) = 0 := LinearMap.congr_fun c.complProj_comp_incl y
  have h6 : dB (c.incl (connK y)) = c.incl (dK (connK y)) :=
    LinearMap.congr_fun c.dM_comp_incl (connK y)
  rw [h1, h2, h3, h4, h5, map_zero, map_zero, add_zero, add_zero, h6, hcommK y, sub_self]

theorem LinearSpecialContraction.proj_comp_connDefect {D : Derivation k R₀ R₀}
    (c : LinearSpecialContraction dB dK)
    {baseConnB : Module.End k B} {connK : Module.End k K}
    (hbaseB : IsCovariantDeriv D baseConnB) (hconnK : IsCovariantDeriv D connK)
    (hcommK : ∀ y : K, connK (dK y) = dK (connK y)) :
    c.proj ∘ₗ c.connDefect hbaseB hconnK = 0 := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, connDefect_apply, uncorrectedConn_apply,
    map_sub, map_add]
  have h1 : c.proj (c.incl (connK (c.proj (dB x)))) = connK (c.proj (dB x)) :=
    LinearMap.congr_fun c.proj_comp_incl _
  have h2 : c.proj (c.complProj (baseConnB (c.complProj (dB x)))) = 0 :=
    LinearMap.congr_fun c.proj_comp_complProj _
  have h3 : c.proj (dB (c.incl (connK (c.proj x)))) = dK (c.proj (c.incl (connK (c.proj x)))) :=
    LinearMap.congr_fun c.proj_comp_dM _
  have h4 : c.proj (c.incl (connK (c.proj x))) = connK (c.proj x) :=
    LinearMap.congr_fun c.proj_comp_incl _
  have h5 : c.proj (dB (c.complProj (baseConnB (c.complProj x)))) = 0 := by
    have h5a : c.proj (dB (c.complProj (baseConnB (c.complProj x)))) =
        dK (c.proj (c.complProj (baseConnB (c.complProj x)))) :=
      LinearMap.congr_fun c.proj_comp_dM _
    have h5b : c.proj (c.complProj (baseConnB (c.complProj x))) = 0 :=
      LinearMap.congr_fun c.proj_comp_complProj _
    rw [h5a, h5b, map_zero]
  have h6 : c.proj (dB x) = dK (c.proj x) := LinearMap.congr_fun c.proj_comp_dM x
  rw [h1, h2, add_zero, h3, h4, h5, add_zero, h6, hcommK (c.proj x), sub_self]

theorem LinearSpecialContraction.complProj_comp_connDefect {D : Derivation k R₀ R₀}
    (c : LinearSpecialContraction dB dK)
    {baseConnB : Module.End k B} {connK : Module.End k K}
    (hbaseB : IsCovariantDeriv D baseConnB) (hconnK : IsCovariantDeriv D connK)
    (hcommK : ∀ y : K, connK (dK y) = dK (connK y)) :
    c.complProj ∘ₗ c.connDefect hbaseB hconnK = c.connDefect hbaseB hconnK := by
  rw [complProj_def, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc,
    c.proj_comp_connDefect hbaseB hconnK hcommK, LinearMap.comp_zero, sub_zero]

theorem LinearSpecialContraction.dB_comp_connDefect_add {D : Derivation k R₀ R₀}
    (c : LinearSpecialContraction dB dK)
    {baseConnB : Module.End k B} {connK : Module.End k K}
    (hbaseB : IsCovariantDeriv D baseConnB) (hconnK : IsCovariantDeriv D connK)
    (hdB : dB ∘ₗ dB = 0) :
    dB ∘ₗ c.connDefect hbaseB hconnK + c.connDefect hbaseB hconnK ∘ₗ dB = 0 := by
  ext x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, connDefect_apply,
    map_sub]
  have h1 : dB (dB x) = 0 := LinearMap.congr_fun hdB x
  have h2 : dB (dB (c.uncorrectedConn baseConnB connK x)) = 0 := LinearMap.congr_fun hdB _
  rw [h1, map_zero, h2, sub_zero, zero_sub, add_neg_cancel]

/-- **Horizontal Connection Correction (`prop:v5-bar-connection`).**
`∇_B := ∇_B⁰ + H ∘ E` where `E = [∇_B⁰, d_B]` and `H = c.homotopy`. -/
def LinearSpecialContraction.horizontalConn {D : Derivation k R₀ R₀}
    (c : LinearSpecialContraction dB dK)
    {baseConnB : Module.End k B} {connK : Module.End k K}
    (hbaseB : IsCovariantDeriv D baseConnB) (hconnK : IsCovariantDeriv D connK) :
    Module.End k B :=
  c.uncorrectedConn baseConnB connK + (c.homotopy ∘ₗ c.connDefect hbaseB hconnK).restrictScalars k

theorem LinearSpecialContraction.horizontalConn_apply {D : Derivation k R₀ R₀}
    (c : LinearSpecialContraction dB dK)
    {baseConnB : Module.End k B} {connK : Module.End k K}
    (hbaseB : IsCovariantDeriv D baseConnB) (hconnK : IsCovariantDeriv D connK) (x : B) :
    c.horizontalConn hbaseB hconnK x =
      c.uncorrectedConn baseConnB connK x + c.homotopy (c.connDefect hbaseB hconnK x) := rfl

/-- `∇_B` is a covariant derivative along `D` (since `H E` is `R₀`-linear). -/
theorem LinearSpecialContraction.isCovariantDeriv_horizontalConn {D : Derivation k R₀ R₀}
    (c : LinearSpecialContraction dB dK)
    {baseConnB : Module.End k B} {connK : Module.End k K}
    (hbaseB : IsCovariantDeriv D baseConnB) (hconnK : IsCovariantDeriv D connK) :
    IsCovariantDeriv D (c.horizontalConn hbaseB hconnK) := by
  intro r x
  simp only [horizontalConn_apply, c.isCovariantDeriv_uncorrectedConn hbaseB hconnK r x, map_smul,
    smul_add, add_assoc]

/-- `∇_B` is a chain map: `[∇_B, d_B] = 0`, i.e. `∇_B (d_B x) = d_B (∇_B x)`. -/
theorem LinearSpecialContraction.horizontalConn_comm_dB {D : Derivation k R₀ R₀}
    (c : LinearSpecialContraction dB dK)
    {baseConnB : Module.End k B} {connK : Module.End k K}
    (hbaseB : IsCovariantDeriv D baseConnB) (hconnK : IsCovariantDeriv D connK)
    (hdB : dB ∘ₗ dB = 0) (hcommK : ∀ y : K, connK (dK y) = dK (connK y)) (x : B) :
    c.horizontalConn hbaseB hconnK (dB x) = dB (c.horizontalConn hbaseB hconnK x) := by
  have hQE : c.complProj (c.connDefect hbaseB hconnK x) = c.connDefect hbaseB hconnK x :=
    LinearMap.congr_fun (c.complProj_comp_connDefect hbaseB hconnK hcommK) x
  have hhomE : dB (c.homotopy (c.connDefect hbaseB hconnK x)) +
      c.homotopy (dB (c.connDefect hbaseB hconnK x)) = c.connDefect hbaseB hconnK x := by
    have h := LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM
      (c.connDefect hbaseB hconnK x)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply] at h
    exact h.trans hQE
  have hanti : dB (c.connDefect hbaseB hconnK x) + c.connDefect hbaseB hconnK (dB x) = 0 :=
    LinearMap.congr_fun (c.dB_comp_connDefect_add hbaseB hconnK hdB) x
  have hEdB : c.connDefect hbaseB hconnK (dB x) = -dB (c.connDefect hbaseB hconnK x) :=
    eq_neg_of_add_eq_zero_right hanti
  rw [horizontalConn_apply, horizontalConn_apply, map_add, hEdB, map_neg]
  have hdef : c.uncorrectedConn baseConnB connK (dB x) -
      dB (c.uncorrectedConn baseConnB connK x) = c.connDefect hbaseB hconnK x := rfl
  have hsub : c.uncorrectedConn baseConnB connK (dB x) =
      dB (c.uncorrectedConn baseConnB connK x) + c.connDefect hbaseB hconnK x :=
    eq_add_of_sub_eq' hdef
  rw [hsub, add_assoc]
  congr 1
  exact ((eq_sub_of_add_eq hhomE).trans (sub_eq_add_neg _ _)).symm

/-- `∇_B` intertwines the inclusion `I`: `∇_B (I y) = I (connK y)`. -/
theorem LinearSpecialContraction.horizontalConn_comp_incl {D : Derivation k R₀ R₀}
    (c : LinearSpecialContraction dB dK)
    {baseConnB : Module.End k B} {connK : Module.End k K}
    (hbaseB : IsCovariantDeriv D baseConnB) (hconnK : IsCovariantDeriv D connK)
    (hcommK : ∀ y : K, connK (dK y) = dK (connK y)) (y : K) :
    c.horizontalConn hbaseB hconnK (c.incl y) = c.incl (connK y) := by
  have hEI : c.connDefect hbaseB hconnK (c.incl y) = 0 :=
    LinearMap.congr_fun (c.connDefect_comp_incl hbaseB hconnK hcommK) y
  have hPI : c.proj (c.incl y) = y := LinearMap.congr_fun c.proj_comp_incl y
  have hQI : c.complProj (c.incl y) = 0 := LinearMap.congr_fun c.complProj_comp_incl y
  rw [horizontalConn_apply, hEI, map_zero, add_zero, uncorrectedConn_apply, hPI, hQI,
    map_zero, map_zero, add_zero]

/-- `∇_B` intertwines the projection `Π`: `Π (∇_B x) = connK (Π x)`. -/
theorem LinearSpecialContraction.proj_comp_horizontalConn {D : Derivation k R₀ R₀}
    (c : LinearSpecialContraction dB dK)
    {baseConnB : Module.End k B} {connK : Module.End k K}
    (hbaseB : IsCovariantDeriv D baseConnB) (hconnK : IsCovariantDeriv D connK) (x : B) :
    c.proj (c.horizontalConn hbaseB hconnK x) = connK (c.proj x) := by
  have hPH : c.proj (c.homotopy (c.connDefect hbaseB hconnK x)) = 0 :=
    LinearMap.congr_fun c.proj_comp_homotopy _
  have hPQ : c.proj (c.complProj (baseConnB (c.complProj x))) = 0 :=
    LinearMap.congr_fun c.proj_comp_complProj _
  have hPI : c.proj (c.incl (connK (c.proj x))) = connK (c.proj x) :=
    LinearMap.congr_fun c.proj_comp_incl _
  rw [horizontalConn_apply, map_add, hPH, add_zero, uncorrectedConn_apply, map_add, hPI, hPQ,
    add_zero]

/-- **Formal Bar Transport (`thm:v5-bar-transport`).**
Given two contractions `c₀` (constant-fiber at `t = 0`) and `cₜ` (deformed family) and an
isomorphism `T : K₀ ≃ₗ[R₀] Kₜ` intertwining `(d_{K,0}, ∂_{K,0})` with `(d_{K,t}, ∇_{K,t})`, the
bar transport map `𝒯 := Iₜ ∘ T ∘ Π₀`. -/
def formalBarTransport {B₀ K₀ Bₜ Kₜ : Type*}
    [AddCommGroup B₀] [Module R₀ B₀] [AddCommGroup K₀] [Module R₀ K₀]
    [AddCommGroup Bₜ] [Module R₀ Bₜ] [AddCommGroup Kₜ] [Module R₀ Kₜ]
    {dB₀ : Module.End R₀ B₀} {dK₀ : Module.End R₀ K₀}
    {dBₜ : Module.End R₀ Bₜ} {dKₜ : Module.End R₀ Kₜ}
    (c₀ : LinearSpecialContraction dB₀ dK₀) (cₜ : LinearSpecialContraction dBₜ dKₜ)
    (T : K₀ ≃ₗ[R₀] Kₜ) : B₀ →ₗ[R₀] Bₜ :=
  cₜ.incl ∘ₗ T.toLinearMap ∘ₗ c₀.proj

/-- The reverse formal bar transport `𝒮 := I₀ ∘ T⁻¹ ∘ Πₜ`. -/
def formalBarTransportInv {B₀ K₀ Bₜ Kₜ : Type*}
    [AddCommGroup B₀] [Module R₀ B₀] [AddCommGroup K₀] [Module R₀ K₀]
    [AddCommGroup Bₜ] [Module R₀ Bₜ] [AddCommGroup Kₜ] [Module R₀ Kₜ]
    {dB₀ : Module.End R₀ B₀} {dK₀ : Module.End R₀ K₀}
    {dBₜ : Module.End R₀ Bₜ} {dKₜ : Module.End R₀ Kₜ}
    (c₀ : LinearSpecialContraction dB₀ dK₀) (cₜ : LinearSpecialContraction dBₜ dKₜ)
    (T : K₀ ≃ₗ[R₀] Kₜ) : Bₜ →ₗ[R₀] B₀ :=
  c₀.incl ∘ₗ T.symm.toLinearMap ∘ₗ cₜ.proj

theorem formalBarTransport_chainMap {B₀ K₀ Bₜ Kₜ : Type*}
    [AddCommGroup B₀] [Module R₀ B₀] [AddCommGroup K₀] [Module R₀ K₀]
    [AddCommGroup Bₜ] [Module R₀ Bₜ] [AddCommGroup Kₜ] [Module R₀ Kₜ]
    {dB₀ : Module.End R₀ B₀} {dK₀ : Module.End R₀ K₀}
    {dBₜ : Module.End R₀ Bₜ} {dKₜ : Module.End R₀ Kₜ}
    (c₀ : LinearSpecialContraction dB₀ dK₀) (cₜ : LinearSpecialContraction dBₜ dKₜ)
    (T : K₀ ≃ₗ[R₀] Kₜ) (hTd : T.toLinearMap ∘ₗ dK₀ = dKₜ ∘ₗ T.toLinearMap) :
    formalBarTransport c₀ cₜ T ∘ₗ dB₀ = dBₜ ∘ₗ formalBarTransport c₀ cₜ T := by
  ext x
  simp only [formalBarTransport, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have h1 : c₀.proj (dB₀ x) = dK₀ (c₀.proj x) := LinearMap.congr_fun c₀.proj_comp_dM x
  have h2 : T (dK₀ (c₀.proj x)) = dKₜ (T (c₀.proj x)) := by
    have ht := LinearMap.congr_fun hTd (c₀.proj x)
    simpa [LinearMap.comp_apply] using ht
  have h3 : dBₜ (cₜ.incl (T (c₀.proj x))) = cₜ.incl (dKₜ (T (c₀.proj x))) :=
    LinearMap.congr_fun cₜ.dM_comp_incl _
  rw [h1, h2, h3]

theorem formalBarTransportInv_comp_formalBarTransport {B₀ K₀ Bₜ Kₜ : Type*}
    [AddCommGroup B₀] [Module R₀ B₀] [AddCommGroup K₀] [Module R₀ K₀]
    [AddCommGroup Bₜ] [Module R₀ Bₜ] [AddCommGroup Kₜ] [Module R₀ Kₜ]
    {dB₀ : Module.End R₀ B₀} {dK₀ : Module.End R₀ K₀}
    {dBₜ : Module.End R₀ Bₜ} {dKₜ : Module.End R₀ Kₜ}
    (c₀ : LinearSpecialContraction dB₀ dK₀) (cₜ : LinearSpecialContraction dBₜ dKₜ)
    (T : K₀ ≃ₗ[R₀] Kₜ) :
    formalBarTransportInv c₀ cₜ T ∘ₗ formalBarTransport c₀ cₜ T = c₀.incl ∘ₗ c₀.proj := by
  rw [formalBarTransportInv, formalBarTransport]
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have h1 : cₜ.proj (cₜ.incl (T (c₀.proj x))) = T (c₀.proj x) :=
    LinearMap.congr_fun cₜ.proj_comp_incl _
  rw [h1, T.symm_apply_apply]

theorem formalBarTransport_comp_formalBarTransportInv {B₀ K₀ Bₜ Kₜ : Type*}
    [AddCommGroup B₀] [Module R₀ B₀] [AddCommGroup K₀] [Module R₀ K₀]
    [AddCommGroup Bₜ] [Module R₀ Bₜ] [AddCommGroup Kₜ] [Module R₀ Kₜ]
    {dB₀ : Module.End R₀ B₀} {dK₀ : Module.End R₀ K₀}
    {dBₜ : Module.End R₀ Bₜ} {dKₜ : Module.End R₀ Kₜ}
    (c₀ : LinearSpecialContraction dB₀ dK₀) (cₜ : LinearSpecialContraction dBₜ dKₜ)
    (T : K₀ ≃ₗ[R₀] Kₜ) :
    formalBarTransport c₀ cₜ T ∘ₗ formalBarTransportInv c₀ cₜ T = cₜ.incl ∘ₗ cₜ.proj := by
  rw [formalBarTransportInv, formalBarTransport]
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have h1 : c₀.proj (c₀.incl (T.symm (cₜ.proj x))) = T.symm (cₜ.proj x) :=
    LinearMap.congr_fun c₀.proj_comp_incl _
  rw [h1, T.apply_symm_apply]

/-- Horizontal intertwining `∇_{B,t} (𝒯 x) = 𝒯 (baseConnB₀ x)` whenever
`proj_0 ∘ baseConnB₀ = baseConnK₀ ∘ proj_0` and `connKₜ ∘ T = T ∘ baseConnK₀`. -/
theorem horizontalConn_formalBarTransport {D : Derivation k R₀ R₀}
    {B₀ K₀ Bₜ Kₜ : Type*}
    [AddCommGroup B₀] [Module k B₀] [Module R₀ B₀]
    [AddCommGroup K₀] [Module k K₀] [Module R₀ K₀]
    [AddCommGroup Bₜ] [Module k Bₜ] [Module R₀ Bₜ] [IsScalarTower k R₀ Bₜ]
    [AddCommGroup Kₜ] [Module k Kₜ] [Module R₀ Kₜ] [IsScalarTower k R₀ Kₜ]
    {dB₀ : Module.End R₀ B₀} {dK₀ : Module.End R₀ K₀}
    {dBₜ : Module.End R₀ Bₜ} {dKₜ : Module.End R₀ Kₜ}
    (c₀ : LinearSpecialContraction dB₀ dK₀) (cₜ : LinearSpecialContraction dBₜ dKₜ)
    (T : K₀ ≃ₗ[R₀] Kₜ)
    {baseConnB₀ : Module.End k B₀} {baseConnK₀ : Module.End k K₀}
    {baseConnBₜ : Module.End k Bₜ} {connKₜ : Module.End k Kₜ}
    (hbaseBₜ : IsCovariantDeriv D baseConnBₜ) (hconnKₜ : IsCovariantDeriv D connKₜ)
    (hcommKₜ : ∀ y : Kₜ, connKₜ (dKₜ y) = dKₜ (connKₜ y))
    (hProj0 : ∀ x : B₀, c₀.proj (baseConnB₀ x) = baseConnK₀ (c₀.proj x))
    (hTconn : ∀ y : K₀, connKₜ (T y) = T (baseConnK₀ y))
    (x : B₀) :
    cₜ.horizontalConn hbaseBₜ hconnKₜ (formalBarTransport c₀ cₜ T x) =
      formalBarTransport c₀ cₜ T (baseConnB₀ x) := by
  simp only [formalBarTransport, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [cₜ.horizontalConn_comp_incl hbaseBₜ hconnKₜ hcommKₜ, hTconn, hProj0]

/-- `𝒯` induces an `R₀`-linear isomorphism on homology `H(B₀, dB₀) ≃ₗ[R₀] H(Bₜ, dBₜ)`. -/
def formalBarTransportHomologyEquiv {B₀ K₀ Bₜ Kₜ : Type*}
    [AddCommGroup B₀] [Module R₀ B₀] [AddCommGroup K₀] [Module R₀ K₀]
    [AddCommGroup Bₜ] [Module R₀ Bₜ] [AddCommGroup Kₜ] [Module R₀ Kₜ]
    {dB₀ : Module.End R₀ B₀} {dK₀ : Module.End R₀ K₀}
    {dBₜ : Module.End R₀ Bₜ} {dKₜ : Module.End R₀ Kₜ}
    (c₀ : LinearSpecialContraction dB₀ dK₀) (cₜ : LinearSpecialContraction dBₜ dKₜ)
    (T : K₀ ≃ₗ[R₀] Kₜ) (hdB₀ : dB₀ ∘ₗ dB₀ = 0) (hdBₜ : dBₜ ∘ₗ dBₜ = 0)
    (hTd : T.toLinearMap ∘ₗ dK₀ = dKₜ ∘ₗ T.toLinearMap) :
    dB₀.homology hdB₀ ≃ₗ[R₀] dBₜ.homology hdBₜ :=
  ((c₀.toHomologyEquiv hdB₀).trans
    (T.homologyEquiv _ _ hTd)).trans
    (cₜ.toHomologyEquiv hdBₜ).symm

end HorizontalConnection

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `LinearSpecialContraction.transferPeriodic`: on a rank-`2` split
contractible summand `R × R` plus a rank-`1` target `R`, the transferred periodic contraction is
nontrivial over any `[Nontrivial R]`. -/
theorem exists_nontrivial_transferPeriodic_witness.{u} (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (B K : Type u) (_ : AddCommGroup B) (_ : Module R B) (_ : AddCommGroup K) (_ : Module R K)
      (b : Module.End R B) (δ Δ : Module.End R K) (c : LinearSpecialContraction b δ),
      b ≠ 0 ∧ c.proj ∘ₗ c.incl = LinearMap.id ∧
      (c.transferPeriodic Δ (1 : R)).homotopy ≠ 0 := by
  let b : Module.End R ((R × R) × R) :=
    { toFun := fun p ↦ ((0, p.1.1), 0)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let incl : R →ₗ[R] ((R × R) × R) :=
    { toFun := fun z ↦ ((0, 0), z)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let proj : ((R × R) × R) →ₗ[R] R :=
    { toFun := fun p ↦ p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let h : Module.End R ((R × R) × R) :=
    { toFun := fun p ↦ ((p.1.2, 0), 0)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let c : LinearSpecialContraction b (0 : Module.End R R) :=
    { incl := incl
      proj := proj
      homotopy := h
      dM_comp_incl := LinearMap.ext fun z ↦ by simp [b, incl]
      proj_comp_dM := LinearMap.ext fun p ↦ by simp [b, proj]
      proj_comp_incl := LinearMap.ext fun z ↦ by simp [incl, proj]
      dM_comp_homotopy_add_homotopy_comp_dM :=
        LinearMap.ext fun p ↦ by rcases p with ⟨⟨x, y⟩, z⟩; simp [b, incl, proj, h]
      homotopy_comp_incl := LinearMap.ext fun z ↦ by simp [h, incl]
      proj_comp_homotopy := LinearMap.ext fun p ↦ by simp [h, proj]
      homotopy_comp_homotopy := LinearMap.ext fun p ↦ by simp [h] }
  refine ⟨(R × R) × R, R, inferInstance, inferInstance, inferInstance, inferInstance,
    b, 0, 0, c, ?_, c.proj_comp_incl, ?_⟩
  · intro hb
    have := congrArg (fun p : (R × R) × R ↦ p.1.2) (LinearMap.congr_fun hb ((1, 0), 0))
    simp [b] at this
  · intro hh
    have := congrArg (fun p : (R × R) × R ↦ p.1.1) (LinearMap.congr_fun hh ((0, 1), 0))
    simp [c, h] at this

/-- Negative witness showing the necessity of `[connK, d_K] = 0` for `[∇_B, d_B] = 0`:
if `connK (d_K y) ≠ d_K (connK y)`, then `∇_B` does not commute with `d_B`. -/
theorem horizontalConn_comm_dB_counterexample.{u} (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (B : Type u) (_ : AddCommGroup B) (_ : Module R B)
      (dB : Module.End R B) (c : LinearSpecialContraction dB dB)
      (baseConnB connK : Module.End R B)
      (hbaseB : IsCovariantDeriv (0 : Derivation R R R) baseConnB)
      (hconnK : IsCovariantDeriv (0 : Derivation R R R) connK),
      dB ∘ₗ dB = 0 ∧
      ∃ x : B, c.horizontalConn hbaseB hconnK (dB x) ≠ dB (c.horizontalConn hbaseB hconnK x) := by
  let dB : Module.End R (R × R) :=
    { toFun := fun p ↦ (0, p.1)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let c : LinearSpecialContraction dB dB :=
    { incl := LinearMap.id
      proj := LinearMap.id
      homotopy := 0
      dM_comp_incl := rfl
      proj_comp_dM := rfl
      proj_comp_incl := rfl
      dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun p ↦ by simp
      homotopy_comp_incl := LinearMap.ext fun p ↦ by simp
      proj_comp_homotopy := LinearMap.ext fun p ↦ by simp
      homotopy_comp_homotopy := LinearMap.ext fun p ↦ by simp }
  let connK : Module.End R (R × R) :=
    { toFun := fun p ↦ (p.1, 0)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  have hcov : IsCovariantDeriv (0 : Derivation R R R) connK := by
    intro r x; simp [connK]
  refine ⟨R × R, inferInstance, inferInstance, dB, c, connK, connK, hcov, hcov,
    LinearMap.ext fun p ↦ by simp [dB], (1, 0), ?_⟩
  intro heq
  have h2 := congrArg Prod.snd heq
  simp [LinearSpecialContraction.horizontalConn_apply,
    LinearSpecialContraction.uncorrectedConn_apply,
    LinearSpecialContraction.complProj_def, c, dB, connK] at h2

end Witnesses

end TauCeti
