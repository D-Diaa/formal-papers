module

public import PaperLib.RepresentationTheory.Rep.IsodualLattice.Isometric
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.RestrictScalars

import PaperLib.RepresentationTheory.Rep.IsodualLattice.EquivariantDual

/-!
# Orthogonal and Symplectic Isoduality and Equivariant Pairings

Following Bergé and Martinet, every isoduality operator `σ : E ≃ₗᵢ[ℝ] E` pulling the Euclidean dual
`ZLattice.dual L` of a full discrete lattice `L ⊆ E` back to `L` squares to a lattice automorphism
`ZLattice.comap ℝ L (σ.trans σ).toLinearEquiv.toLinearMap = L`. Specializing to involutive
isometries (`σ (σ x) = x`) and orthogonal complex structures (`σ (σ x) = -x`) yields *orthogonal
isoduality* (`PaperLib.ZLattice.IsOrthogonallyIsodual`) and *symplectic isoduality*
(`PaperLib.ZLattice.IsSymplecticallyIsodual`).

We establish the square-automorphism law, isometry invariance, orthogonal direct sum closure,
preservation under Euclidean duality, explicit hyperbolic dual pair constructions `L ⊕ L^∨` (both
orthogonally isodual via coordinate swap and symplectically isodual via
`PaperLib.ZLattice.symplecticSwapLinearIsometryEquiv`), and the even-dimension obstruction to
symplectic isoduality (`PaperLib.ZLattice.IsSymplecticallyIsodual.even_finrank`), illustrated on
`ℤ ⊆ ℝ`.

We then construct the canonical integer bilinear pairing `PaperLib.ZLattice.isodualPairing`
associated to an isoduality operator `σ`, prove its uniqueness
(`PaperLib.ZLattice.eq_isodualPairing_of_intCast_eq`) and unimodularity on full discrete lattices
(`PaperLib.ZLattice.isodualPairingEquivDual`), establish the Bergé–Martinet characterizations of
symmetry (`PaperLib.ZLattice.isSymm_isodualPairing_iff`) and alternation
(`PaperLib.ZLattice.isAlt_isodualPairing_iff`), and show that when `σ` commutes with an
`innerₗ E`-preserving group representation `ρ`, `PaperLib.ZLattice.isodualPairing` is `G`-invariant
and identifies `L` equivariantly with its contragredient `ℤ`-representation
(`PaperLib.Subrepresentation.isodualEquivDual`).

## Main declarations

* `PaperLib.ZLattice.IsOrthogonallyIsodual`, `PaperLib.ZLattice.IsSymplecticallyIsodual`:
  orthogonal (`σ² = id`) and symplectic (`σ² = -id`) isoduality of `ℤ`-submodules of real inner
  product spaces.
* `PaperLib.ZLattice.comap_dual_eq_self_iff`,
  `PaperLib.ZLattice.comap_sq_eq_self_of_comap_dual_eq_self`: duality symmetry of isoduality
  operators and the `σ²(L) = L` automorphism law for full lattices.
* `PaperLib.ZLattice.symplecticSwapLinearIsometryEquiv`,
  `PaperLib.ZLattice.isOrthogonallyIsodual_orthSum_dual`,
  `PaperLib.ZLattice.isSymplecticallyIsodual_orthSum_dual`: explicit orthogonal and symplectic
  isodualities on hyperbolic dual pairs `L ⊕ L^∨`.
* `PaperLib.ZLattice.IsSymplecticallyIsodual.even_finrank`,
  `PaperLib.ZLattice.not_isSymplecticallyIsodual_of_odd_finrank`,
  `PaperLib.ZLattice.isOrthogonallyIsodual_span_one`,
  `PaperLib.ZLattice.not_isSymplecticallyIsodual_span_one`: even-dimension obstruction to
  symplectic isoduality and rank-one witnesses.
* `PaperLib.ZLattice.isodualPairing`, `PaperLib.ZLattice.eq_isodualPairing_of_intCast_eq`,
  `PaperLib.ZLattice.isodualPairingEquivDual`: canonical unimodular `ℤ`-bilinear pairing attached
  to an isoduality operator.
* `PaperLib.ZLattice.isSymm_isodualPairing_iff`, `PaperLib.ZLattice.isAlt_isodualPairing_iff`:
  Bergé–Martinet characterizations of symmetric and alternating unimodular isoduality pairings.
* `PaperLib.Subrepresentation.isInvariantForm_isodualPairing`,
  `PaperLib.Subrepresentation.isodualEquivDual`: `G`-invariance of
  `PaperLib.ZLattice.isodualPairing` and equivariant self-duality `L ≃ L*` under a commuting
  orthogonal representation.

## Source correspondence

* `\label{def:orthogonal-symplectic-isodual}`: `PaperLib.ZLattice.IsOrthogonallyIsodual`,
  `PaperLib.ZLattice.isOrthogonallyIsodual_def`,
  `PaperLib.ZLattice.isOrthogonallyIsodual_iff_forall_mem`,
  `PaperLib.ZLattice.IsOrthogonallyIsodual.isIsodual`,
  `PaperLib.ZLattice.IsSymplecticallyIsodual`, `PaperLib.ZLattice.isSymplecticallyIsodual_def`,
  `PaperLib.ZLattice.isSymplecticallyIsodual_iff_forall_mem`,
  `PaperLib.ZLattice.IsSymplecticallyIsodual.isIsodual`.
* `\label{prop:isodual-operator-square-and-constructions}`:
  `PaperLib.ZLattice.comap_dual_eq_self_iff`,
  `PaperLib.ZLattice.comap_sq_eq_self_of_comap_dual_eq_self`,
  `PaperLib.ZLattice.IsUnimodular.isOrthogonallyIsodual`,
  `PaperLib.ZLattice.IsIsometric.isOrthogonallyIsodual_iff`,
  `PaperLib.ZLattice.IsIsometric.isSymplecticallyIsodual_iff`,
  `PaperLib.ZLattice.isOrthogonallyIsodual_comap_iff`,
  `PaperLib.ZLattice.isSymplecticallyIsodual_comap_iff`,
  `PaperLib.ZLattice.IsOrthogonallyIsodual.orthSum`,
  `PaperLib.ZLattice.IsSymplecticallyIsodual.orthSum`,
  `PaperLib.ZLattice.isOrthogonallyIsodual_dual_iff`,
  `PaperLib.ZLattice.isSymplecticallyIsodual_dual_iff`,
  `PaperLib.ZLattice.symplecticSwapLinearIsometryEquiv`,
  `PaperLib.ZLattice.isOrthogonallyIsodual_orthSum_dual`,
  `PaperLib.ZLattice.isSymplecticallyIsodual_orthSum_dual`,
  `PaperLib.ZLattice.IsSymplecticallyIsodual.even_finrank`,
  `PaperLib.ZLattice.not_isSymplecticallyIsodual_of_odd_finrank`,
  `PaperLib.ZLattice.isOrthogonallyIsodual_span_one`,
  `PaperLib.ZLattice.not_isSymplecticallyIsodual_span_one`.
* `\label{thm:berge-martinet-pairing-and-equivariance}`: `PaperLib.ZLattice.isodualPairing`,
  `PaperLib.ZLattice.intCast_isodualPairing_apply`,
  `PaperLib.ZLattice.eq_isodualPairing_of_intCast_eq`,
  `PaperLib.ZLattice.isodualPairingEquivDual`, `PaperLib.ZLattice.isSymm_isodualPairing_iff`,
  `PaperLib.ZLattice.isAlt_isodualPairing_iff`,
  `PaperLib.Subrepresentation.isInvariantForm_isodualPairing`,
  `PaperLib.Subrepresentation.isodualEquivDual`.
-/

public section

open Module Submodule
open LinearMap (BilinForm)
open scoped RealInnerProductSpace

namespace PaperLib.ZLattice

open _root_.ZLattice

/-! ### Symplectic swap isometry on `WithLp 2 (E × E)` -/

section SymplecticSwap

/-- The symplectic quarter-turn linear isometry equivalence `(x, y) ↦ (-y, x)` on the `L²` direct
sum `WithLp 2 (E × E)`, squaring to `-id`. -/
noncomputable def symplecticSwapLinearIsometryEquiv (E : Type*)
    [SeminormedAddCommGroup E] [Module ℝ E] :
    WithLp 2 (E × E) ≃ₗᵢ[ℝ] WithLp 2 (E × E) :=
  (LinearIsometryEquiv.withLpProdComm 2 ℝ E E).trans
    ((LinearIsometryEquiv.neg ℝ).withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ E))

/-- Explicit composite formula for `PaperLib.ZLattice.symplecticSwapLinearIsometryEquiv`. -/
theorem symplecticSwapLinearIsometryEquiv_def (E : Type*)
    [SeminormedAddCommGroup E] [Module ℝ E] :
    symplecticSwapLinearIsometryEquiv E =
      (LinearIsometryEquiv.withLpProdComm 2 ℝ E E).trans
        ((LinearIsometryEquiv.neg ℝ).withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ E)) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ZLattice.symplecticSwapLinearIsometryEquiv`. -/
@[simp, grind =]
theorem symplecticSwapLinearIsometryEquiv_apply {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] (x : WithLp 2 (E × E)) :
    symplecticSwapLinearIsometryEquiv E x = WithLp.toLp 2 (-x.snd, x.fst) :=
  (rfl)

/-- Pointwise evaluation of `(PaperLib.ZLattice.symplecticSwapLinearIsometryEquiv E).symm`. -/
@[simp, grind =]
theorem symplecticSwapLinearIsometryEquiv_symm_apply {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] (y : WithLp 2 (E × E)) :
    (symplecticSwapLinearIsometryEquiv E).symm y = WithLp.toLp 2 (y.snd, -y.fst) :=
  (rfl)

/-- Applying `PaperLib.ZLattice.symplecticSwapLinearIsometryEquiv` twice negates every vector. -/
theorem symplecticSwapLinearIsometryEquiv_apply_apply {E : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] (x : WithLp 2 (E × E)) :
    symplecticSwapLinearIsometryEquiv E (symplecticSwapLinearIsometryEquiv E x) = -x := by
  apply WithLp.ofLp_injective 2
  ext <;> simp

end SymplecticSwap

/-! ### Orthogonal and symplectic isoduality -/

section IsodualTypes

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private def IsSignIsodual (ε : ℝ) (L : Submodule ℤ E) : Prop :=
  ∃ σ : E ≃ₗᵢ[ℝ] E, (∀ x, σ (σ x) = ε • x) ∧
    _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L

private lemma isSignIsodual_iff_forall_mem {ε : ℝ} {L : Submodule ℤ E} :
    IsSignIsodual ε L ↔
      ∃ σ : E ≃ₗᵢ[ℝ] E, (∀ x, σ (σ x) = ε • x) ∧ ∀ x, x ∈ L ↔ σ x ∈ dual L := by
  refine exists_congr fun σ ↦ and_congr_right fun _ ↦ ?_
  simp only [SetLike.ext_iff, mem_comap, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, iff_comm]

/-- A `ℤ`-submodule `L ⊆ E` of a real inner product space is *orthogonally isodual* if some
involutive linear isometry equivalence `σ : E ≃ₗᵢ[ℝ] E` (`σ (σ x) = x`) pulls `ZLattice.dual L`
back to `L`. -/
def IsOrthogonallyIsodual (L : Submodule ℤ E) : Prop :=
  ∃ σ : E ≃ₗᵢ[ℝ] E, (∀ x, σ (σ x) = x) ∧
    _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L

private lemma isOrthogonallyIsodual_iff_isSignIsodual {L : Submodule ℤ E} :
    IsOrthogonallyIsodual L ↔ IsSignIsodual 1 L := by
  simp only [IsOrthogonallyIsodual, IsSignIsodual, one_smul]

/-- Definitional expansion of `PaperLib.ZLattice.IsOrthogonallyIsodual`. -/
theorem isOrthogonallyIsodual_def {L : Submodule ℤ E} :
    IsOrthogonallyIsodual L ↔
      ∃ σ : E ≃ₗᵢ[ℝ] E, (∀ x, σ (σ x) = x) ∧
        _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L :=
  Iff.rfl

/-- Pointwise membership characterization of `PaperLib.ZLattice.IsOrthogonallyIsodual`. -/
theorem isOrthogonallyIsodual_iff_forall_mem {L : Submodule ℤ E} :
    IsOrthogonallyIsodual L ↔
      ∃ σ : E ≃ₗᵢ[ℝ] E, (∀ x, σ (σ x) = x) ∧ ∀ x, x ∈ L ↔ σ x ∈ dual L := by
  simpa only [isOrthogonallyIsodual_iff_isSignIsodual, one_smul] using
    (isSignIsodual_iff_forall_mem (ε := 1) (L := L))

/-- Every orthogonally isodual `ℤ`-submodule is isodual. -/
theorem IsOrthogonallyIsodual.isIsodual {L : Submodule ℤ E} (h : IsOrthogonallyIsodual L) :
    IsIsodual L := by
  obtain ⟨σ, -, hσ⟩ := h
  exact isIsodual_iff_exists_comap.mpr ⟨σ, hσ⟩

/-- A `ℤ`-submodule `L ⊆ E` of a real inner product space is *symplectically isodual* if some
linear isometry equivalence `σ : E ≃ₗᵢ[ℝ] E` squaring to `-id` (`σ (σ x) = -x`) pulls
`ZLattice.dual L` back to `L`. -/
def IsSymplecticallyIsodual (L : Submodule ℤ E) : Prop :=
  ∃ σ : E ≃ₗᵢ[ℝ] E, (∀ x, σ (σ x) = -x) ∧
    _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L

private lemma isSymplecticallyIsodual_iff_isSignIsodual {L : Submodule ℤ E} :
    IsSymplecticallyIsodual L ↔ IsSignIsodual (-1) L := by
  simp only [IsSymplecticallyIsodual, IsSignIsodual, neg_one_smul]

/-- Definitional expansion of `PaperLib.ZLattice.IsSymplecticallyIsodual`. -/
theorem isSymplecticallyIsodual_def {L : Submodule ℤ E} :
    IsSymplecticallyIsodual L ↔
      ∃ σ : E ≃ₗᵢ[ℝ] E, (∀ x, σ (σ x) = -x) ∧
        _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L :=
  Iff.rfl

/-- Pointwise membership characterization of `PaperLib.ZLattice.IsSymplecticallyIsodual`. -/
theorem isSymplecticallyIsodual_iff_forall_mem {L : Submodule ℤ E} :
    IsSymplecticallyIsodual L ↔
      ∃ σ : E ≃ₗᵢ[ℝ] E, (∀ x, σ (σ x) = -x) ∧ ∀ x, x ∈ L ↔ σ x ∈ dual L := by
  simpa only [isSymplecticallyIsodual_iff_isSignIsodual, neg_one_smul] using
    (isSignIsodual_iff_forall_mem (ε := -1) (L := L))

/-- Every symplectically isodual `ℤ`-submodule is isodual. -/
theorem IsSymplecticallyIsodual.isIsodual {L : Submodule ℤ E} (h : IsSymplecticallyIsodual L) :
    IsIsodual L := by
  obtain ⟨σ, -, hσ⟩ := h
  exact isIsodual_iff_exists_comap.mpr ⟨σ, hσ⟩

/-- For a full discrete lattice `L` in a finite-dimensional real inner product space, a linear
isometry equivalence `σ` pulls `dual L` back to `L` if and only if it pulls `L` back to `dual L`. -/
theorem comap_dual_eq_self_iff [FiniteDimensional ℝ E] {L : Submodule ℤ E}
    [DiscreteTopology L] (σ : E ≃ₗᵢ[ℝ] E) :
    _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L ↔
      _root_.ZLattice.comap ℝ L σ.toLinearEquiv.toLinearMap = dual L := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      _root_.ZLattice.comap ℝ L σ.toLinearEquiv.toLinearMap
        = _root_.ZLattice.comap ℝ (dual (dual L)) σ.toLinearEquiv.toLinearMap := by rw [dual_dual]
      _ = dual (_root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap) :=
          (dual_comap (dual L) σ).symm
      _ = dual L := by rw [h]
  · calc
      _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap
        = dual (_root_.ZLattice.comap ℝ L σ.toLinearEquiv.toLinearMap) := (dual_comap L σ).symm
      _ = dual (dual L) := by rw [h]
      _ = L := dual_dual L

/-- **Square-automorphism law**: for a full discrete lattice `L` in a finite-dimensional real inner
product space, any linear isometry equivalence `σ` pulling `dual L` back to `L` squares to a
lattice automorphism (`(σ ∘ σ)⁻¹(L) = L`). -/
theorem comap_sq_eq_self_of_comap_dual_eq_self [FiniteDimensional ℝ E] {L : Submodule ℤ E}
    [DiscreteTopology L] {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L) :
    _root_.ZLattice.comap ℝ L (σ.trans σ).toLinearEquiv.toLinearMap = L := by
  have hdual : _root_.ZLattice.comap ℝ L σ.toLinearEquiv.toLinearMap = dual L :=
    (comap_dual_eq_self_iff σ).mp hσ
  ext x
  simp only [mem_comap, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.trans_apply]
  have h1 : σ (σ x) ∈ L ↔
      σ x ∈ _root_.ZLattice.comap ℝ L σ.toLinearEquiv.toLinearMap := Iff.rfl
  rw [h1, hdual]
  have h2 : σ x ∈ dual L ↔
      x ∈ _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap := Iff.rfl
  rw [h2, hσ]

/-- Every unimodular lattice is orthogonally isodual (via the identity linear isometry). -/
theorem IsUnimodular.isOrthogonallyIsodual {L : Submodule ℤ E} (h : IsUnimodular L) :
    IsOrthogonallyIsodual L :=
  ⟨LinearIsometryEquiv.refl ℝ E, fun _ ↦ rfl, by rw [h.dual_eq]; exact Submodule.comap_id L⟩

private lemma isSignIsodual_of_isIsometric {ε : ℝ} {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) (hL : IsSignIsodual ε L) : IsSignIsodual ε M := by
  obtain ⟨e, rfl⟩ := isIsometric_def.mp h
  obtain ⟨σ, hsq, hmem⟩ := isSignIsodual_iff_forall_mem.mp hL
  refine isSignIsodual_iff_forall_mem.mpr ⟨e.symm.trans (σ.trans e), fun y ↦ ?_, fun y ↦ ?_⟩
  · simp [hsq]
  · simp only [LinearIsometryEquiv.trans_apply]
    have hm := hmem (e.symm y)
    simp only [mem_comap, dual_comap, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, e.apply_symm_apply] at hm
    exact hm

private lemma isSignIsodual_iff_of_isIsometric {ε : ℝ} {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) : IsSignIsodual ε L ↔ IsSignIsodual ε M :=
  ⟨isSignIsodual_of_isIsometric h, isSignIsodual_of_isIsometric h.symm⟩

/-- Orthogonal isoduality is invariant under isometric equivalence. -/
theorem IsIsometric.isOrthogonallyIsodual_iff {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) : IsOrthogonallyIsodual L ↔ IsOrthogonallyIsodual M := by
  rw [isOrthogonallyIsodual_iff_isSignIsodual, isOrthogonallyIsodual_iff_isSignIsodual]
  exact isSignIsodual_iff_of_isIsometric h

/-- Symplectic isoduality is invariant under isometric equivalence. -/
theorem IsIsometric.isSymplecticallyIsodual_iff {L : Submodule ℤ E} {M : Submodule ℤ F}
    (h : IsIsometric L M) : IsSymplecticallyIsodual L ↔ IsSymplecticallyIsodual M := by
  rw [isSymplecticallyIsodual_iff_isSignIsodual, isSymplecticallyIsodual_iff_isSignIsodual]
  exact isSignIsodual_iff_of_isIsometric h

/-- Pulling back along a linear isometry equivalence preserves and reflects orthogonal
isoduality. -/
@[simp, grind =]
theorem isOrthogonallyIsodual_comap_iff (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E) :
    IsOrthogonallyIsodual (_root_.ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) ↔
      IsOrthogonallyIsodual L :=
  (isIsometric_comap_self L e).isOrthogonallyIsodual_iff

/-- Pulling back along a linear isometry equivalence preserves and reflects symplectic
isoduality. -/
@[simp, grind =]
theorem isSymplecticallyIsodual_comap_iff (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E) :
    IsSymplecticallyIsodual (_root_.ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) ↔
      IsSymplecticallyIsodual L :=
  (isIsometric_comap_self L e).isSymplecticallyIsodual_iff

private lemma isSignIsodual_orthSum {ε : ℝ} {L : Submodule ℤ E} {M : Submodule ℤ F}
    (hL : IsSignIsodual ε L) (hM : IsSignIsodual ε M) : IsSignIsodual ε (orthSum L M) := by
  obtain ⟨σ₁, hsq₁, hmem₁⟩ := isSignIsodual_iff_forall_mem.mp hL
  obtain ⟨σ₂, hsq₂, hmem₂⟩ := isSignIsodual_iff_forall_mem.mp hM
  refine isSignIsodual_iff_forall_mem.mpr ⟨σ₁.withLpProdCongr 2 σ₂, fun x ↦ ?_, fun x ↦ ?_⟩
  · apply WithLp.ofLp_injective 2
    ext <;> simp [hsq₁, hsq₂]
  · rw [dual_orthSum, mem_orthSum, mem_orthSum, LinearIsometryEquiv.withLpProdCongr_apply]
    exact and_congr (hmem₁ x.fst) (hmem₂ x.snd)

/-- The orthogonal direct sum of two orthogonally isodual submodules is orthogonally isodual. -/
theorem IsOrthogonallyIsodual.orthSum {L : Submodule ℤ E} {M : Submodule ℤ F}
    (hL : IsOrthogonallyIsodual L) (hM : IsOrthogonallyIsodual M) :
    IsOrthogonallyIsodual (orthSum L M) :=
  isOrthogonallyIsodual_iff_isSignIsodual.mpr <|
    isSignIsodual_orthSum (isOrthogonallyIsodual_iff_isSignIsodual.mp hL)
      (isOrthogonallyIsodual_iff_isSignIsodual.mp hM)

/-- The orthogonal direct sum of two symplectically isodual submodules is symplectically
isodual. -/
theorem IsSymplecticallyIsodual.orthSum {L : Submodule ℤ E} {M : Submodule ℤ F}
    (hL : IsSymplecticallyIsodual L) (hM : IsSymplecticallyIsodual M) :
    IsSymplecticallyIsodual (orthSum L M) :=
  isSymplecticallyIsodual_iff_isSignIsodual.mpr <|
    isSignIsodual_orthSum (isSymplecticallyIsodual_iff_isSignIsodual.mp hL)
      (isSymplecticallyIsodual_iff_isSignIsodual.mp hM)

private lemma isSignIsodual_dual_iff [FiniteDimensional ℝ E] {ε : ℝ} {L : Submodule ℤ E}
    [DiscreteTopology L] :
    IsSignIsodual ε (dual L) ↔ IsSignIsodual ε L := by
  refine exists_congr fun σ ↦ and_congr_right fun _ ↦ ?_
  rw [dual_dual, ← comap_dual_eq_self_iff]

/-- A discrete lattice in a finite-dimensional real inner product space is orthogonally
isodual if and only if its Euclidean dual is orthogonally isodual. -/
@[simp, grind =]
theorem isOrthogonallyIsodual_dual_iff [FiniteDimensional ℝ E] {L : Submodule ℤ E}
    [DiscreteTopology L] :
    IsOrthogonallyIsodual (dual L) ↔ IsOrthogonallyIsodual L := by
  rw [isOrthogonallyIsodual_iff_isSignIsodual, isOrthogonallyIsodual_iff_isSignIsodual]
  exact isSignIsodual_dual_iff

/-- A discrete lattice in a finite-dimensional real inner product space is symplectically
isodual if and only if its Euclidean dual is symplectically isodual. -/
@[simp, grind =]
theorem isSymplecticallyIsodual_dual_iff [FiniteDimensional ℝ E] {L : Submodule ℤ E}
    [DiscreteTopology L] :
    IsSymplecticallyIsodual (dual L) ↔ IsSymplecticallyIsodual L := by
  rw [isSymplecticallyIsodual_iff_isSignIsodual, isSymplecticallyIsodual_iff_isSignIsodual]
  exact isSignIsodual_dual_iff

/-- For every full discrete lattice `L` in a finite-dimensional real inner product space, the
hyperbolic dual pair `orthSum L (dual L)` is orthogonally isodual via `(x, y) ↦ (y, x)`. -/
theorem isOrthogonallyIsodual_orthSum_dual [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] :
    IsOrthogonallyIsodual (orthSum L (dual L)) := by
  refine isOrthogonallyIsodual_iff_forall_mem.mpr
    ⟨LinearIsometryEquiv.withLpProdComm 2 ℝ E E, fun x ↦ ?_, fun x ↦ ?_⟩
  · apply WithLp.ofLp_injective 2
    ext <;> simp
  · rw [dual_orthSum, dual_dual, mem_orthSum, mem_orthSum, LinearIsometryEquiv.withLpProdComm_apply]
    exact and_comm

/-- For every discrete lattice `L` in a finite-dimensional real inner product space, the
hyperbolic dual pair `orthSum L (dual L)` is symplectically isodual via `(x, y) ↦ (-y, x)`. -/
theorem isSymplecticallyIsodual_orthSum_dual [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] :
    IsSymplecticallyIsodual (orthSum L (dual L)) := by
  refine isSymplecticallyIsodual_iff_forall_mem.mpr
    ⟨symplecticSwapLinearIsometryEquiv E, symplecticSwapLinearIsometryEquiv_apply_apply, fun x ↦ ?_⟩
  rw [symplecticSwapLinearIsometryEquiv_apply, dual_orthSum, dual_dual, mem_orthSum, mem_orthSum]
  change x.fst ∈ L ∧ x.snd ∈ dual L ↔ -x.snd ∈ dual L ∧ x.fst ∈ L
  rw [neg_mem_iff, and_comm]

/-- **Even-dimension obstruction**: if a finite-dimensional real inner product space `E` admits any
symplectically isodual `ℤ`-submodule `L ⊆ E`, then `Module.finrank ℝ E` is even. -/
theorem IsSymplecticallyIsodual.even_finrank [FiniteDimensional ℝ E] {L : Submodule ℤ E}
    (h : IsSymplecticallyIsodual L) : Even (Module.finrank ℝ E) := by
  obtain ⟨σ, hσ, -⟩ := h
  set f : E →ₗ[ℝ] E := σ.toLinearEquiv.toLinearMap
  have hcomp : f.comp f = (-1 : ℝ) • LinearMap.id := by
    ext x
    simpa [f] using hσ x
  have hdet : LinearMap.det f * LinearMap.det f = (-1 : ℝ) ^ Module.finrank ℝ E := by
    have hdet' := congrArg LinearMap.det hcomp
    rwa [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at hdet'
  by_contra hneven
  have hodd : Odd (Module.finrank ℝ E) := Nat.not_even_iff_odd.mp hneven
  rw [hodd.neg_one_pow] at hdet
  nlinarith [mul_self_nonneg (LinearMap.det f)]

/-- In a finite-dimensional real inner product space of odd dimension, no `ℤ`-submodule is
symplectically isodual. -/
theorem not_isSymplecticallyIsodual_of_odd_finrank [FiniteDimensional ℝ E]
    (hodd : Odd (Module.finrank ℝ E)) (L : Submodule ℤ E) :
    ¬ IsSymplecticallyIsodual L :=
  fun h ↦ Nat.not_even_iff_odd.mpr hodd h.even_finrank

/-- The standard integer lattice `ℤ ⊆ ℝ` is orthogonally isodual. -/
theorem isOrthogonallyIsodual_span_one :
    IsOrthogonallyIsodual (Submodule.span ℤ {(1 : ℝ)} : Submodule ℤ ℝ) :=
  IsUnimodular.isOrthogonallyIsodual isUnimodular_span_one

/-- The standard integer lattice `ℤ ⊆ ℝ` is not symplectically isodual. -/
theorem not_isSymplecticallyIsodual_span_one :
    ¬ IsSymplecticallyIsodual (Submodule.span ℤ {(1 : ℝ)} : Submodule ℤ ℝ) :=
  not_isSymplecticallyIsodual_of_odd_finrank (by rw [Module.finrank_self]; exact odd_one) _

end IsodualTypes

/-! ### Bergé–Martinet unimodular integer pairings -/

section IsodualPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma apply_mem_dualSubmodule_of_comap_dual_eq_self {L : Submodule ℤ E} {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L) :
    ∀ x ∈ L, (σ.toLinearEquiv.toLinearMap.restrictScalars ℤ) x ∈
      BilinForm.dualSubmodule (innerₗ E) L := by
  intro x hx
  rw [← dual_def, LinearMap.restrictScalars_apply,
    ← mem_comap ℝ (dual L) σ.toLinearEquiv.toLinearMap, hσ]
  exact hx

/-- The canonical `ℤ`-bilinear pairing `b_{σ, L} : L × L → ℤ` attached to a linear isometry
equivalence `σ : E ≃ₗᵢ[ℝ] E` pulling `dual L` back to `L`, characterized by
`((isodualPairing hσ x y : ℤ) : ℝ) = ⟪σ x, y⟫`. -/
noncomputable def isodualPairing {L : Submodule ℤ E} {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L) :
    LinearMap.BilinForm ℤ L :=
  (BilinForm.dualSubmoduleToDual (innerₗ E) L).comp
    ((σ.toLinearEquiv.toLinearMap.restrictScalars ℤ).restrict
      (apply_mem_dualSubmodule_of_comap_dual_eq_self hσ))

/-- Explicit definition of `PaperLib.ZLattice.isodualPairing` via
`BilinForm.dualSubmoduleToDual`. -/
theorem isodualPairing_def {L : Submodule ℤ E} {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L) :
    isodualPairing hσ =
      (BilinForm.dualSubmoduleToDual (innerₗ E) L).comp
        ((σ.toLinearEquiv.toLinearMap.restrictScalars ℤ).restrict fun _ hx ↦ by
          rw [← dual_def, LinearMap.restrictScalars_apply,
            ← mem_comap ℝ (dual L) σ.toLinearEquiv.toLinearMap, hσ]
          exact hx) :=
  (rfl)

/-- Casting `PaperLib.ZLattice.isodualPairing hσ x y` to `ℝ` recovers the inner product
`⟪σ x, (y : E)⟫`. -/
@[simp, grind =]
theorem intCast_isodualPairing_apply {L : Submodule ℤ E} {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L) (x y : L) :
    ((isodualPairing hσ x y : ℤ) : ℝ) = ⟪σ x, (y : E)⟫ := by
  have h := BilinForm.dualSubmodulePairing_spec (innerₗ E)
    (((σ.toLinearEquiv.toLinearMap.restrictScalars ℤ).restrict
      (apply_mem_dualSubmodule_of_comap_dual_eq_self hσ)) x) y
  rw [algebraMap_int_eq, eq_intCast, innerₗ_apply_apply] at h
  exact h

/-- `PaperLib.ZLattice.isodualPairing hσ` is the unique `ℤ`-bilinear form `b` on `L` whose real
values satisfy `((b x y : ℤ) : ℝ) = ⟪σ x, y⟫` for all `x, y : L`. -/
theorem eq_isodualPairing_of_intCast_eq {L : Submodule ℤ E} {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L)
    {b : LinearMap.BilinForm ℤ L}
    (hb : ∀ x y : L, ((b x y : ℤ) : ℝ) = ⟪σ x, (y : E)⟫) :
    b = isodualPairing hσ := by
  ext x y
  apply Int.cast_injective (α := ℝ)
  rw [hb x y, intCast_isodualPairing_apply]

private lemma inner_apply_eq_inner_symm (σ : E ≃ₗᵢ[ℝ] E) (x y : E) :
    ⟪σ y, x⟫ = ⟪σ.symm x, y⟫ := by
  calc ⟪σ y, x⟫ = ⟪x, σ y⟫ := real_inner_comm x (σ y)
    _ = ⟪σ (σ.symm x), σ y⟫ := by rw [σ.apply_symm_apply]
    _ = ⟪σ.symm x, y⟫ := σ.inner_map_map (σ.symm x) y

private lemma forall_inner_sub_smul_symm_eq_zero_iff {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] (σ : E ≃ₗᵢ[ℝ] E) (ε : ℝ) :
    (∀ x ∈ L, ∀ y ∈ L, ⟪σ x - ε • σ.symm x, y⟫ = 0) ↔ ∀ v : E, σ (σ v) = ε • v := by
  have hspan : Submodule.span ℝ (L : Set E) = ⊤ := IsZLattice.span_top (K := ℝ) (L := L)
  set φ : E →ₗ[ℝ] E := σ.toLinearEquiv.toLinearMap - ε • σ.symm.toLinearEquiv.toLinearMap
  have hL : (∀ x ∈ L, ∀ y ∈ L, ⟪σ x - ε • σ.symm x, y⟫ = 0) ↔ ∀ u w : E, ⟪φ u, w⟫ = 0 := by
    refine ⟨fun h u w ↦ ?_, fun h x _ y _ ↦ h x y⟩
    have hu : ∀ z ∈ L, ⟪φ u, z⟫ = 0 := by
      intro z hz
      have hmap : ((innerₗ E).flip z).comp φ = 0 := by
        apply LinearMap.ext_on hspan
        intro x hx
        simpa [φ, real_inner_comm] using h x hx z hz
      simpa [real_inner_comm] using DFunLike.congr_fun hmap u
    have hmap2 : innerₗ E (φ u) = 0 := by
      apply LinearMap.ext_on hspan
      intro z hz
      simpa using hu z hz
    simpa using DFunLike.congr_fun hmap2 w
  rw [hL]
  refine ⟨fun h v ↦ ?_, fun h u w ↦ ?_⟩
  · have h0 : φ (σ v) = 0 := by
      apply TauCeti.nondegenerate_inner.1 (φ (σ v))
      intro w
      exact h (σ v) w
    have hsub : σ (σ v) - ε • v = 0 := by simpa [φ] using h0
    exact sub_eq_zero.mp hsub
  · have hu : φ u = 0 := by
      have hv := h (σ.symm u)
      rw [σ.apply_symm_apply] at hv
      simp [φ, hv]
    simp [hu]

section FullLattice

variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

private lemma forall_isodualPairing_eq_mul_swap_iff {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L) (ε : ℤ) :
    (∀ x y : L, isodualPairing hσ x y = ε * isodualPairing hσ y x) ↔
      ∀ v : E, σ (σ v) = (ε : ℝ) • v := by
  rw [← forall_inner_sub_smul_symm_eq_zero_iff (L := L) σ (ε : ℝ)]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy : ((isodualPairing hσ ⟨x, hx⟩ ⟨y, hy⟩ : ℤ) : ℝ) =
        ((ε * isodualPairing hσ ⟨y, hy⟩ ⟨x, hx⟩ : ℤ) : ℝ) :=
      congrArg Int.cast (h ⟨x, hx⟩ ⟨y, hy⟩)
    rw [Int.cast_mul, intCast_isodualPairing_apply, intCast_isodualPairing_apply] at hxy
    rw [inner_sub_left, real_inner_smul_left, hxy, inner_apply_eq_inner_symm, sub_self]
  · apply Int.cast_injective (α := ℝ)
    rw [Int.cast_mul, intCast_isodualPairing_apply, intCast_isodualPairing_apply]
    have h0 := h x x.2 y y.2
    rw [inner_sub_left, real_inner_smul_left, ← inner_apply_eq_inner_symm] at h0
    exact sub_eq_zero.mp h0

/-- **Bergé–Martinet symmetry criterion**: for a full discrete lattice `L ⊆ E`, the integer pairing
`PaperLib.ZLattice.isodualPairing hσ` is symmetric if and only if `σ` is an involution
(`σ (σ v) = v` for all `v : E`). -/
theorem isSymm_isodualPairing_iff {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L) :
    (isodualPairing hσ).IsSymm ↔ ∀ v : E, σ (σ v) = v := by
  rw [BilinForm.isSymm_def]
  simpa using forall_isodualPairing_eq_mul_swap_iff hσ 1

/-- **Bergé–Martinet alternation criterion**: for a full discrete lattice `L ⊆ E`, the integer
pairing `PaperLib.ZLattice.isodualPairing hσ` is alternating (`b x x = 0` for all `x : L`) if and
only if `σ` squares to `-id` (`σ (σ v) = -v` for all `v : E`). -/
theorem isAlt_isodualPairing_iff {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L) :
    (isodualPairing hσ).IsAlt ↔ ∀ v : E, σ (σ v) = -v := by
  rw [BilinForm.IsAlt, LinearMap.isAlt_iff_eq_neg_flip]
  simpa [LinearMap.ext_iff] using forall_isodualPairing_eq_mul_swap_iff hσ (-1)

end FullLattice

section FiniteDimensional

variable [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

private noncomputable def isodualEquivDualSubmodule {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L) :
    L ≃ₗ[ℤ] BilinForm.dualSubmodule (innerₗ E) L :=
  (LinearEquiv.ofEq L
    (_root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap) hσ.symm).trans
    (((σ.toLinearEquiv.restrictScalars ℤ).ofSubmodule' (dual L)).trans
      (LinearEquiv.ofEq (dual L) (BilinForm.dualSubmodule (innerₗ E) L) (dual_def L)))

/-- For a full discrete lattice `L` in a finite-dimensional real inner product space, the curried
isoduality pairing `x ↦ isodualPairing hσ x` is a `ℤ`-linear equivalence `L ≃ₗ[ℤ] Module.Dual ℤ L`
(unimodularity of `isodualPairing hσ`). -/
noncomputable def isodualPairingEquivDual {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L) :
    L ≃ₗ[ℤ] Module.Dual ℤ L :=
  (isodualEquivDualSubmodule hσ).trans (dualSubmoduleEquivDual L)

/-- The underlying `ℤ`-linear map of `isodualPairingEquivDual hσ` is `isodualPairing hσ`. -/
@[simp]
theorem isodualPairingEquivDual_toLinearMap {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L) :
    (isodualPairingEquivDual hσ).toLinearMap = isodualPairing hσ := by
  ext x y
  apply Int.cast_injective (α := ℝ)
  rw [LinearEquiv.coe_coe, isodualPairingEquivDual, LinearEquiv.trans_apply,
    dualSubmoduleEquivDual_apply, BilinForm.dualSubmoduleToDual_apply_apply,
    intCast_isodualPairing_apply]
  have h := BilinForm.dualSubmodulePairing_spec (innerₗ E) (isodualEquivDualSubmodule hσ x) y
  rw [algebraMap_int_eq, eq_intCast, innerₗ_apply_apply] at h
  exact h

/-- Pointwise evaluation of `PaperLib.ZLattice.isodualPairingEquivDual`. -/
@[simp]
theorem isodualPairingEquivDual_apply {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (dual L) σ.toLinearEquiv.toLinearMap = L) (x y : L) :
    isodualPairingEquivDual hσ x y = isodualPairing hσ x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (isodualPairingEquivDual_toLinearMap hσ) x) y

end FiniteDimensional

end IsodualPairing

end PaperLib.ZLattice

namespace PaperLib.Subrepresentation

open _root_.Subrepresentation _root_.Representation _root_.ZLattice

/-! ### Equivariant isoduality pairings and self-duality -/

section IsodualEquiv

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : _root_.Representation ℝ G E}

/-- When a group representation `ρ` preserves `innerₗ E`, `L` is a `G`-stable `ℤ`-submodule, and an
isoduality operator `σ` commutes with every `ρ g`, the integer pairing
`PaperLib.ZLattice.isodualPairing hσ` is a `G`-invariant bilinear form on `L.toRepresentation`. -/
theorem isInvariantForm_isodualPairing
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ))
    {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (_root_.ZLattice.dual L.toSubmodule)
      σ.toLinearEquiv.toLinearMap = L.toSubmodule)
    (hcomm : ∀ g v, σ (ρ g v) = ρ g (σ v)) :
    TauCeti.Representation.IsInvariantForm L.toRepresentation
      (PaperLib.ZLattice.isodualPairing hσ) := by
  rw [TauCeti.Representation.isInvariantForm_iff]
  intro g x y
  apply Int.cast_injective (α := ℝ)
  rw [PaperLib.ZLattice.intCast_isodualPairing_apply,
    PaperLib.ZLattice.intCast_isodualPairing_apply]
  have hx : ((L.toRepresentation g x : L.toSubmodule) : E) = ρ g x := by
    rw [_root_.Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply,
      _root_.Representation.restrictScalars_apply]
  have hy : ((L.toRepresentation g y : L.toSubmodule) : E) = ρ g y := by
    rw [_root_.Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply,
      _root_.Representation.restrictScalars_apply]
  rw [hx, hy, hcomm g x]
  simpa only [innerₗ_apply_apply] using hρ.apply g (σ x) y

/-- For a full discrete `G`-stable `ℤ`-lattice `L` in a finite-dimensional real inner product space
equipped with an `innerₗ E`-preserving representation `ρ` and a `G`-commuting isoduality operator
`σ`, the curried pairing `PaperLib.ZLattice.isodualPairingEquivDual hσ` is an equivalence of
`ℤ`-representations `L.toRepresentation.Equiv L.toRepresentation.dual`. -/
noncomputable def isodualEquivDual [FiniteDimensional ℝ E]
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ))
    [DiscreteTopology L.toSubmodule] [IsZLattice ℝ L.toSubmodule]
    {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (_root_.ZLattice.dual L.toSubmodule)
      σ.toLinearEquiv.toLinearMap = L.toSubmodule)
    (hcomm : ∀ g v, σ (ρ g v) = ρ g (σ v)) :
    L.toRepresentation.Equiv L.toRepresentation.dual :=
  .mk (PaperLib.ZLattice.isodualPairingEquivDual hσ) fun g ↦ by
    rw [PaperLib.ZLattice.isodualPairingEquivDual_toLinearMap]
    exact LinearMap.ext <|
      ((TauCeti.Representation.isInvariantForm_iff_isIntertwiningMap
        L.toRepresentation (PaperLib.ZLattice.isodualPairing hσ)).mp
        (isInvariantForm_isodualPairing hρ L hσ hcomm)).isIntertwining g

/-- The underlying `ℤ`-linear equivalence of `isodualEquivDual hρ L hσ hcomm` is
`PaperLib.ZLattice.isodualPairingEquivDual hσ`. -/
@[simp]
theorem isodualEquivDual_toLinearEquiv [FiniteDimensional ℝ E]
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ))
    [DiscreteTopology L.toSubmodule] [IsZLattice ℝ L.toSubmodule]
    {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (_root_.ZLattice.dual L.toSubmodule)
      σ.toLinearEquiv.toLinearMap = L.toSubmodule)
    (hcomm : ∀ g v, σ (ρ g v) = ρ g (σ v)) :
    (isodualEquivDual hρ L hσ hcomm).toLinearEquiv =
      PaperLib.ZLattice.isodualPairingEquivDual hσ :=
  (rfl)

/-- Casting `isodualEquivDual hρ L hσ hcomm x y` to `ℝ` recovers the inner product
`⟪σ x, (y : E)⟫`. -/
@[simp]
theorem intCast_isodualEquivDual_apply [FiniteDimensional ℝ E]
    (hρ : TauCeti.Representation.IsInvariantForm ρ (innerₗ E))
    (L : _root_.Subrepresentation (ρ.restrictScalars ℤ))
    [DiscreteTopology L.toSubmodule] [IsZLattice ℝ L.toSubmodule]
    {σ : E ≃ₗᵢ[ℝ] E}
    (hσ : _root_.ZLattice.comap ℝ (_root_.ZLattice.dual L.toSubmodule)
      σ.toLinearEquiv.toLinearMap = L.toSubmodule)
    (hcomm : ∀ g v, σ (ρ g v) = ρ g (σ v))
    (x y : L.toSubmodule) :
    ((isodualEquivDual hρ L hσ hcomm x y : ℤ) : ℝ) = ⟪σ x, (y : E)⟫ := by
  have hx : isodualEquivDual hρ L hσ hcomm x y =
      PaperLib.ZLattice.isodualPairingEquivDual hσ x y := rfl
  rw [hx, PaperLib.ZLattice.isodualPairingEquivDual_apply,
    PaperLib.ZLattice.intCast_isodualPairing_apply]

end IsodualEquiv

end PaperLib.Subrepresentation

end
