module

public import PaperLib.RepresentationTheory.Rep.Antiunitary.TwistProjector
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Basic

/-!
# Unitary Projective Corepresentations, Invariant Subspaces, and Maschke Splitting

This module develops finite-dimensional unitary projective corepresentations (Wigner
corepresentations) for an anti-unitary group $(G, H)$ with unitary subgroup $H \le G$ of index $2$
(Wigner, *Group Theory and Its Application to the Quantum Mechanics of Atomic Spectra*; Dimmock and
Wheeler, *Phys. Rev.* 127 (1962), 391--404). All results are proved under standard Lean axioms.

## Main declarations

* **Parity matrix action and corepresentation algebra**:
  `PaperLib.Antiunitary.map_scalarAction_of_mem`,
  `PaperLib.Antiunitary.map_scalarAction_of_notMem`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.coe_omega_self_eq_one_or_neg_one_of_sq_eq_one`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.conjTranspose_eq_smul_inv_of_mem`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.unitarySubrep`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.isProjectiveRep_unitarySubrep`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.restrictSubgroup`,
  `PaperLib.Antiunitary.eq_one_or_neg_one_of_mul_map_star_eq_smul_one`.
* **Hilbert-space action, Maschke complementation, and complete reducibility**:
  `PaperLib.Antiunitary.corepAction`, `PaperLib.Antiunitary.IsCorepInvariant`,
  `PaperLib.Antiunitary.isCorepInvariant_iff_of_notMem`,
  `PaperLib.Antiunitary.IsCorepInvariant.orthogonal`,
  `PaperLib.Antiunitary.IsIrreducibleCorep`, `PaperLib.Antiunitary.IsMinimalCorepSubspace`,
  `PaperLib.Antiunitary.IsCorepInvariant.exists_orthogonal_minimal_decomposition`.
-/

public section

open scoped Matrix Kronecker InnerProductSpace

namespace PaperLib.Antiunitary


/-! ### Section 1: Parity Matrix Action and Unitary Projective Corepresentations -/

section CorepAlgebra

variable {G ι m n p : Type*} [Group G]

@[simp, grind =]
theorem map_scalarAction_of_mem {H : Subgroup G} {g : G} (hg : g ∈ H) (A : Matrix m n ℂ) :
    A.map (scalarAction H g) = A := by ext i j; simp [hg]

@[simp, grind =]
theorem map_scalarAction_of_notMem {H : Subgroup G} {g : G} (hg : g ∉ H) (A : Matrix m n ℂ) :
    A.map (scalarAction H g) = A.map star := by ext i j; simp [hg]

/-- Entrywise `scalarAction H 1` fixes every complex matrix. -/
theorem map_scalarAction_one (H : Subgroup G) (A : Matrix m n ℂ) :
    A.map (scalarAction H 1) = A := map_scalarAction_of_mem H.one_mem A

theorem map_scalarAction_one_matrix [DecidableEq ι] (H : Subgroup G) (g : G) :
    (1 : Matrix ι ι ℂ).map (scalarAction H g) = 1 := by
  classical by_cases hg : g ∈ H <;> simp [hg]

/-- Entrywise `scalarAction H g` distributes over matrix addition. -/
theorem map_scalarAction_add (H : Subgroup G) (g : G) (A B : Matrix m n ℂ) :
    (A + B).map (scalarAction H g) = A.map (scalarAction H g) + B.map (scalarAction H g) := by
  ext i j; simp

/-- Entrywise `scalarAction H g` is semilinear with respect to `scalarAction H g`. -/
theorem map_scalarAction_smul (H : Subgroup G) (g : G) (c : ℂ) (A : Matrix m n ℂ) :
    (c • A).map (scalarAction H g) = scalarAction H g c • A.map (scalarAction H g) := by
  ext i j; simp

/-- Entrywise `scalarAction H g` preserves matrix multiplication. -/
theorem map_scalarAction_mul [Fintype n] (H : Subgroup G) (g : G) (A : Matrix m n ℂ)
    (B : Matrix n p ℂ) :
    (A * B).map (scalarAction H g) = A.map (scalarAction H g) * B.map (scalarAction H g) := by
  ext i k; simp [Matrix.mul_apply, ← scalarRingEquiv_apply, map_sum]

/-- Entrywise `scalarAction H g` commutes with conjugate transposition `ᴴ`. -/
theorem conjTranspose_map_scalarAction (H : Subgroup G) (g : G) (A : Matrix m n ℂ) :
    (A.map (scalarAction H g))ᴴ = Aᴴ.map (scalarAction H g) := by
  classical by_cases hg : g ∈ H
  · simp [hg]
  · ext i j; simp [hg]

theorem map_scalarAction_self (H : Subgroup G) (g : G) (A : Matrix m n ℂ) :
    (A.map (scalarAction H g)).map (scalarAction H g) = A := by ext i j; simp

/-- Composition law for entrywise `scalarAction` when `H.index = 2`. -/
theorem map_scalarAction_map_scalarAction {H : Subgroup G} (hH : H.index = 2) (g₁ g₂ : G)
    (A : Matrix m n ℂ) :
    (A.map (scalarAction H g₂)).map (scalarAction H g₁) = A.map (scalarAction H (g₁ * g₂)) := by
  ext i j; simp [scalarAction_mul hH]

/-- Entrywise `scalarAction H g` preserves `Matrix.unitaryGroup ι ℂ`. -/
theorem map_scalarAction_mem_unitaryGroup [Fintype ι] [DecidableEq ι] (H : Subgroup G) (g : G)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U.map (scalarAction H g) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_map_scalarAction,
    ← map_scalarAction_mul, ← map_scalarAction_one_matrix H g]
  congr 1; simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

theorem scalarAction_comap_subtype (H G' : Subgroup G) (g : G') (c : ℂ) :
    scalarAction (H.comap G'.subtype) g c = scalarAction H (g : G) c := by
  by_cases hg : (g : G) ∈ H
  · rw [scalarAction_of_mem _ (Subgroup.mem_comap.mpr hg), scalarAction_of_mem _ hg]
  · rw [scalarAction_of_notMem _ (mt Subgroup.mem_comap.mp hg), scalarAction_of_notMem _ hg]

theorem circleAction_comap_subtype (H G' : Subgroup G) (g : G') (z : Circle) :
    circleAction (H.comap G'.subtype) g z = circleAction H (g : G) z := by
  by_cases hg : (g : G) ∈ H
  · rw [circleAction_of_mem _ (Subgroup.mem_comap.mpr hg), circleAction_of_mem _ hg]
  · rw [circleAction_of_notMem _ (mt Subgroup.mem_comap.mp hg), circleAction_of_notMem _ hg]

private lemma circle_star_mul_self (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

private lemma circle_mul_star_self (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [mul_comm, circle_star_mul_self]

/-- Predicate asserting that `M : G → Matrix ι ι ℂ` is a finite-dimensional **unitary projective
corepresentation** (Wigner corepresentation) of `(G, H)` with factor set `ω : G → G → Circle`. -/
structure IsUnitaryProjectiveCorep [Fintype ι] [DecidableEq ι] (H : Subgroup G)
    (M : G → Matrix ι ι ℂ) (ω : G → G → Circle) : Prop where
  /-- The unitary subgroup `H` has index `2` in `G`. -/
  index_eq_two : H.index = 2
  /-- The factor set `ω` satisfies the normalized anti-unitary twisted `2`-cocycle condition. -/
  isAntiunitaryFactorSet : IsAntiunitaryFactorSet H ω
  /-- Every representing matrix `M g` is unitary. -/
  mem_unitaryGroup : ∀ g : G, M g ∈ Matrix.unitaryGroup ι ℂ
  /-- Normalization `M 1 = 1` at the group identity. -/
  map_one : M 1 = 1
  /-- Twisted projective corepresentation multiplication law. -/
  mul_map_scalarAction :
    ∀ g₁ g₂ : G, M g₁ * (M g₂).map (scalarAction H g₁) = (ω g₁ g₂ : ℂ) • M (g₁ * g₂)

/-- Logical characterization of `PaperLib.Antiunitary.IsUnitaryProjectiveCorep`. -/
theorem isUnitaryProjectiveCorep_iff [Fintype ι] [DecidableEq ι] (H : Subgroup G)
    (M : G → Matrix ι ι ℂ) (ω : G → G → Circle) :
    IsUnitaryProjectiveCorep H M ω ↔
      H.index = 2 ∧ IsAntiunitaryFactorSet H ω ∧
        (∀ g : G, M g ∈ Matrix.unitaryGroup ι ℂ) ∧ M 1 = 1 ∧
        ∀ g₁ g₂ : G, M g₁ * (M g₂).map (scalarAction H g₁) = (ω g₁ g₂ : ℂ) • M (g₁ * g₂) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

namespace IsUnitaryProjectiveCorep

variable [Fintype ι] [DecidableEq ι] {H : Subgroup G} {M : G → Matrix ι ι ℂ} {ω : G → G → Circle}

/-- Right unitarity `M g * (M g)ᴴ = 1` for a unitary projective corepresentation. -/
theorem mul_conjTranspose_self (hM : IsUnitaryProjectiveCorep H M ω) (g : G) :
    M g * (M g)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hM.mem_unitaryGroup g)

/-- Left unitarity `(M g)ᴴ * M g = 1` for a unitary projective corepresentation. -/
theorem conjTranspose_mul_self (hM : IsUnitaryProjectiveCorep H M ω) (g : G) :
    (M g)ᴴ * M g = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hM.mem_unitaryGroup g)

/-- Unitary multiplication law `M h₁ * M g = (ω h₁ g : ℂ) • M (h₁ * g)` when `h₁ ∈ H`. -/
theorem mul_of_mem (hM : IsUnitaryProjectiveCorep H M ω) {h₁ : G} (hh₁ : h₁ ∈ H) (g : G) :
    M h₁ * M g = (ω h₁ g : ℂ) • M (h₁ * g) := by simpa [hh₁] using hM.mul_map_scalarAction h₁ g

/-- Anti-unitary multiplication `M u * (M g).map star = (ω u g : ℂ) • M (u * g)` (`u ∉ H`). -/
theorem mul_of_notMem (hM : IsUnitaryProjectiveCorep H M ω) {u : G} (hu : u ∉ H) (g : G) :
    M u * (M g).map star = (ω u g : ℂ) • M (u * g) := by
  simpa [hu] using hM.mul_map_scalarAction u g

/-- Square law `M u * (M u).map star = (ω u u : ℂ) • M (u ^ 2)` for `u ∉ H`. -/
theorem mul_map_star_self_of_notMem (hM : IsUnitaryProjectiveCorep H M ω) {u : G} (hu : u ∉ H) :
    M u * (M u).map star = (ω u u : ℂ) • M (u ^ 2) := by simpa [sq] using hM.mul_of_notMem hu u

/-- In Type I (`u ∉ H`, `u ^ 2 = 1`), `M u * (M u).map star = (ω u u : ℂ) • 1`. -/
theorem mul_map_star_self_of_sq_eq_one (hM : IsUnitaryProjectiveCorep H M ω) {u : G}
    (hu : u ∉ H) (hsq : u ^ 2 = 1) : M u * (M u).map star = (ω u u : ℂ) • 1 := by
  rw [hM.mul_map_star_self_of_notMem hu, hsq, hM.map_one]

/-- **Type-I Kramers sign**: when `u ∉ H` and `u ^ 2 = 1`, `(ω u u : ℂ)` equals `1` or `-1`. -/
theorem coe_omega_self_eq_one_or_neg_one_of_sq_eq_one (hM : IsUnitaryProjectiveCorep H M ω)
    {u : G} (hu : u ∉ H) (hsq : u ^ 2 = 1) : (ω u u : ℂ) = 1 ∨ (ω u u : ℂ) = -1 := by
  have := hM.isAntiunitaryFactorSet
  exact sq_eq_one_iff.mp (by
    simpa [Circle.coe_pow] using congrArg Subtype.val
      (IsAntiunitaryFactorSet.sq_apply_self_eq_one_of_sq_eq_one (H := H) ω hu hsq))

/-- General adjoint-inverse law `(M g)ᴴ = star (ω g g⁻¹ : ℂ) • (M g⁻¹).map (scalarAction H g)`. -/
theorem conjTranspose_eq_smul_inv (hM : IsUnitaryProjectiveCorep H M ω) (g : G) :
    (M g)ᴴ = star (ω g g⁻¹ : ℂ) • (M g⁻¹).map (scalarAction H g) := by
  have hmul := hM.mul_map_scalarAction g g⁻¹
  rw [mul_inv_cancel, hM.map_one] at hmul
  have h1 : (M g⁻¹).map (scalarAction H g) = (ω g g⁻¹ : ℂ) • (M g)ᴴ := by
    calc (M g⁻¹).map (scalarAction H g)
        = (M g)ᴴ * (M g * (M g⁻¹).map (scalarAction H g)) := by
          rw [← Matrix.mul_assoc, hM.conjTranspose_mul_self, Matrix.one_mul]
      _ = (ω g g⁻¹ : ℂ) • (M g)ᴴ := by rw [hmul, Matrix.mul_smul, Matrix.mul_one]
  rw [h1, smul_smul, circle_star_mul_self, one_smul]

/-- Adjoint-inverse law `(M h)ᴴ = star (ω h h⁻¹ : ℂ) • M h⁻¹` for `h ∈ H`. -/
theorem conjTranspose_eq_smul_inv_of_mem (hM : IsUnitaryProjectiveCorep H M ω) {h : G}
    (hh : h ∈ H) : (M h)ᴴ = star (ω h h⁻¹ : ℂ) • M h⁻¹ := by
  simpa [hh] using hM.conjTranspose_eq_smul_inv h

/-- Unitary subrepresentation `H → (EuclideanSpace ℂ ι ≃ₗ[ℂ] EuclideanSpace ℂ ι)` of `hM`. -/
noncomputable def unitarySubrep (hM : IsUnitaryProjectiveCorep H M ω) (h : H) :
    EuclideanSpace ℂ ι ≃ₗ[ℂ] EuclideanSpace ℂ ι :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨M h, hM.mem_unitaryGroup h⟩).toLinearEquiv

theorem unitarySubrep_def (hM : IsUnitaryProjectiveCorep H M ω) (h : H) :
    hM.unitarySubrep h =
      (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨M h, hM.mem_unitaryGroup h⟩).toLinearEquiv :=
  (rfl)

@[simp, grind =]
theorem unitarySubrep_apply (hM : IsUnitaryProjectiveCorep H M ω) (h : H)
    (v : EuclideanSpace ℂ ι) : hM.unitarySubrep h v = (M h).toEuclideanLin v := by
  rw [unitarySubrep_def]
  change Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨M h, hM.mem_unitaryGroup h⟩ v = _
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; apply PiLp.ext; intro i
  simp [Matrix.toLpLin_apply]

/-- **Unitary subgroup restriction**: `hM.unitarySubrep` satisfies `TauCeti.IsProjectiveRep` on
`EuclideanSpace ℂ ι` with factor set `fun h₁ h₂ ↦ Circle.toUnits (ω h₁ h₂)`. -/
theorem isProjectiveRep_unitarySubrep (hM : IsUnitaryProjectiveCorep H M ω) :
    TauCeti.IsProjectiveRep hM.unitarySubrep (fun h₁ h₂ : H ↦ Circle.toUnits (ω h₁ h₂)) where
  isFactorSet := by
    have := hM.isAntiunitaryFactorSet; exact IsAntiunitaryFactorSet.cocycle_unitary (H := H) ω
  map_one := by ext v i; change (hM.unitarySubrep 1 v).ofLp i = v.ofLp i; simp [hM.map_one]
  mul_apply h₁ h₂ v := by
    simp only [unitarySubrep_apply, Subgroup.coe_mul]
    change Matrix.toLpLin 2 2 (M h₁) (Matrix.toLpLin 2 2 (M h₂) v) =
      (ω h₁ h₂ : ℂ) • Matrix.toLpLin 2 2 (M (h₁ * h₂)) v
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hM.mul_of_mem h₁.2 h₂, map_smul,
      LinearMap.smul_apply]

/-- **Restriction to an anti-unitary subgroup**: if `G' : Subgroup G` intersects `H` in an
index-`2` subgroup `H.comap G'.subtype`, restricting `M` and `ω` yields a corepresentation. -/
theorem restrictSubgroup (hM : IsUnitaryProjectiveCorep H M ω) (G' : Subgroup G)
    (hH' : (H.comap G'.subtype).index = 2) :
    IsUnitaryProjectiveCorep (H.comap G'.subtype) (fun g : G' ↦ M g)
      (fun g₁ g₂ : G' ↦ ω g₁ g₂) where
  index_eq_two := hH'
  isAntiunitaryFactorSet := by
    have := hM.isAntiunitaryFactorSet
    exact { cocycle := fun g₁ g₂ g₃ ↦ by
              rw [circleAction_comap_subtype]
              exact IsAntiunitaryFactorSet.cocycle (H := H) (α := ω) (g₁ : G) g₂ g₃
            one_left := fun g ↦ IsAntiunitaryFactorSet.one_left (H := H) (α := ω) (g : G) }
  mem_unitaryGroup g := hM.mem_unitaryGroup g
  map_one := hM.map_one
  mul_map_scalarAction g₁ g₂ := by
    rw [show (M g₂).map (scalarAction (H.comap G'.subtype) g₁) =
        (M g₂).map (scalarAction H (g₁ : G)) by ext; exact scalarAction_comap_subtype _ _ _ _]
    exact hM.mul_map_scalarAction g₁ g₂

end IsUnitaryProjectiveCorep

/-- Matrix Kramers sign lemma: if `U ∈ Matrix.unitaryGroup ι ℂ` (`[Nonempty ι]`) satisfies
`U * U.map star = η • 1`, then `η = 1 ∨ η = -1`. -/
theorem eq_one_or_neg_one_of_mul_map_star_eq_smul_one [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) {η : ℂ}
    (hsq : U * U.map star = η • 1) : η = 1 ∨ η = -1 := by
  have hUH : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUstar : U.map star = η • Uᴴ := by
    calc U.map star = Uᴴ * (U * U.map star) := by rw [← Matrix.mul_assoc, hUH, Matrix.one_mul]
      _ = η • Uᴴ := by rw [hsq, Matrix.mul_smul, Matrix.mul_one]
  have hUH_eq : Uᴴ = (η ^ 2) • Uᴴ := by
    have h1 : Uᴴ = η • U.map star := by
      ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hUstar j) i
    rwa [hUstar, smul_smul, ← sq] at h1
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hUH_ne : Uᴴ ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.zero_mul] at hUH; have h01 := congrFun (congrFun hUH i₀) i₀; simp at h01
  exact sq_eq_one_iff.mp <| by
    by_contra hne
    exact hUH_ne ((smul_eq_zero.mp (by rw [sub_smul, one_smul, ← hUH_eq, sub_self] :
      (1 - η ^ 2) • Uᴴ = 0)).resolve_left (sub_ne_zero.mpr (Ne.symm hne)))

end CorepAlgebra

/-! ### Section 2: Hilbert-Space Corep Action, Invariant Subspaces, and Complete Reducibility -/

section HilbertActionAndIrreducibility

variable {G ι : Type*} [Group G] [Fintype ι]

/-- The **Hilbert-space corepresentation action** of `g : G` on `EuclideanSpace ℂ ι`. -/
noncomputable def corepAction (H : Subgroup G) (M : G → Matrix ι ι ℂ) (g : G)
    (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (M g *ᵥ (scalarAction H g ∘ v.ofLp))

theorem corepAction_def (H : Subgroup G) (M : G → Matrix ι ι ℂ) (g : G)
    (v : EuclideanSpace ℂ ι) :
    corepAction H M g v = WithLp.toLp 2 (M g *ᵥ (scalarAction H g ∘ v.ofLp)) := (rfl)

@[simp, grind =]
theorem ofLp_corepAction (H : Subgroup G) (M : G → Matrix ι ι ℂ) (g : G)
    (v : EuclideanSpace ℂ ι) :
    (corepAction H M g v).ofLp = M g *ᵥ (scalarAction H g ∘ v.ofLp) := (rfl)

@[simp, grind =]
theorem corepAction_of_mem [DecidableEq ι] (H : Subgroup G) (M : G → Matrix ι ι ℂ) {g : G}
    (hg : g ∈ H) (v : EuclideanSpace ℂ ι) : corepAction H M g v = (M g).toEuclideanLin v := by
  apply PiLp.ext; intro i
  simp [ofLp_corepAction, show scalarAction H g ∘ v.ofLp = v.ofLp by ext; simp [hg],
    Matrix.toLpLin_apply]

@[simp, grind =]
theorem corepAction_of_notMem (H : Subgroup G) (M : G → Matrix ι ι ℂ) {g : G} (hg : g ∉ H)
    (v : EuclideanSpace ℂ ι) : corepAction H M g v = antiunitaryOp (M g) v := by
  apply PiLp.ext; intro i
  rw [ofLp_corepAction, ofLp_antiunitaryOp,
    show scalarAction H g ∘ v.ofLp = star ∘ v.ofLp by ext; simp [hg]]

@[simp]
theorem corepAction_zero (H : Subgroup G) (M : G → Matrix ι ι ℂ) (g : G) :
    corepAction H M g 0 = 0 := by
  apply PiLp.ext; intro i; simp [ofLp_corepAction, Matrix.mulVec, dotProduct]

@[simp]
theorem corepAction_add (H : Subgroup G) (M : G → Matrix ι ι ℂ) (g : G)
    (u v : EuclideanSpace ℂ ι) :
    corepAction H M g (u + v) = corepAction H M g u + corepAction H M g v := by
  apply PiLp.ext; intro i
  simp [ofLp_corepAction, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

@[simp]
theorem corepAction_smul (H : Subgroup G) (M : G → Matrix ι ι ℂ) (g : G) (c : ℂ)
    (v : EuclideanSpace ℂ ι) :
    corepAction H M g (c • v) = scalarAction H g c • corepAction H M g v := by
  apply PiLp.ext; intro i
  simp [ofLp_corepAction, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

/-- When `M 1 = 1`, `corepAction H M 1` is the identity on `EuclideanSpace ℂ ι`. -/
theorem corepAction_one [DecidableEq ι] (H : Subgroup G) {M : G → Matrix ι ι ℂ} (h1 : M 1 = 1)
    (v : EuclideanSpace ℂ ι) : corepAction H M 1 v = v := by
  apply PiLp.ext; intro i
  rw [ofLp_corepAction,
    show scalarAction H 1 ∘ v.ofLp = v.ofLp by ext j; exact scalarAction_one H _,
    h1, Matrix.one_mulVec]

/-- Projective composition law for `corepAction` under `IsUnitaryProjectiveCorep`. -/
theorem IsUnitaryProjectiveCorep.corepAction_corepAction [DecidableEq ι] {H : Subgroup G}
    {M : G → Matrix ι ι ℂ} {ω : G → G → Circle} (hM : IsUnitaryProjectiveCorep H M ω)
    (g₁ g₂ : G) (v : EuclideanSpace ℂ ι) :
    corepAction H M g₁ (corepAction H M g₂ v) =
      (ω g₁ g₂ : ℂ) • corepAction H M (g₁ * g₂) v := by
  apply PiLp.ext; intro i
  have hcomp : scalarAction H g₁ ∘ (M g₂ *ᵥ (scalarAction H g₂ ∘ v.ofLp)) =
      (M g₂).map (scalarAction H g₁) *ᵥ (scalarAction H (g₁ * g₂) ∘ v.ofLp) := by
    ext j; simp only [Function.comp_apply, Matrix.mulVec, dotProduct, ← scalarRingEquiv_apply,
      map_sum, map_mul]
    simp_rw [scalarRingEquiv_apply, scalarAction_mul hM.index_eq_two]; rfl
  change (M g₁ *ᵥ (scalarAction H g₁ ∘ (M g₂ *ᵥ (scalarAction H g₂ ∘ v.ofLp)))) i =
    ((ω g₁ g₂ : ℂ) • (M (g₁ * g₂) *ᵥ (scalarAction H (g₁ * g₂) ∘ v.ofLp))) i
  rw [hcomp, Matrix.mulVec_mulVec, hM.mul_map_scalarAction, Matrix.smul_mulVec]

/-- When `M g` is unitary, `corepAction H M g` transforms complex inner products by
`scalarAction H g`. -/
theorem inner_corepAction [DecidableEq ι] (H : Subgroup G) (M : G → Matrix ι ι ℂ) {g : G}
    (hU : M g ∈ Matrix.unitaryGroup ι ℂ) (u v : EuclideanSpace ℂ ι) :
    ⟪corepAction H M g u, corepAction H M g v⟫_ℂ = scalarAction H g ⟪u, v⟫_ℂ := by
  classical by_cases hg : g ∈ H
  · rw [corepAction_of_mem H M hg, corepAction_of_mem H M hg, scalarAction_of_mem H hg]
    let e := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨M g, hU⟩
    have he : ∀ x, (M g).toEuclideanLin x = e x := fun x ↦ PiLp.ext fun i ↦ by
      simp [e, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply]
    rw [he u, he v, e.inner_map_map]
  · rw [corepAction_of_notMem H M hg, corepAction_of_notMem H M hg, scalarAction_of_notMem H hg]
    exact inner_antiunitaryOp hU u v

/-- Inner-product law for `IsUnitaryProjectiveCorep`. -/
theorem IsUnitaryProjectiveCorep.inner_corepAction [DecidableEq ι] {H : Subgroup G}
    {M : G → Matrix ι ι ℂ} {ω : G → G → Circle} (hM : IsUnitaryProjectiveCorep H M ω)
    (g : G) (u v : EuclideanSpace ℂ ι) :
    ⟪corepAction H M g u, corepAction H M g v⟫_ℂ = scalarAction H g ⟪u, v⟫_ℂ :=
  PaperLib.Antiunitary.inner_corepAction H M (hM.mem_unitaryGroup g) u v

/-- Predicate asserting that `W : Submodule ℂ (EuclideanSpace ℂ ι)` is `corepAction`-invariant. -/
def IsCorepInvariant (H : Subgroup G) (M : G → Matrix ι ι ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ ι)) : Prop :=
  ∀ g : G, ∀ v ∈ W, corepAction H M g v ∈ W

theorem isCorepInvariant_def (H : Subgroup G) (M : G → Matrix ι ι ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ ι)) :
    IsCorepInvariant H M W = ∀ g : G, ∀ v ∈ W, corepAction H M g v ∈ W := (rfl)

theorem isCorepInvariant_iff (H : Subgroup G) (M : G → Matrix ι ι ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ ι)) :
    IsCorepInvariant H M W ↔ ∀ g : G, ∀ v ∈ W, corepAction H M g v ∈ W := Iff.rfl

@[simp]
theorem isCorepInvariant_bot (H : Subgroup G) (M : G → Matrix ι ι ℂ) :
    IsCorepInvariant H M ⊥ := fun _ v hv ↦ by rw [Submodule.mem_bot] at hv ⊢; simp [hv]

@[simp]
theorem isCorepInvariant_top (H : Subgroup G) (M : G → Matrix ι ι ℂ) :
    IsCorepInvariant H M ⊤ := fun _ _ _ ↦ Submodule.mem_top

/-- Intersection of two `IsCorepInvariant` subspaces is `IsCorepInvariant`. -/
theorem IsCorepInvariant.inf {H : Subgroup G} {M : G → Matrix ι ι ℂ}
    {W₁ W₂ : Submodule ℂ (EuclideanSpace ℂ ι)} (h₁ : IsCorepInvariant H M W₁)
    (h₂ : IsCorepInvariant H M W₂) : IsCorepInvariant H M (W₁ ⊓ W₂) :=
  fun g v hv ↦ ⟨h₁ g v hv.1, h₂ g v hv.2⟩

/-- **Single outside coset characterization of `IsCorepInvariant`** via `H` and any `T₀ ∉ H`. -/
theorem isCorepInvariant_iff_of_notMem [DecidableEq ι] {H : Subgroup G}
    {M : G → Matrix ι ι ℂ} {ω : G → G → Circle} (hM : IsUnitaryProjectiveCorep H M ω)
    {T₀ : G} (hT₀ : T₀ ∉ H) (W : Submodule ℂ (EuclideanSpace ℂ ι)) :
    IsCorepInvariant H M W ↔
      (∀ h ∈ H, ∀ v ∈ W, (M h).toEuclideanLin v ∈ W) ∧
        (∀ v ∈ W, antiunitaryOp (M T₀) v ∈ W) := by
  refine ⟨fun hW ↦ ⟨fun h hh v hv ↦ by simpa [hh] using hW h v hv,
    fun v hv ↦ by simpa [hT₀] using hW T₀ v hv⟩, fun ⟨hH_inv, hT₀_inv⟩ g v hv ↦ ?_⟩
  classical by_cases hg : g ∈ H
  · rw [corepAction_of_mem H M hg]; exact hH_inv g hg v hv
  · have hh : g * T₀⁻¹ ∈ H := (Subgroup.mul_mem_iff_of_index_two hM.index_eq_two).mpr
      (iff_of_false hg (mt H.inv_mem_iff.mp hT₀))
    have hcomp := hM.corepAction_corepAction (g * T₀⁻¹) T₀ v
    rw [inv_mul_cancel_right, corepAction_of_notMem H M hT₀, corepAction_of_mem H M hh] at hcomp
    have hsmul := W.smul_mem (star (ω (g * T₀⁻¹) T₀ : ℂ)) (hH_inv _ hh _ (hT₀_inv v hv))
    rwa [hcomp, smul_smul, circle_star_mul_self, one_smul] at hsmul

/-- **Maschke orthogonal complementation**: `IsCorepInvariant H M W → IsCorepInvariant H M Wᗮ`. -/
theorem IsCorepInvariant.orthogonal [DecidableEq ι] {H : Subgroup G} {M : G → Matrix ι ι ℂ}
    {ω : G → G → Circle} (hM : IsUnitaryProjectiveCorep H M ω)
    {W : Submodule ℂ (EuclideanSpace ℂ ι)} (hW : IsCorepInvariant H M W) :
    IsCorepInvariant H M Wᗮ := by
  intro g u hu; rw [Submodule.mem_orthogonal] at hu ⊢; intro w hw
  have hinner := hM.inner_corepAction g⁻¹ w (corepAction H M g u)
  rw [hM.corepAction_corepAction, inv_mul_cancel, corepAction_one H hM.map_one,
    inner_smul_right, hu _ (hW g⁻¹ w hw), mul_zero] at hinner
  have h0 := congrArg (scalarAction H g⁻¹) hinner.symm
  rwa [scalarAction_self, scalarAction_zero] at h0

/-- Predicate asserting that `(H, M)` is an **irreducible corepresentation**. -/
def IsIrreducibleCorep (H : Subgroup G) (M : G → Matrix ι ι ℂ) : Prop :=
  Nonempty ι ∧ ∀ W : Submodule ℂ (EuclideanSpace ℂ ι), IsCorepInvariant H M W → W = ⊥ ∨ W = ⊤

theorem isIrreducibleCorep_def (H : Subgroup G) (M : G → Matrix ι ι ℂ) :
    IsIrreducibleCorep H M =
      (Nonempty ι ∧
        ∀ W : Submodule ℂ (EuclideanSpace ℂ ι), IsCorepInvariant H M W → W = ⊥ ∨ W = ⊤) := (rfl)

theorem isIrreducibleCorep_iff (H : Subgroup G) (M : G → Matrix ι ι ℂ) :
    IsIrreducibleCorep H M ↔
      Nonempty ι ∧
        ∀ W : Submodule ℂ (EuclideanSpace ℂ ι), IsCorepInvariant H M W → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

/-- An irreducible corepresentation has a nonempty index type `ι`. -/
theorem IsIrreducibleCorep.nonempty {H : Subgroup G} {M : G → Matrix ι ι ℂ}
    (h : IsIrreducibleCorep H M) : Nonempty ι := h.1

/-- Simplicity of invariant subspaces for an irreducible corepresentation. -/
theorem IsIrreducibleCorep.eq_bot_or_eq_top {H : Subgroup G} {M : G → Matrix ι ι ℂ}
    (h : IsIrreducibleCorep H M) {W : Submodule ℂ (EuclideanSpace ℂ ι)}
    (hW : IsCorepInvariant H M W) : W = ⊥ ∨ W = ⊤ := h.2 W hW

/-- Predicate asserting that `W` is a **minimal nonzero `IsCorepInvariant` subspace**. -/
def IsMinimalCorepSubspace (H : Subgroup G) (M : G → Matrix ι ι ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ ι)) : Prop :=
  W ≠ ⊥ ∧ IsCorepInvariant H M W ∧ ∀ W' ≤ W, IsCorepInvariant H M W' → W' = ⊥ ∨ W' = W

theorem isMinimalCorepSubspace_def (H : Subgroup G) (M : G → Matrix ι ι ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ ι)) :
    IsMinimalCorepSubspace H M W =
      (W ≠ ⊥ ∧ IsCorepInvariant H M W ∧
        ∀ W' ≤ W, IsCorepInvariant H M W' → W' = ⊥ ∨ W' = W) := (rfl)

theorem isMinimalCorepSubspace_iff (H : Subgroup G) (M : G → Matrix ι ι ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ ι)) :
    IsMinimalCorepSubspace H M W ↔
      W ≠ ⊥ ∧ IsCorepInvariant H M W ∧ ∀ W' ≤ W, IsCorepInvariant H M W' → W' = ⊥ ∨ W' = W :=
  Iff.rfl

/-- **Complete orthogonal reducibility**: every `IsCorepInvariant` complex subspace `W`
decomposes as a finite pairwise-orthogonal supremum of minimal nonzero `IsCorepInvariant`
subspaces. -/
theorem IsCorepInvariant.exists_orthogonal_minimal_decomposition [DecidableEq ι]
    {H : Subgroup G} {M : G → Matrix ι ι ℂ} {ω : G → G → Circle}
    (hM : IsUnitaryProjectiveCorep H M ω) {W : Submodule ℂ (EuclideanSpace ℂ ι)}
    (hW : IsCorepInvariant H M W) :
    ∃ (k : ℕ) (U : Fin k → Submodule ℂ (EuclideanSpace ℂ ι)),
      (∀ i, IsMinimalCorepSubspace H M (U i)) ∧
      Pairwise (fun i j ↦ U i ⟂ U j) ∧ (⨆ i, U i) = W := by
  classical
  suffices h : ∀ n : ℕ, ∀ W : Submodule ℂ (EuclideanSpace ℂ ι),
      Module.finrank ℂ W = n → IsCorepInvariant H M W →
      ∃ (k : ℕ) (U : Fin k → Submodule ℂ (EuclideanSpace ℂ ι)),
        (∀ i, IsMinimalCorepSubspace H M (U i)) ∧
        Pairwise (fun i j ↦ U i ⟂ U j) ∧ (⨆ i, U i) = W from h (Module.finrank ℂ W) W rfl hW
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hn hW_inv
    by_cases hW_bot : W = ⊥
    · subst hW_bot; exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
    · by_cases hmin : IsMinimalCorepSubspace H M W
      · exact ⟨1, fun _ ↦ W, fun _ ↦ hmin, fun i j h ↦ False.elim (h (Subsingleton.elim i j)),
          ciSup_const⟩
      · rw [isMinimalCorepSubspace_iff] at hmin; push Not at hmin
        obtain ⟨W₁, hW₁_le, hW₁_inv, hW₁_ne_bot, hW₁_ne_W⟩ := hmin hW_bot hW_inv
        let W₂ := W ⊓ W₁ᗮ
        have hW₂_inv : IsCorepInvariant H M W₂ := hW_inv.inf (hW₁_inv.orthogonal hM)
        have hortho₁₂ : W₁ ⟂ W₂ := (Submodule.isOrtho_iff_le.mpr inf_le_right).symm
        have hsup : W₁ ⊔ W₂ = W := le_antisymm (sup_le hW₁_le inf_le_left) fun v hv ↦ by
          obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp
            (W₁.isCompl_orthogonal.sup_eq_top.symm ▸ Submodule.mem_top : v ∈ W₁ ⊔ W₁ᗮ)
          exact Submodule.mem_sup.mpr ⟨u₁, hu₁, u₂,
            ⟨by rw [show u₂ = u₁ + u₂ - u₁ by abel]; exact W.sub_mem hv (hW₁_le hu₁), hu₂⟩, rfl⟩
        have hdisj : Disjoint W₁ W₂ := disjoint_iff.mpr
          (le_antisymm ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans_eq
            W₁.isCompl_orthogonal.inf_eq_bot) bot_le)
        have hsum_dim : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = n := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
          rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, hn] at h; exact h.symm
        have hW₂_ne_bot : W₂ ≠ ⊥ := fun h0 ↦ hW₁_ne_W (by rw [← hsup, h0, sup_bot_eq])
        have hpos₁ : 0 < Module.finrank ℂ W₁ := by
          have := Submodule.nontrivial_iff_ne_bot.mpr hW₁_ne_bot; exact Module.finrank_pos
        have hpos₂ : 0 < Module.finrank ℂ W₂ := by
          have := Submodule.nontrivial_iff_ne_bot.mpr hW₂_ne_bot; exact Module.finrank_pos
        obtain ⟨k₁, U₁, hmin₁, hortho₁, hsup₁⟩ := ih _ (by omega) W₁ rfl hW₁_inv
        obtain ⟨k₂, U₂, hmin₂, hortho₂, hsup₂⟩ := ih _ (by omega) W₂ rfl hW₂_inv
        refine ⟨k₁ + k₂, Fin.append U₁ U₂, ?_, ?_, ?_⟩
        · exact Fin.addCases (fun i₁ ↦ by simpa [Fin.append_left] using hmin₁ i₁)
            (fun i₂ ↦ by simpa [Fin.append_right] using hmin₂ i₂)
        · refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ hij ↦ ?_) (fun j₂ _ ↦ ?_))
            (fun i₂ ↦ Fin.addCases (fun j₁ _ ↦ ?_) (fun j₂ hij ↦ ?_))
          · simpa [Fin.append_left] using hortho₁ (fun h ↦ hij (congrArg (Fin.castAdd k₂) h))
          · simpa [Fin.append_left, Fin.append_right] using
              hortho₁₂.mono (hsup₁ ▸ le_iSup U₁ i₁) (hsup₂ ▸ le_iSup U₂ j₂)
          · simpa [Fin.append_right, Fin.append_left] using
              (hortho₁₂.mono (hsup₁ ▸ le_iSup U₁ j₁) (hsup₂ ▸ le_iSup U₂ i₂)).symm
          · simpa [Fin.append_right] using hortho₂ (fun h ↦ hij (congrArg (Fin.natAdd k₁) h))
        · apply le_antisymm
          · refine iSup_le fun i ↦ Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
            · rw [Fin.append_left]; exact (le_iSup U₁ i₁).trans (hsup₁.le.trans hW₁_le)
            · rw [Fin.append_right]; exact (le_iSup U₂ i₂).trans (hsup₂.le.trans inf_le_left)
          · rw [← hsup, ← hsup₁, ← hsup₂]
            exact sup_le (iSup_le fun i₁ ↦ (Fin.append_left U₁ U₂ i₁ ▸
                le_iSup (Fin.append U₁ U₂) (Fin.castAdd k₂ i₁)))
              (iSup_le fun i₂ ↦ (Fin.append_right U₁ U₂ i₂ ▸
                le_iSup (Fin.append U₁ U₂) (Fin.natAdd k₁ i₂)))

end HilbertActionAndIrreducibility


end PaperLib.Antiunitary
