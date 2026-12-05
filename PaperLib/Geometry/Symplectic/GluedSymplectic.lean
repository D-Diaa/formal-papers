module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Gluing Differential Forms, Symplectic Structures, and Hamiltonian Flows Along Open Embeddings

When a manifold `M` is covered by a jointly surjective family of open embeddings or local
diffeomorphisms `φ j : U j → M`, global topological, differential, symplectic, and Hamiltonian
structures on `M` can be assembled and verified on the pieces `U j` and their overlaps:

1. **Hausdorffness criterion & glued functions**: `M` is Hausdorff iff every coincidence locus
   `{(x, y) ∈ U j × U k | φ j x = φ k y}` is closed in `U j × U k` (reducing to `j ≠ k` for
   Hausdorff pieces, and to a single closed graph for two-piece covers). Overlap-compatible families
   `f j : U j → F` glue uniquely via `TauCeti.glueFun`, transferring `C^m` regularity (`m ≤ r`).
2. **Gluing differential `k`-forms & `C^m` / `C^ω` regularity**: `TauCeti.RoughForm.IsCompatible`
   is characterized by overlap transition pullbacks along local `C^1` maps `T : U j → U l` with
   `φ l ∘ T =ᶠ[𝓝 x] φ j`. `TauCeti.RoughForm.glue` assembles the unique global rough `k`-form
   pulling back to each `α j` and transfers `IsSmoothForm I m` (including `∞`, `ω`) for `m + 1 ≤ r`.
3. **Bundled `SmoothForm.glue`, symplecticity, real-analytic Hamiltonian fields & dynamics**:
   `TauCeti.SmoothForm.glue` transfers closedness, fiberwise nondegeneracy, and symplecticity. For
   any nondegenerate two-form `σ` with `IsSmoothForm I n σ.1` (in particular `n = ω`), `σ.flat`,
   `σ.hamiltonianVectorField`, and `σ.poissonBracket` inherit `C^n` (`C^ω`) regularity, and piece
   embeddings intertwine Hamiltonian vector fields, Poisson brackets, and integral curves.
4. **Planar half-space witnesses**: covering `ℝ × ℝ` by `{p.1 < 1}` and `{p.1 > -1}` gives an active
   Hausdorff symplectic gluing witness for `stdSymplecticForm.constSmooth` and a sign-flipped
   non-compatible negative witness.

## Main declarations

- `TauCeti.t2Space_iff_forall_isClosed_eq_of_isOpenEmbedding`,
  `TauCeti.t2Space_iff_forall_ne_isClosed_eq_of_isOpenEmbedding`,
  `TauCeti.t2Space_iff_isClosed_eq_bool`,
  `TauCeti.t2Space_iff_isClosed_eq_of_two_isOpenEmbedding`.
- `TauCeti.glueFun`, `TauCeti.glueFun_def`, `TauCeti.glueFun_apply_of_compat`,
  `TauCeti.glueFun_comp_of_compat`, `TauCeti.eq_glueFun_iff`,
  `TauCeti.contMDiff_iff_forall_comp_of_isLocalDiffeomorph`, `TauCeti.contMDiff_glueFun_iff`.
- `TauCeti.RoughForm.IsCompatible`, `TauCeti.RoughForm.isCompatible_iff`,
  `TauCeti.RoughForm.isCompatible_mpullback`, `TauCeti.RoughForm.isCompatible_of_exists_transition`,
  `TauCeti.RoughForm.isCompatible_iff_forall_transition_mpullback`,
  `TauCeti.RoughForm.isCompatible_iff_forall_transition_mpullback_of_injective`,
  `TauCeti.RoughForm.glue`, `TauCeti.RoughForm.glue_def`, `TauCeti.RoughForm.mpullback_glue`,
  `TauCeti.RoughForm.glue_apply_mfderiv`, `TauCeti.RoughForm.eq_of_forall_mpullback_eq`,
  `TauCeti.RoughForm.forall_mpullback_eq_iff`, `TauCeti.RoughForm.exists_forall_mpullback_eq_iff`,
  `TauCeti.isSmoothForm_iff_forall_mpullback`, `TauCeti.RoughForm.isSmoothForm_glue_iff`.
- `TauCeti.SmoothForm.glue`, `TauCeti.SmoothForm.coe_glue`, `TauCeti.SmoothForm.mpullback_glue`,
  `TauCeti.SmoothForm.forall_mpullback_eq_iff`, `TauCeti.SmoothForm.isSmoothForm_glue_iff`,
  `TauCeti.SmoothForm.isClosed_iff_forall_mpullback`, `TauCeti.SmoothForm.isClosed_glue_iff`.
- `TauCeti.SmoothTwoForm.isNondegenerate_iff_forall_mpullback`,
  `TauCeti.SmoothTwoForm.isNondegenerate_glue_iff`,
  `TauCeti.SmoothTwoForm.isSymplectic_iff_forall_mpullback`,
  `TauCeti.SmoothTwoForm.isSymplectic_glue_iff`,
  `TauCeti.SmoothTwoForm.contMDiff_flat_of_isSmoothForm`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_hamiltonianVectorField_of_isSmoothForm`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_omega_hamiltonianVectorField`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_poissonBracket_of_isSmoothForm`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_omega_poissonBracket`,
  `TauCeti.SmoothTwoForm.contMDiff_omega_hamiltonianVectorField_glue`.
- `TauCeti.SmoothTwoForm.mfderiv_hamiltonianVectorField_glue_comp`,
  `TauCeti.SmoothTwoForm.mfderiv_hamiltonianVectorField_glueFun`,
  `TauCeti.SmoothTwoForm.poissonBracket_glue_comp`,
  `TauCeti.SmoothTwoForm.poissonBracket_glueFun`,
  `TauCeti.SmoothTwoForm.isMIntegralCurveOn_comp_hamiltonianVectorField_glue`,
  `TauCeti.SmoothTwoForm.isMIntegralCurve_comp_hamiltonianVectorField_glue`,
  `TauCeti.SmoothTwoForm.isMIntegralCurve_comp_hamiltonianVectorField_glueFun`.
- `TauCeti.planeHalfSpaceCover_t2Space`, `TauCeti.planeHalfSpaceCover_symplectic_glue_witness`,
  `TauCeti.planeHalfSpaceCover_not_isCompatible_neg_witness`.
-/

public section

noncomputable section

open Bundle Set Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

/-! ### 1. Hausdorffness criterion for open-embedding covers and glued functions -/

section HausdorffOpenCover

variable {J : Type*} {U : J → Type*} [∀ j, TopologicalSpace (U j)]
  {M : Type*} [TopologicalSpace M] {φ : ∀ j, U j → M}

/-- **Hausdorffness criterion for open-embedding covers.** A space `M` covered by a jointly
surjective family of open embeddings `φ j : U j → M` is Hausdorff iff every pairwise coincidence
locus `{(x, y) ∈ U j × U k | φ j x = φ k y}` is closed in `U j × U k`. -/
theorem t2Space_iff_forall_isClosed_eq_of_isOpenEmbedding
    (hφ : ∀ j, IsOpenEmbedding (φ j)) (hcover : ∀ x : M, ∃ j y, φ j y = x) :
    T2Space M ↔ ∀ j k, IsClosed {p : U j × U k | φ j p.1 = φ k p.2} := by
  have hquot : IsOpenQuotientMap (fun p : Σ j, U j ↦ φ p.1 p.2) :=
    { surjective := fun x ↦ by obtain ⟨j, y, rfl⟩ := hcover x; exact ⟨⟨j, y⟩, rfl⟩
      continuous := continuous_sigma fun j ↦ (hφ j).continuous
      isOpenMap := isOpenMap_sigma.2 fun j ↦ (hφ j).isOpenMap }
  rw [t2Space_iff_of_isOpenQuotientMap hquot, forall_comm]
  let e₁ : ((Σ j, U j) × (Σ j, U j)) ≃ₜ Σ j, U j × (Σ k, U k) := Homeomorph.sigmaProdDistrib
  rw [← e₁.symm.isClosed_preimage, isClosed_sigma_iff]
  refine forall_congr' fun j ↦ ?_
  let e₂ : (U j × (Σ k, U k)) ≃ₜ Σ k, U k × U j :=
    (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
  rw [← e₂.symm.isClosed_preimage, isClosed_sigma_iff]
  refine forall_congr' fun k ↦ ?_
  congr! 1; ext ⟨x, y⟩
  simp only [e₁, e₂, Set.mem_preimage, Set.mem_ofPred_eq, Homeomorph.symm_trans_apply,
    Homeomorph.sigmaProdDistrib_symm_apply, Homeomorph.prodComm_symm, Homeomorph.coe_prodComm,
    Prod.swap, eq_comm]

/-- When every piece `U j` is Hausdorff, `M` is Hausdorff iff the coincidence locus is closed for
every pair of distinct indices `j ≠ k`. -/
theorem t2Space_iff_forall_ne_isClosed_eq_of_isOpenEmbedding [∀ j, T2Space (U j)]
    (hφ : ∀ j, IsOpenEmbedding (φ j)) (hcover : ∀ x : M, ∃ j y, φ j y = x) :
    T2Space M ↔ ∀ j k, j ≠ k → IsClosed {p : U j × U k | φ j p.1 = φ k p.2} := by
  rw [t2Space_iff_forall_isClosed_eq_of_isOpenEmbedding hφ hcover]
  refine ⟨fun h j k _ ↦ h j k, fun h j k ↦ ?_⟩
  by_cases hjk : j = k
  · subst hjk
    have heq : {p : U j × U j | φ j p.1 = φ j p.2} = diagonal (U j) := by
      ext ⟨x, y⟩; exact (hφ j).injective.eq_iff
    rw [heq]; exact isClosed_diagonal
  · exact h j k hjk

/-- **Two-piece (`Bool`-indexed) Hausdorffness criterion.** A space covered by two open embeddings
of Hausdorff spaces indexed by `Bool` is Hausdorff iff the coincidence locus in `V true × V false`
is closed. -/
theorem t2Space_iff_isClosed_eq_bool {V : Bool → Type*} [∀ b, TopologicalSpace (V b)]
    [∀ b, T2Space (V b)] {ψ : ∀ b, V b → M}
    (hψ : ∀ b, IsOpenEmbedding (ψ b)) (hcover : ∀ x : M, ∃ b y, ψ b y = x) :
    T2Space M ↔ IsClosed {p : V true × V false | ψ true p.1 = ψ false p.2} := by
  rw [t2Space_iff_forall_ne_isClosed_eq_of_isOpenEmbedding hψ hcover]
  refine ⟨fun h ↦ h true false (by decide), fun h j k hjk ↦ ?_⟩
  cases j <;> cases k
  · exact absurd rfl hjk
  · have hswap : {p : V false × V true | ψ false p.1 = ψ true p.2} =
        Homeomorph.prodComm (V false) (V true) ⁻¹'
          {p : V true × V false | ψ true p.1 = ψ false p.2} := by ext ⟨x, y⟩; simp [eq_comm]
    rw [hswap]; exact h.preimage (Homeomorph.prodComm (V false) (V true)).continuous
  · exact h
  · exact absurd rfl hjk

/-- **Binary two-piece Hausdorffness criterion.** A space `M` covered by two open embeddings
`φ₁ : U₁ → M` and `φ₂ : U₂ → M` of Hausdorff spaces is Hausdorff iff
`{(x, y) ∈ U₁ × U₂ | φ₁ x = φ₂ y}` is closed in `U₁ × U₂`. -/
theorem t2Space_iff_isClosed_eq_of_two_isOpenEmbedding {U₁ U₂ : Type*}
    [TopologicalSpace U₁] [TopologicalSpace U₂] [T2Space U₁] [T2Space U₂]
    {φ₁ : U₁ → M} {φ₂ : U₂ → M} (hφ₁ : IsOpenEmbedding φ₁) (hφ₂ : IsOpenEmbedding φ₂)
    (hcover : ∀ x : M, (∃ y, φ₁ y = x) ∨ (∃ y, φ₂ y = x)) :
    T2Space M ↔ IsClosed {p : U₁ × U₂ | φ₁ p.1 = φ₂ p.2} := by
  have hquot : IsOpenQuotientMap (Sum.elim φ₁ φ₂) :=
    { surjective := fun x ↦ by
        rcases hcover x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact ⟨Sum.inl y, rfl⟩
        · exact ⟨Sum.inr y, rfl⟩
      continuous := hφ₁.continuous.sumElim hφ₂.continuous
      isOpenMap := hφ₁.isOpenMap.sumElim hφ₂.isOpenMap }
  rw [t2Space_iff_of_isOpenQuotientMap hquot]
  let e₁ : ((U₁ ⊕ U₂) × (U₁ ⊕ U₂)) ≃ₜ (U₁ × (U₁ ⊕ U₂)) ⊕ (U₂ × (U₁ ⊕ U₂)) :=
    Homeomorph.sumProdDistrib
  let e₂₁ : (U₁ × (U₁ ⊕ U₂)) ≃ₜ (U₁ × U₁) ⊕ (U₂ × U₁) :=
    (Homeomorph.prodComm _ _).trans Homeomorph.sumProdDistrib
  let e₂₂ : (U₂ × (U₁ ⊕ U₂)) ≃ₜ (U₁ × U₂) ⊕ (U₂ × U₂) :=
    (Homeomorph.prodComm _ _).trans Homeomorph.sumProdDistrib
  rw [← e₁.symm.isClosed_preimage, isClosed_sum_iff, ← e₂₁.symm.isClosed_preimage,
    ← e₂₂.symm.isClosed_preimage, isClosed_sum_iff, isClosed_sum_iff]
  have h11 : Sum.inl ⁻¹' (e₂₁.symm ⁻¹' (Sum.inl ⁻¹' (e₁.symm ⁻¹'
      {p : (U₁ ⊕ U₂) × (U₁ ⊕ U₂) | Sum.elim φ₁ φ₂ p.1 = Sum.elim φ₁ φ₂ p.2}))) = diagonal U₁ := by
    ext ⟨x, y⟩; simpa [e₁, e₂₁, eq_comm] using hφ₁.injective.eq_iff
  have h22 : Sum.inr ⁻¹' (e₂₂.symm ⁻¹' (Sum.inr ⁻¹' (e₁.symm ⁻¹'
      {p : (U₁ ⊕ U₂) × (U₁ ⊕ U₂) | Sum.elim φ₁ φ₂ p.1 = Sum.elim φ₁ φ₂ p.2}))) = diagonal U₂ := by
    ext ⟨x, y⟩; simpa [e₁, e₂₂, eq_comm] using hφ₂.injective.eq_iff
  have h12 : Sum.inl ⁻¹' (e₂₂.symm ⁻¹' (Sum.inr ⁻¹' (e₁.symm ⁻¹'
      {p : (U₁ ⊕ U₂) × (U₁ ⊕ U₂) | Sum.elim φ₁ φ₂ p.1 = Sum.elim φ₁ φ₂ p.2}))) =
      {p : U₁ × U₂ | φ₁ p.1 = φ₂ p.2} := by ext ⟨x, y⟩; simp [e₁, e₂₂, eq_comm]
  have h21 : Sum.inr ⁻¹' (e₂₁.symm ⁻¹' (Sum.inl ⁻¹' (e₁.symm ⁻¹'
      {p : (U₁ ⊕ U₂) × (U₁ ⊕ U₂) | Sum.elim φ₁ φ₂ p.1 = Sum.elim φ₁ φ₂ p.2}))) =
      Homeomorph.prodComm U₂ U₁ ⁻¹' {p : U₁ × U₂ | φ₁ p.1 = φ₂ p.2} := by
    ext ⟨x, y⟩; simp [e₁, e₂₁]
  rw [h11, h22, h12, h21]
  refine ⟨fun h ↦ h.2.1, fun h ↦ ⟨⟨isClosed_diagonal,
    h.preimage (Homeomorph.prodComm U₂ U₁).continuous⟩, ⟨h, isClosed_diagonal⟩⟩⟩

end HausdorffOpenCover

section GlueFun

variable {J : Type*} {U : J → Type*} {M F : Type*} {φ : ∀ j, U j → M}

/-- Glue a family `f j : U j → F` along a jointly surjective cover `φ j : U j → M` by evaluating on
a chosen preimage of each point. -/
def glueFun (hcover : ∀ x : M, ∃ j y, φ j y = x) (f : ∀ j, U j → F) (x : M) : F :=
  f (hcover x).choose (hcover x).choose_spec.choose

/-- Unfolding equation for `TauCeti.glueFun`. -/
theorem glueFun_def (hcover : ∀ x : M, ∃ j y, φ j y = x) (f : ∀ j, U j → F) (x : M) :
    glueFun hcover f x = f (hcover x).choose (hcover x).choose_spec.choose := by rfl

/-- On any piece `U j`, a compatible family glued via `TauCeti.glueFun` evaluates to `f j`. -/
theorem glueFun_apply_of_compat (hcover : ∀ x : M, ∃ j y, φ j y = x) {f : ∀ j, U j → F}
    (hcompat : ∀ ⦃j k x y⦄, φ j x = φ k y → f j x = f k y) (j : J) (x : U j) :
    glueFun hcover f (φ j x) = f j x :=
  hcompat (hcover (φ j x)).choose_spec.choose_spec

/-- Composition of `TauCeti.glueFun` with the piece map `φ j` recovers `f j`. -/
theorem glueFun_comp_of_compat (hcover : ∀ x : M, ∃ j y, φ j y = x) {f : ∀ j, U j → F}
    (hcompat : ∀ ⦃j k x y⦄, φ j x = φ k y → f j x = f k y) (j : J) :
    glueFun hcover f ∘ φ j = f j :=
  funext (glueFun_apply_of_compat hcover hcompat j)

/-- **Uniqueness of glued functions.** A function `g : M → F` equals `TauCeti.glueFun hcover f`
iff its restriction along every piece map `φ j` equals `f j`. -/
theorem eq_glueFun_iff (hcover : ∀ x : M, ∃ j y, φ j y = x) {f : ∀ j, U j → F}
    (hcompat : ∀ ⦃j k x y⦄, φ j x = φ k y → f j x = f k y) {g : M → F} :
    g = glueFun hcover f ↔ ∀ j, g ∘ φ j = f j := by
  refine ⟨fun hg j ↦ hg ▸ glueFun_comp_of_compat hcover hcompat j, fun h ↦ funext fun x ↦ ?_⟩
  obtain ⟨j, y, rfl⟩ := hcover x
  rw [glueFun_apply_of_compat hcover hcompat j y]; exact congrFun (h j) y

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [∀ j, TopologicalSpace (U j)] [∀ j, ChartedSpace H (U j)]
  [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- **Piecewise `C^m` criterion along local diffeomorphisms.** If each `φ j` is a `C^r` local
diffeomorphism and `m ≤ r`, then `g : M → N` is `C^m` iff every composite `g ∘ φ j` is `C^m`. -/
theorem contMDiff_iff_forall_comp_of_isLocalDiffeomorph {m r : ℕ∞ω} (hmr : m ≤ r)
    (hφ : ∀ j, IsLocalDiffeomorph I I r (φ j)) (hcover : ∀ x : M, ∃ j y, φ j y = x)
    {g : M → N} :
    ContMDiff I I' m g ↔ ∀ j, ContMDiff I I' m (g ∘ φ j) := by
  refine ⟨fun hg j ↦ hg.comp ((hφ j).contMDiff.of_le hmr), fun hg x ↦ ?_⟩
  obtain ⟨j, y, rfl⟩ := hcover x
  exact ((hφ j y).contMDiffAt_comp_iff hmr).1 (hg j y)

/-- **Regularity of glued functions.** For a compatible family `f j : U j → N` on a jointly
surjective cover by `C^r` local diffeomorphisms `φ j` and `m ≤ r` (including `r`, `∞`, `ω`),
`TauCeti.glueFun hcover f` is `C^m` iff each `f j` is `C^m`. -/
theorem contMDiff_glueFun_iff {m r : ℕ∞ω} (hmr : m ≤ r)
    (hφ : ∀ j, IsLocalDiffeomorph I I r (φ j)) (hcover : ∀ x : M, ∃ j y, φ j y = x)
    {f : ∀ j, U j → N} (hcompat : ∀ ⦃j k x y⦄, φ j x = φ k y → f j x = f k y) :
    ContMDiff I I' m (glueFun hcover f) ↔ ∀ j, ContMDiff I I' m (f j) := by
  rw [contMDiff_iff_forall_comp_of_isLocalDiffeomorph hmr hφ hcover]
  exact forall_congr' fun j ↦ by rw [glueFun_comp_of_compat hcover hcompat j]

end GlueFun

/-! ### 2. Gluing rough differential `k`-forms and `C^m` / `C^ω` regularity transfer -/

section RoughFormGlue

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {J : Type*} {U : J → Type*} [∀ j, TopologicalSpace (U j)] [∀ j, ChartedSpace H (U j)]
  {φ : ∀ j, U j → M} {k : ℕ}

namespace RoughForm

section AlgebraicCoeff

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

variable (I) (φ) in
/-- A family of rough `k`-forms `α j` on pieces `U j` mapped into `M` by `φ j` is **compatible**
when `α j x v = α l y w` whenever `φ j x = φ l y` and `d(φ j)_x v_i = d(φ l)_y w_i`. -/
def IsCompatible (α : ∀ j, RoughForm I (U j) F k) : Prop :=
  ∀ ⦃j l : J⦄ ⦃x : U j⦄ ⦃y : U l⦄, φ j x = φ l y →
    ∀ (v : Fin k → TangentSpace I x) (w : Fin k → TangentSpace I y),
      (∀ i, mfderiv I I (φ j) x (v i) =
        tangentSpaceCast I (φ l y) (φ j x) (mfderiv I I (φ l) y (w i))) →
      α j x v = α l y w

/-- Defining characterization of `TauCeti.RoughForm.IsCompatible`. -/
theorem isCompatible_iff {α : ∀ j, RoughForm I (U j) F k} :
    IsCompatible I φ α ↔
      ∀ ⦃j l : J⦄ ⦃x : U j⦄ ⦃y : U l⦄, φ j x = φ l y →
        ∀ (v : Fin k → TangentSpace I x) (w : Fin k → TangentSpace I y),
          (∀ i, mfderiv I I (φ j) x (v i) =
            tangentSpaceCast I (φ l y) (φ j x) (mfderiv I I (φ l) y (w i))) →
          α j x v = α l y w :=
  Iff.rfl

/-- Pullbacks of any global rough `k`-form along a family of maps `φ j` are compatible. -/
@[simp]
theorem isCompatible_mpullback (η : RoughForm I M F k) :
    IsCompatible I φ (fun j ↦ mpullback I I (φ j) η) := by
  refine isCompatible_iff.mpr fun j l x y hxy v w hvw ↦ ?_
  simp only [mpullback_apply, hvw]; exact apply_tangentSpaceCast hxy.symm _

/-- **Bridge from local overlap transitions.** Along `C^r` local diffeomorphisms (`r ≠ 0`), if
whenever `φ j x = φ l y` there exists `T : U j → U l` differentiable at `x` with `T x = y`,
`φ l ∘ T =ᶠ[𝓝 x] φ j`, and `T^* (α l) = α j` at `x`, then `α` is compatible. -/
theorem isCompatible_of_exists_transition {r : ℕ∞ω} (hr : r ≠ 0)
    (hφ : ∀ j, IsLocalDiffeomorph I I r (φ j)) {α : ∀ j, RoughForm I (U j) F k}
    (htrans : ∀ ⦃j l : J⦄ ⦃x : U j⦄ ⦃y : U l⦄, φ j x = φ l y →
      ∃ T : U j → U l, T x = y ∧ MDifferentiableAt I I T x ∧
        φ l ∘ T =ᶠ[𝓝 x] φ j ∧ mpullback I I T (α l) x = α j x) :
    IsCompatible I φ α := by
  refine isCompatible_iff.mpr fun j l x y hxy v w hvw ↦ ?_
  obtain ⟨T, hTx, hTd, hTφ, hTα⟩ := htrans hxy
  rw [← hTα, mpullback_apply]
  have hderiv : ∀ i, mfderiv I I (φ l) (T x) (mfderiv I I T x (v i)) =
      tangentSpaceCast I (φ l y) (φ l (T x)) (mfderiv I I (φ l) y (w i)) := fun i ↦ by
    have hcomp := mfderiv_comp x ((hφ l (T x)).mdifferentiableAt hr) hTd
    have hloc := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I (φ l (T x)) ↦ L (v i))
      hTφ.mfderiv_eq
    calc mfderiv I I (φ l) (T x) (mfderiv I I T x (v i))
        = mfderiv I I (φ l ∘ T) x (v i) := by rw [hcomp]; rfl
      _ = tangentSpaceCast I (φ j x) (φ l (T x)) (mfderiv I I (φ j) x (v i)) := hloc
      _ = tangentSpaceCast I (φ l y) (φ l (T x)) (mfderiv I I (φ l) y (w i)) := by rw [hvw i]; rfl
  subst hTx
  exact congrArg (α l (T x)) (funext fun i ↦
    ((hφ l (T x)).isInvertible_mfderiv hr).injective (hderiv i))

/-- **Characterization of compatibility via overlap transition pullbacks.** For `C^r` local
diffeomorphisms (`1 ≤ r`), `α` is compatible iff for every overlap `φ j x = φ l y` and every `C^1`
transition `T : U j → U l` with `T x = y` and `φ l ∘ T =ᶠ[𝓝 x] φ j`, `(T^* (α l))_x = (α j)_x`. -/
theorem isCompatible_iff_forall_transition_mpullback {r : ℕ∞ω} (hr : 1 ≤ r)
    (hφ : ∀ j, IsLocalDiffeomorph I I r (φ j)) {α : ∀ j, RoughForm I (U j) F k} :
    IsCompatible I φ α ↔
      ∀ ⦃j l : J⦄ ⦃x : U j⦄ ⦃y : U l⦄, φ j x = φ l y →
        ∀ (T : U j → U l), T x = y → ContMDiffAt I I 1 T x →
          φ l ∘ T =ᶠ[𝓝 x] φ j → mpullback I I T (α l) x = α j x := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  refine ⟨fun hcompat j l x y hxy T hTx hTd hTφ ↦ ?_, fun htrans ↦ ?_⟩
  · refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [mpullback_apply]
    have hcomp := mfderiv_comp x ((hφ l (T x)).mdifferentiableAt hr0)
      (hTd.mdifferentiableAt one_ne_zero)
    refine hcompat (by rw [hTx, hxy]) (fun i ↦ mfderiv I I T x (v i)) v fun i ↦ ?_
    have heq := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I (φ l (T x)) ↦ L (v i))
      hTφ.mfderiv_eq
    calc mfderiv I I (φ l) (T x) (mfderiv I I T x (v i))
        = mfderiv I I (φ l ∘ T) x (v i) := by rw [hcomp]; rfl
      _ = tangentSpaceCast I (φ j x) (φ l (T x)) (mfderiv I I (φ j) x (v i)) := heq
  · refine isCompatible_of_exists_transition hr0 hφ fun j l x y hxy ↦ ?_
    let e := (hφ l y).localInverse
    let T : U j → U l := e ∘ φ j
    have hTx : T x = y := by
      simp only [T, Function.comp_apply, hxy]
      exact (hφ l y).localInverse_left_inv (hφ l y).localInverse_mem_target
    have hTc : ContMDiffAt I I 1 T x :=
      ((hφ l y).contMDiffAt_localInverse.of_le hr).comp_of_eq ((hφ j x).contMDiffAt.of_le hr) hxy
    have hTφ : φ l ∘ T =ᶠ[𝓝 x] φ j := by
      have hsrc : e.source ∈ 𝓝 (φ j x) :=
        hxy ▸ (hφ l y).localInverse_open_source.mem_nhds (hφ l y).localInverse_mem_source
      filter_upwards [(hφ j x).contMDiffAt.continuousAt.preimage_mem_nhds hsrc] with z hz
      exact (hφ l y).localInverse_right_inv hz
    exact ⟨T, hTx, hTc.mdifferentiableAt one_ne_zero, hTφ, htrans hxy T hTx hTc hTφ⟩

/-- **Transition pullback characterization for injective covers (e.g. open embeddings).** When
every `φ j` is injective, `T x = y` is automatic from `φ l ∘ T =ᶠ[𝓝 x] φ j`. -/
theorem isCompatible_iff_forall_transition_mpullback_of_injective {r : ℕ∞ω} (hr : 1 ≤ r)
    (hφ : ∀ j, IsLocalDiffeomorph I I r (φ j)) (hinj : ∀ j, Function.Injective (φ j))
    {α : ∀ j, RoughForm I (U j) F k} :
    IsCompatible I φ α ↔
      ∀ ⦃j l : J⦄ ⦃x : U j⦄ ⦃y : U l⦄, φ j x = φ l y →
        ∀ (T : U j → U l), ContMDiffAt I I 1 T x →
          φ l ∘ T =ᶠ[𝓝 x] φ j → mpullback I I T (α l) x = α j x := by
  rw [isCompatible_iff_forall_transition_mpullback hr hφ]
  refine ⟨fun h j l x y hxy T hT hTφ ↦ h hxy T (hinj l (hTφ.eq_of_nhds.trans hxy)) hT hTφ,
    fun h j l x y hxy T _ hT hTφ ↦ h hxy T hT hTφ⟩

section Glue

variable {r : ℕ∞ω} (hr : r ≠ 0) (hφ : ∀ j, IsLocalDiffeomorph I I r (φ j))
  (hcover : ∀ x : M, ∃ j y, φ j y = x)

/-- Glue a family of rough `k`-forms `α j` along a jointly surjective family of `C^r` local
diffeomorphisms `φ j` (`r ≠ 0`) by reading `α j` at a chosen preimage `(j, y)` through
`(d(φ j)_y)⁻¹`. -/
def glue (α : ∀ j, RoughForm I (U j) F k) : RoughForm I M F k := fun x ↦
  let j := (hcover x).choose
  let y := (hcover x).choose_spec.choose
  (α j y).compContinuousLinearMap
    (((hφ j y).mfderivToContinuousLinearEquiv hr).symm.toContinuousLinearMap.comp
      (tangentSpaceCast I x (φ j y)).toContinuousLinearMap)

/-- Unfolding equation for `TauCeti.RoughForm.glue`. -/
theorem glue_def (α : ∀ j, RoughForm I (U j) F k) (x : M) :
    glue hr hφ hcover α x =
      (α (hcover x).choose (hcover x).choose_spec.choose).compContinuousLinearMap
        (((hφ (hcover x).choose (hcover x).choose_spec.choose).mfderivToContinuousLinearEquiv
          hr).symm.toContinuousLinearMap.comp
            (tangentSpaceCast I x
              (φ (hcover x).choose (hcover x).choose_spec.choose)).toContinuousLinearMap) := by rfl

/-- **Pullback recovery for glued rough forms.** Pulling back `TauCeti.RoughForm.glue` along any
piece `φ j` recovers `α j`, provided `α` is compatible. -/
@[simp]
theorem mpullback_glue {α : ∀ j, RoughForm I (U j) F k} (hcompat : IsCompatible I φ α) (j : J) :
    mpullback I I (φ j) (glue hr hφ hcover α) = α j := by
  funext x; refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullback_apply, glue_def]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  let l := (hcover (φ j x)).choose
  let y := (hcover (φ j x)).choose_spec.choose
  refine hcompat (hcover (φ j x)).choose_spec.choose_spec _ v fun i ↦ ?_
  rw [← (hφ l y).mfderivToContinuousLinearEquiv_coe hr]
  exact ((hφ l y).mfderivToContinuousLinearEquiv hr).apply_symm_apply _

/-- Evaluation of a glued rough form on images of tangent vectors under `d(φ j)_x`. -/
theorem glue_apply_mfderiv {α : ∀ j, RoughForm I (U j) F k} (hcompat : IsCompatible I φ α)
    (j : J) (x : U j) (v : Fin k → TangentSpace I x) :
    glue hr hφ hcover α (φ j x) (fun i ↦ mfderiv I I (φ j) x (v i)) = α j x v := by
  rw [← mpullback_apply, mpullback_glue hr hφ hcover hcompat j]

include hr hφ hcover in
/-- Two global rough forms with identical pullbacks on every piece of a jointly surjective local
diffeomorphism cover are equal. -/
theorem eq_of_forall_mpullback_eq {η₁ η₂ : RoughForm I M F k}
    (h : ∀ j, mpullback I I (φ j) η₁ = mpullback I I (φ j) η₂) : η₁ = η₂ := by
  funext x; obtain ⟨j, y, rfl⟩ := hcover x
  exact (mpullback_apply_eq_mpullback_apply_iff ((hφ j y).isInvertible_mfderiv hr).surjective).mp
    (congrFun (h j) y)

/-- **Uniqueness of glued rough forms.** A rough `k`-form `η` on `M` pulls back to `α j` on every
piece iff `η = TauCeti.RoughForm.glue hr hφ hcover α`. -/
theorem forall_mpullback_eq_iff {α : ∀ j, RoughForm I (U j) F k} (hcompat : IsCompatible I φ α)
    {η : RoughForm I M F k} :
    (∀ j, mpullback I I (φ j) η = α j) ↔ η = glue hr hφ hcover α := by
  refine ⟨fun h ↦ eq_of_forall_mpullback_eq hr hφ hcover fun j ↦ ?_, fun h j ↦ ?_⟩
  · rw [h j, mpullback_glue hr hφ hcover hcompat j]
  · rw [h, mpullback_glue hr hφ hcover hcompat j]

include hr hφ hcover in
/-- A family of rough `k`-forms on the pieces of a jointly surjective local diffeomorphism cover
arises as the pullbacks of a global rough `k`-form iff it is compatible. -/
theorem exists_forall_mpullback_eq_iff {α : ∀ j, RoughForm I (U j) F k} :
    (∃ η : RoughForm I M F k, ∀ j, mpullback I I (φ j) η = α j) ↔ IsCompatible I φ α :=
  ⟨fun ⟨η, hη⟩ ↦ by
    have hfun : α = fun j ↦ mpullback I I (φ j) η := funext fun j ↦ (hη j).symm
    rw [hfun]; exact isCompatible_mpullback η,
   fun hcompat ↦ ⟨glue hr hφ hcover α, mpullback_glue hr hφ hcover hcompat⟩⟩

end Glue

end AlgebraicCoeff

end RoughForm

section Regularity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [IsManifold I 1 M] [∀ j, IsManifold I 1 (U j)]

/-- **Piecewise `C^m` regularity of differential forms.** For a jointly surjective cover by `C^r`
local diffeomorphisms with `m + 1 ≤ r` (including `∞` and `ω`), a rough `k`-form `η` on `M` is
`C^m` iff its pullback along every `φ j` is `C^m`. -/
theorem isSmoothForm_iff_forall_mpullback {m r : ℕ∞ω} (hφ : ∀ j, IsLocalDiffeomorph I I r (φ j))
    (hcover : ∀ x : M, ∃ j y, φ j y = x) (hmr : m + 1 ≤ r) {η : RoughForm I M F k} :
    IsSmoothForm I m η ↔ ∀ j, IsSmoothForm I m (mpullback I I (φ j) η) := by
  simp only [isSmoothForm_def]
  refine ⟨fun h j x ↦ ((hφ j x).contMDiffAt_mpullback_form_iff hmr).mpr (h (φ j x)), fun h x ↦ ?_⟩
  obtain ⟨j, y, rfl⟩ := hcover x
  exact ((hφ j y).contMDiffAt_mpullback_form_iff hmr).mp (h j y)

/-- **Regularity transfer for glued forms.** For `m + 1 ≤ r` (including `C^∞` and `C^ω`), the glued
form `TauCeti.RoughForm.glue` is `C^m` iff every piece form `α j` is `C^m`. -/
theorem RoughForm.isSmoothForm_glue_iff {m r : ℕ∞ω} (hr : r ≠ 0)
    (hφ : ∀ j, IsLocalDiffeomorph I I r (φ j)) (hcover : ∀ x : M, ∃ j y, φ j y = x)
    (hmr : m + 1 ≤ r) {α : ∀ j, RoughForm I (U j) F k} (hcompat : RoughForm.IsCompatible I φ α) :
    IsSmoothForm I m (RoughForm.glue hr hφ hcover α) ↔ ∀ j, IsSmoothForm I m (α j) := by
  rw [isSmoothForm_iff_forall_mpullback hφ hcover hmr]
  exact forall_congr' fun j ↦ by rw [RoughForm.mpullback_glue hr hφ hcover hcompat j]

end Regularity

end RoughFormGlue

/-! ### 3. Bundled `SmoothForm.glue`, symplecticity, real-analytic Hamiltonian fields, and flows -/

section SmoothFormGlue

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {J : Type*} {U : J → Type*} [∀ j, TopologicalSpace (U j)] [∀ j, ChartedSpace H (U j)]
  {φ : ∀ j, U j → M} {k : ℕ}

namespace SmoothForm

section SmoothManifold

variable [IsManifold I 1 M] [∀ j, IsManifold I 1 (U j)]
  (hφ : ∀ j, IsLocalDiffeomorph I I ∞ (φ j)) (hcover : ∀ x : M, ∃ j y, φ j y = x)

/-- Glue a compatible family of smooth `k`-forms `α j` along a jointly surjective cover by smooth
local diffeomorphisms `φ j : U j → M`. -/
def glue (α : ∀ j, SmoothForm I (U j) F k)
    (hcompat : RoughForm.IsCompatible I φ (F := F) (k := k) (fun j ↦ (α j).1)) :
    SmoothForm I M F k :=
  ⟨RoughForm.glue (by simp) hφ hcover (F := F) (k := k) (fun j ↦ (α j).1),
    IsSmoothForm.mem_smoothBundleForms <|
      (RoughForm.isSmoothForm_glue_iff (m := ∞) (by simp) hφ hcover (by simp) hcompat).2
        fun j ↦ (α j).isSmoothForm⟩

/-- The underlying rough form of `TauCeti.SmoothForm.glue` is `TauCeti.RoughForm.glue`. -/
theorem coe_glue (α : ∀ j, SmoothForm I (U j) F k)
    (hcompat : RoughForm.IsCompatible I φ (F := F) (k := k) (fun j ↦ (α j).1)) :
    ((glue hφ hcover α hcompat).1 : RoughForm I M F k) =
      RoughForm.glue (by simp) hφ hcover (F := F) (k := k) (fun j ↦ (α j).1) := by rfl

/-- **Pullback recovery for glued smooth forms.** Pulling back `TauCeti.SmoothForm.glue` along
every piece `φ j` recovers `α j`. -/
@[simp]
theorem mpullback_glue (α : ∀ j, SmoothForm I (U j) F k)
    (hcompat : RoughForm.IsCompatible I φ (F := F) (k := k) (fun j ↦ (α j).1)) (j : J) :
    SmoothForm.mpullback (φ j) (hφ j).contMDiff (glue hφ hcover α hcompat) = α j := by
  refine Subtype.ext ?_
  rw [SmoothForm.coe_mpullback, coe_glue]
  exact RoughForm.mpullback_glue (by simp) hφ hcover hcompat j

/-- **Uniqueness of glued smooth forms.** A smooth `k`-form `η` on `M` pulls back to `α j` on every
piece iff `η = TauCeti.SmoothForm.glue hφ hcover α hcompat`. -/
theorem forall_mpullback_eq_iff (α : ∀ j, SmoothForm I (U j) F k)
    (hcompat : RoughForm.IsCompatible I φ (F := F) (k := k) (fun j ↦ (α j).1))
    {η : SmoothForm I M F k} :
    (∀ j, SmoothForm.mpullback (φ j) (hφ j).contMDiff η = α j) ↔
      η = glue hφ hcover α hcompat := by
  simp only [Subtype.ext_iff, SmoothForm.coe_mpullback]
  exact RoughForm.forall_mpullback_eq_iff (by simp) hφ hcover hcompat

/-- **Higher regularity (`C^m`, including real-analytic `C^ω`) of glued smooth forms.** If each
`φ j` is a `C^r` local diffeomorphism with `m + 1 ≤ r`, the glued form is `C^m` iff every `α j`
is `C^m`. -/
theorem isSmoothForm_glue_iff {m r : ℕ∞ω} (hφr : ∀ j, IsLocalDiffeomorph I I r (φ j))
    (hmr : m + 1 ≤ r) (α : ∀ j, SmoothForm I (U j) F k)
    (hcompat : RoughForm.IsCompatible I φ (F := F) (k := k) (fun j ↦ (α j).1)) :
    IsSmoothForm I m ((glue hφ hcover α hcompat).1 : RoughForm I M F k) ↔
      ∀ j, IsSmoothForm I m ((α j).1 : RoughForm I (U j) F k) := by
  rw [isSmoothForm_iff_forall_mpullback hφr hcover hmr]
  exact forall_congr' fun j ↦ by
    rw [coe_glue, RoughForm.mpullback_glue (by simp) hφ hcover hcompat j]

end SmoothManifold

section Closed

variable [IsManifold I 2 M] [∀ j, IsManifold I 2 (U j)]
  (hφ : ∀ j, IsLocalDiffeomorph I I ∞ (φ j)) (hcover : ∀ x : M, ∃ j y, φ j y = x)

include hcover in
/-- **Piecewise closedness criterion.** A smooth `k`-form on `M` is closed iff its pullback along
every piece of a jointly surjective smooth local diffeomorphism cover is closed. -/
theorem isClosed_iff_forall_mpullback {η : SmoothForm I M F k} :
    η.IsClosed ↔ ∀ j, (SmoothForm.mpullback (φ j) (hφ j).contMDiff η).IsClosed := by
  refine ⟨fun h j ↦ h.mpullback (φ j) (hφ j).contMDiff, fun h ↦ ?_⟩
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  intro x; obtain ⟨j, y, rfl⟩ := hcover x
  rw [← (hφ j y).mpullback_apply_eq_zero_iff (by simp)]
  have hcomm : TauCeti.mpullback I I (φ j) (mextDeriv η.1) =
      mextDeriv (SmoothForm.mpullback (φ j) (hφ j).contMDiff η).1 := by
    rw [← mextDerivₗ_apply I k (SmoothForm.mpullback (φ j) (hφ j).contMDiff η),
      mextDerivₗ_mpullback, coe_mpullback, mextDerivₗ_apply]
  rw [hcomm, (isClosed_def _).1 (h j)]; rfl

/-- **Closedness of glued smooth forms.** `TauCeti.SmoothForm.glue` is closed iff every piece form
`α j` is closed. -/
theorem isClosed_glue_iff (α : ∀ j, SmoothForm I (U j) F k)
    (hcompat : RoughForm.IsCompatible I φ (F := F) (k := k) (fun j ↦ (α j).1)) :
    (glue hφ hcover α hcompat).IsClosed ↔ ∀ j, (α j).IsClosed := by
  rw [isClosed_iff_forall_mpullback hφ hcover]
  exact forall_congr' fun j ↦ by rw [mpullback_glue hφ hcover α hcompat j]

end Closed

end SmoothForm

end SmoothFormGlue

section SymplecticGlue

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {J : Type*} {U : J → Type*} [∀ j, TopologicalSpace (U j)] [∀ j, ChartedSpace H (U j)]
  {φ : ∀ j, U j → M}

namespace SmoothTwoForm

section PieceCharacterization

variable [IsManifold I ∞ M] [∀ j, IsManifold I ∞ (U j)]
  (hφ : ∀ j, IsLocalDiffeomorph I I ∞ (φ j)) (hcover : ∀ x : M, ∃ j y, φ j y = x)

include hcover in
/-- **Piecewise nondegeneracy criterion.** A smooth two-form on `M` is fiberwise nondegenerate iff
its pullback along every piece of a jointly surjective smooth local diffeomorphism cover is
nondegenerate. -/
theorem isNondegenerate_iff_forall_mpullback {σ : SmoothTwoForm I M} :
    σ.IsNondegenerate ↔
      ∀ j, SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (φ j) (hφ j).contMDiff σ) := by
  refine ⟨fun h j ↦ h.isNondegenerate_mpullback_of_isLocalDiffeomorph (hφ j), fun h ↦ ?_⟩
  rw [isNondegenerate_iff_separatingLeft]
  intro x v hv; obtain ⟨j, y, rfl⟩ := hcover x
  obtain ⟨u, rfl⟩ := ((hφ j).isInvertible_mfderiv (by simp) y).surjective v
  have hu : u = 0 := isNondegenerate_iff_separatingLeft.1 (h j) y u fun w ↦ by
    rw [SmoothForm.eval₂_mpullback]; exact hv _
  rw [hu, map_zero]

/-- **Nondegeneracy of glued two-forms.** A glued two-form is fiberwise nondegenerate iff every
piece two-form `α j` is fiberwise nondegenerate. -/
theorem isNondegenerate_glue_iff (α : ∀ j, SmoothTwoForm I (U j))
    (hcompat : RoughForm.IsCompatible I φ (F := ℝ) (k := 2) (fun j ↦ (α j).1)) :
    SmoothTwoForm.IsNondegenerate (SmoothForm.glue hφ hcover α hcompat) ↔
      ∀ j, (α j).IsNondegenerate := by
  rw [isNondegenerate_iff_forall_mpullback hφ hcover]
  exact forall_congr' fun j ↦ by rw [SmoothForm.mpullback_glue hφ hcover α hcompat j]

include hcover in
/-- **Piecewise symplecticity criterion.** A smooth two-form on `M` is symplectic iff its pullback
along every piece of a jointly surjective smooth local diffeomorphism cover is symplectic. -/
theorem isSymplectic_iff_forall_mpullback {σ : SmoothTwoForm I M} :
    σ.IsSymplectic ↔
      ∀ j, SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (φ j) (hφ j).contMDiff σ) := by
  refine ⟨fun h j ↦ ⟨(SmoothForm.isClosed_iff_forall_mpullback hφ hcover).1 h.isClosed j,
      (isNondegenerate_iff_forall_mpullback hφ hcover).1 h.isNondegenerate j⟩,
    fun h ↦ ⟨(SmoothForm.isClosed_iff_forall_mpullback hφ hcover).2 fun j ↦ (h j).isClosed,
      (isNondegenerate_iff_forall_mpullback hφ hcover).2 fun j ↦ (h j).isNondegenerate⟩⟩

/-- **Symplecticity of glued two-forms.** A glued two-form is symplectic iff every piece two-form
`α j` is symplectic. -/
theorem isSymplectic_glue_iff (α : ∀ j, SmoothTwoForm I (U j))
    (hcompat : RoughForm.IsCompatible I φ (F := ℝ) (k := 2) (fun j ↦ (α j).1)) :
    SmoothTwoForm.IsSymplectic (SmoothForm.glue hφ hcover α hcompat) ↔
      ∀ j, (α j).IsSymplectic := by
  rw [isSymplectic_iff_forall_mpullback hφ hcover]
  exact forall_congr' fun j ↦ by rw [SmoothForm.mpullback_glue hφ hcover α hcompat j]

end PieceCharacterization

section AnalyticHamiltonian

/-- **Arbitrary-regularity (`C^n`, including `C^ω`) flat map.** If `σ` satisfies
`IsSmoothForm I n σ.1` for `n : ℕ∞ω`, then its flat map `x ↦ σ♭_x` is a `C^n` section of
`Hom(TM, Hom(TM, ℝ))`. -/
theorem contMDiff_flat_of_isSmoothForm [IsManifold I ∞ M] {n : ℕ∞ω} (σ : SmoothTwoForm I M)
    (hσn : IsSmoothForm I n (σ.1 : RoughForm I M ℝ 2)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (σ.flat x)) := by
  have hflat : (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (σ.flat x)) =
      fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (ContinuousAlternatingMap.flatL ℝ E ℝ (σ.1 x)) := by
    funext x; congr 1; ext v w
    rw [flat_apply, SmoothBundleForm.eval₂_apply]
    exact (ContinuousAlternatingMap.flatL_apply_apply (E := E) (σ.1 x) v w).symm
  rw [hflat]; exact fun x₀ ↦ contMDiffAt_sectionAlong_flatL (b := id) (hσn.contMDiff x₀)

/-- **Arbitrary-regularity (`C^n`, including `C^ω`) Hamiltonian vector fields.** For a nondegenerate
two-form `σ` with `IsSmoothForm I n σ.1` on a finite-dimensional manifold, the Hamiltonian vector
field of a `C^(n+1)` function is a `C^n` vector field. -/
theorem IsNondegenerate.contMDiff_hamiltonianVectorField_of_isSmoothForm
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] {n : ℕ∞ω} {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (hσn : IsSmoothForm I n (σ.1 : RoughForm I M ℝ 2)) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) :
    ContMDiff I I.tangent n (T% (σ.hamiltonianVectorField f)) := by
  have hfun : (T% (σ.hamiltonianVectorField f)) =
      fun x ↦ TotalSpace.mk' E x ((σ.flat x).inverse (mvfderiv I f x)) :=
    funext fun x ↦ congrArg (TotalSpace.mk' E x) (hamiltonianVectorField_def σ f x)
  rw [hfun]
  exact ((σ.contMDiff_flat_of_isSmoothForm hσn).clm_bundle_inverse
    hσ.isInvertible_flat).clm_bundle_apply hf.contMDiff_totalSpaceMk_mvfderiv

/-- **Real-analyticity of Hamiltonian vector fields.** On a finite-dimensional real-analytic
manifold, if `σ` is a real-analytic nondegenerate two-form and `f : M → ℝ` is real-analytic, then
the Hamiltonian vector field `X_f` is real-analytic (`C^ω`). -/
theorem IsNondegenerate.contMDiff_omega_hamiltonianVectorField
    [FiniteDimensional ℝ E] [IsManifold I ω M] {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (hσ_an : IsSmoothForm I ω (σ.1 : RoughForm I M ℝ 2)) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ω f) :
    CMDiff ω (fun x ↦ (⟨x, σ.hamiltonianVectorField f x⟩ : TangentBundle I M)) :=
  hσ.contMDiff_hamiltonianVectorField_of_isSmoothForm (n := ω) hσ_an (by simpa using hf)

/-- **Arbitrary-regularity (`C^n`, including `C^ω`) Poisson bracket.** For a nondegenerate smooth
two-form `σ` with `IsSmoothForm I n σ.1` on a finite-dimensional manifold, the Poisson bracket of
two `C^(n+1)` functions is `C^n`. -/
theorem IsNondegenerate.contMDiff_poissonBracket_of_isSmoothForm
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] {n : ℕ∞ω} {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (hσn : IsSmoothForm I n (σ.1 : RoughForm I M ℝ 2)) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) (hg : ContMDiff I 𝓘(ℝ) (n + 1) g) :
    ContMDiff I 𝓘(ℝ) n (σ.poissonBracket f g) := by
  rw [funext (hσ.poissonBracket_eq_mvfderiv f g)]
  exact (hf.contMDiff_mvfderiv_apply le_rfl).comp
    (hσ.contMDiff_hamiltonianVectorField_of_isSmoothForm hσn hg)

/-- **Real-analyticity of the Poisson bracket.** On a finite-dimensional real-analytic manifold,
the Poisson bracket of two real-analytic functions for a real-analytic nondegenerate two-form is
real-analytic (`C^ω`). -/
theorem IsNondegenerate.contMDiff_omega_poissonBracket
    [FiniteDimensional ℝ E] [IsManifold I ω M] {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (hσ_an : IsSmoothForm I ω (σ.1 : RoughForm I M ℝ 2)) {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ω f) (hg : ContMDiff I 𝓘(ℝ) ω g) :
    ContMDiff I 𝓘(ℝ) ω (σ.poissonBracket f g) :=
  hσ.contMDiff_poissonBracket_of_isSmoothForm (n := ω) hσ_an (by simpa using hf) (by simpa using hg)

/-- **Real-analytic Hamiltonian vector fields on glued real-analytic manifolds.** A glued two-form
assembled from real-analytic nondegenerate piece forms along `C^ω` local diffeomorphisms yields a
real-analytic Hamiltonian vector field for any piecewise real-analytic Hamiltonian `f`. -/
theorem contMDiff_omega_hamiltonianVectorField_glue
    [FiniteDimensional ℝ E] [IsManifold I ω M] [∀ j, IsManifold I ω (U j)]
    (hφ : ∀ j, IsLocalDiffeomorph I I ∞ (φ j)) (hφ_an : ∀ j, IsLocalDiffeomorph I I ω (φ j))
    (hcover : ∀ x : M, ∃ j y, φ j y = x) (α : ∀ j, SmoothTwoForm I (U j))
    (hcompat : RoughForm.IsCompatible I φ (F := ℝ) (k := 2) (fun j ↦ (α j).1))
    (hnd : ∀ j, (α j).IsNondegenerate)
    (hα_an : ∀ j, IsSmoothForm I ω ((α j).1 : RoughForm I (U j) ℝ 2))
    {f : M → ℝ} (hf : ∀ j, ContMDiff I 𝓘(ℝ) ω (f ∘ φ j)) :
    CMDiff ω (fun x ↦
      (⟨x, SmoothTwoForm.hamiltonianVectorField (SmoothForm.glue hφ hcover α hcompat) f x⟩ :
        TangentBundle I M)) :=
  ((isNondegenerate_glue_iff hφ hcover α hcompat).2 hnd).contMDiff_omega_hamiltonianVectorField
    ((SmoothForm.isSmoothForm_glue_iff hφ hcover hφ_an (by simp) α hcompat).2 hα_an)
    ((contMDiff_iff_forall_comp_of_isLocalDiffeomorph le_rfl hφ_an hcover).2 hf)

end AnalyticHamiltonian

section PieceHamiltonianDynamics

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [∀ j, IsManifold I ∞ (U j)]
  (hφ : ∀ j, IsLocalDiffeomorph I I ∞ (φ j)) (hcover : ∀ x : M, ∃ j y, φ j y = x)
  (α : ∀ j, SmoothTwoForm I (U j))
  (hcompat : RoughForm.IsCompatible I φ (F := ℝ) (k := 2) (fun j ↦ (α j).1))
  (hnd : ∀ j, (α j).IsNondegenerate)
include hnd

/-- **Hamiltonian vector fields commute with piece embeddings.** On a glued nondegenerate two-form,
`d(φ j)_x` carries the piece Hamiltonian vector field of `g ∘ φ j` to the global Hamiltonian
vector field of `g` at `φ j x`. -/
theorem mfderiv_hamiltonianVectorField_glue_comp (j : J) (x : U j) {g : M → ℝ}
    (hg : MDifferentiableAt I 𝓘(ℝ) g (φ j x)) :
    mfderiv I I (φ j) x ((α j).hamiltonianVectorField (g ∘ φ j) x) =
      SmoothTwoForm.hamiltonianVectorField (SmoothForm.glue hφ hcover α hcompat) g (φ j x) :=
  (hnd j).mfderiv_hamiltonianVectorField_comp
    ((isNondegenerate_glue_iff hφ hcover α hcompat).2 hnd) (hφ j).contMDiff
    (SmoothForm.mpullback_glue hφ hcover α hcompat j)
    ((hφ j).isInvertible_mfderiv (by simp) x).surjective hg

/-- Version of `TauCeti.SmoothTwoForm.mfderiv_hamiltonianVectorField_glue_comp` for a glued
Hamiltonian `TauCeti.glueFun hcover f`. -/
theorem mfderiv_hamiltonianVectorField_glueFun {f : ∀ j, U j → ℝ}
    (hfcompat : ∀ ⦃j k x y⦄, φ j x = φ k y → f j x = f k y) (j : J) (x : U j)
    (hfx : MDifferentiableAt I 𝓘(ℝ) (f j) x) :
    mfderiv I I (φ j) x ((α j).hamiltonianVectorField (f j) x) =
      SmoothTwoForm.hamiltonianVectorField (SmoothForm.glue hφ hcover α hcompat)
        (glueFun hcover f) (φ j x) := by
  have hcomp := glueFun_comp_of_compat hcover hfcompat j
  have hgx : MDifferentiableAt I 𝓘(ℝ) (glueFun hcover f) (φ j x) := by
    have hinv := (hφ j x).localInverse_isLocalDiffeomorphAt.mdifferentiableAt (by simp)
    have hx : (hφ j x).localInverse (φ j x) = x :=
      (hφ j x).localInverse_left_inv (hφ j x).localInverse_mem_target
    rw [← hx] at hfx
    refine (hfx.comp (φ j x) hinv).congr_of_eventuallyEq ?_
    filter_upwards [(hφ j x).localInverse.open_source.mem_nhds
      (hφ j x).localInverse_mem_source] with z hz
    rw [Function.comp_apply, ← glueFun_apply_of_compat hcover hfcompat j,
      (hφ j x).localInverse_right_inv hz]
  rw [← hcomp]
  exact mfderiv_hamiltonianVectorField_glue_comp hφ hcover α hcompat hnd j x hgx

/-- **Poisson brackets commute with piece embeddings.** On a glued nondegenerate two-form, the
piece Poisson bracket of `g ∘ φ j` and `k ∘ φ j` at `x` equals the global Poisson bracket of `g`
and `k` at `φ j x`. -/
theorem poissonBracket_glue_comp (j : J) (x : U j) {g k : M → ℝ}
    (hg : MDifferentiableAt I 𝓘(ℝ) g (φ j x)) (hk : MDifferentiableAt I 𝓘(ℝ) k (φ j x)) :
    (α j).poissonBracket (g ∘ φ j) (k ∘ φ j) x =
      SmoothTwoForm.poissonBracket (SmoothForm.glue hφ hcover α hcompat) g k (φ j x) :=
  (hnd j).poissonBracket_comp
    ((isNondegenerate_glue_iff hφ hcover α hcompat).2 hnd) (hφ j).contMDiff
    (SmoothForm.mpullback_glue hφ hcover α hcompat j)
    ((hφ j).isInvertible_mfderiv (by simp) x).surjective hg hk

/-- Version of `TauCeti.SmoothTwoForm.poissonBracket_glue_comp` for glued Hamiltonians. -/
theorem poissonBracket_glueFun {f₁ f₂ : ∀ j, U j → ℝ}
    (hf₁compat : ∀ ⦃j k x y⦄, φ j x = φ k y → f₁ j x = f₁ k y)
    (hf₂compat : ∀ ⦃j k x y⦄, φ j x = φ k y → f₂ j x = f₂ k y) (j : J) (x : U j)
    (hf₁ : MDifferentiableAt I 𝓘(ℝ) (f₁ j) x) (hf₂ : MDifferentiableAt I 𝓘(ℝ) (f₂ j) x) :
    (α j).poissonBracket (f₁ j) (f₂ j) x =
      SmoothTwoForm.poissonBracket (SmoothForm.glue hφ hcover α hcompat)
        (glueFun hcover f₁) (glueFun hcover f₂) (φ j x) := by
  have h1 := mfderiv_hamiltonianVectorField_glueFun hφ hcover α hcompat hnd hf₁compat j x hf₁
  have h2 := mfderiv_hamiltonianVectorField_glueFun hφ hcover α hcompat hnd hf₂compat j x hf₂
  rw [poissonBracket_def, poissonBracket_def, ← h1, ← h2, ← SmoothForm.eval₂_mpullback (φ j)
    (hφ j).contMDiff, SmoothForm.mpullback_glue hφ hcover α hcompat j]

/-- **Local Hamiltonian integral curves push forward along piece embeddings.** On a glued
nondegenerate two-form, an integral curve `γ` on `s ⊆ ℝ` of the piece Hamiltonian vector field of
`g ∘ φ j` maps under `φ j` to an integral curve on `s` of the global Hamiltonian vector field
of `g`. -/
theorem isMIntegralCurveOn_comp_hamiltonianVectorField_glue (j : J) {g : M → ℝ} {γ : ℝ → U j}
    {s : Set ℝ} (hg : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ) g (φ j (γ t)))
    (hγ : IsMIntegralCurveOn γ ((α j).hamiltonianVectorField (g ∘ φ j)) s) :
    IsMIntegralCurveOn (φ j ∘ γ)
      (SmoothTwoForm.hamiltonianVectorField (SmoothForm.glue hφ hcover α hcompat) g) s :=
  hγ.map_of_mfderiv_eq (fun t _ ↦ ((hφ j).contMDiff (γ t)).mdifferentiableAt (by simp))
    fun t ht ↦ mfderiv_hamiltonianVectorField_glue_comp hφ hcover α hcompat hnd j (γ t) (hg t ht)

/-- **Global Hamiltonian integral curves push forward along piece embeddings.** On a glued
nondegenerate two-form, any global integral curve `γ` of the piece Hamiltonian vector field of
`g ∘ φ j` maps under `φ j` to a global integral curve of the global Hamiltonian vector field
of `g`. -/
theorem isMIntegralCurve_comp_hamiltonianVectorField_glue (j : J) {g : M → ℝ} {γ : ℝ → U j}
    (hg : ∀ t, MDifferentiableAt I 𝓘(ℝ) g (φ j (γ t)))
    (hγ : IsMIntegralCurve γ ((α j).hamiltonianVectorField (g ∘ φ j))) :
    IsMIntegralCurve (φ j ∘ γ)
      (SmoothTwoForm.hamiltonianVectorField (SmoothForm.glue hφ hcover α hcompat) g) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at hγ ⊢
  exact isMIntegralCurveOn_comp_hamiltonianVectorField_glue hφ hcover α hcompat hnd j
    (fun t _ ↦ hg t) hγ

/-- Version of `TauCeti.SmoothTwoForm.isMIntegralCurve_comp_hamiltonianVectorField_glue` for a
glued Hamiltonian `TauCeti.glueFun hcover f`. -/
theorem isMIntegralCurve_comp_hamiltonianVectorField_glueFun {f : ∀ j, U j → ℝ}
    (hfcompat : ∀ ⦃j k x y⦄, φ j x = φ k y → f j x = f k y) (j : J) {γ : ℝ → U j}
    (hf : ∀ t, MDifferentiableAt I 𝓘(ℝ) (f j) (γ t))
    (hγ : IsMIntegralCurve γ ((α j).hamiltonianVectorField (f j))) :
    IsMIntegralCurve (φ j ∘ γ)
      (SmoothTwoForm.hamiltonianVectorField (SmoothForm.glue hφ hcover α hcompat)
        (glueFun hcover f)) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at hγ ⊢
  exact hγ.map_of_mfderiv_eq (fun t _ ↦ ((hφ j).contMDiff (γ t)).mdifferentiableAt (by simp))
    fun t _ ↦ mfderiv_hamiltonianVectorField_glueFun hφ hcover α hcompat hnd hfcompat j (γ t) (hf t)

end PieceHamiltonianDynamics

end SmoothTwoForm

end SymplecticGlue

/-! ### 4. Concrete two-piece planar witnesses (active symplectic gluing and overlap failure) -/

section PlanarWitnesses

/-- The open half-space `{p : ℝ × ℝ | p.1 < 1}` used as the first piece of the planar cover. -/
def planeLeftHalf : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | p.1 < 1}, isOpen_lt continuous_fst continuous_const⟩

/-- The open half-space `{p : ℝ × ℝ | -1 < p.1}` used as the second piece of the planar cover. -/
def planeRightHalf : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | -1 < p.1}, isOpen_lt continuous_const continuous_fst⟩

/-- The `Bool`-indexed two-piece open cover of `ℝ × ℝ` by `{p.1 < 1}` and `{p.1 > -1}`. -/
def planeHalfPiece : Bool → TopologicalSpace.Opens (ℝ × ℝ)
  | true => planeLeftHalf
  | false => planeRightHalf

@[simp] theorem mem_planeLeftHalf_iff (p : ℝ × ℝ) : p ∈ planeLeftHalf ↔ p.1 < 1 := by rfl

@[simp] theorem mem_planeRightHalf_iff (p : ℝ × ℝ) : p ∈ planeRightHalf ↔ -1 < p.1 := by rfl

@[simp] theorem planeHalfPiece_true : planeHalfPiece true = planeLeftHalf := by rfl

@[simp] theorem planeHalfPiece_false : planeHalfPiece false = planeRightHalf := by rfl

/-- Each half-space inclusion of the planar two-piece cover is a `C^r` local diffeomorphism. -/
theorem planeHalfPiece_isLocalDiffeomorph (r : ℕ∞ω) (b : Bool) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) r (Subtype.val : planeHalfPiece b → ℝ × ℝ) :=
  fun x ↦ isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (n := r) x

/-- The two open half-spaces `{p.1 < 1}` and `{p.1 > -1}` jointly cover `ℝ × ℝ`. -/
theorem planeHalfPiece_cover (x : ℝ × ℝ) :
    ∃ (b : Bool) (y : planeHalfPiece b), (y : ℝ × ℝ) = x := by
  by_cases hx : x.1 < 1
  · exact ⟨true, ⟨x, by simpa using hx⟩, rfl⟩
  · exact ⟨false, ⟨x, by simp; linarith⟩, rfl⟩

/-- **Active Hausdorff witness.** The two-piece open-embedding cover of `ℝ × ℝ` by `{p.1 < 1}`
and `{p.1 > -1}` satisfies the closed-overlap Hausdorffness criterion. -/
theorem planeHalfSpaceCover_t2Space :
    IsClosed {p : planeLeftHalf × planeRightHalf | (p.1 : ℝ × ℝ) = (p.2 : ℝ × ℝ)} :=
  (t2Space_iff_isClosed_eq_of_two_isOpenEmbedding
    planeLeftHalf.isOpen.isOpenEmbedding_subtypeVal
    planeRightHalf.isOpen.isOpenEmbedding_subtypeVal
    fun x ↦ by
      by_cases hx : x.1 < 1
      · exact Or.inl ⟨⟨x, (mem_planeLeftHalf_iff x).2 hx⟩, rfl⟩
      · exact Or.inr ⟨⟨x, (mem_planeRightHalf_iff x).2 (by linarith)⟩, rfl⟩).1 inferInstance

/-- **Active two-piece symplectic gluing witness.** Restricting `stdSymplecticForm.constSmooth`
to `{p.1 < 1}` and `{p.1 > -1}` yields a compatible family of symplectic two-forms whose glued
smooth two-form on `ℝ × ℝ` is symplectic and recovers `stdSymplecticForm.constSmooth`. -/
theorem planeHalfSpaceCover_symplectic_glue_witness :
    ∃ (α : ∀ b : Bool, SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (planeHalfPiece b))
      (hcompat : RoughForm.IsCompatible 𝓘(ℝ, ℝ × ℝ)
        (fun b (y : planeHalfPiece b) ↦ (y : ℝ × ℝ)) (F := ℝ) (k := 2) (fun b ↦ (α b).1)),
      (∀ b, (α b).IsSymplectic) ∧
      SmoothTwoForm.IsSymplectic
        (SmoothForm.glue (planeHalfPiece_isLocalDiffeomorph ∞) planeHalfPiece_cover α hcompat) ∧
      SmoothForm.glue (planeHalfPiece_isLocalDiffeomorph ∞) planeHalfPiece_cover α hcompat =
        (stdSymplecticForm (V := ℝ)).constSmooth := by
  let σ₀ : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := (stdSymplecticForm (V := ℝ)).constSmooth
  let α : ∀ b : Bool, SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (planeHalfPiece b) :=
    fun b ↦ SmoothForm.mpullback (Subtype.val : planeHalfPiece b → ℝ × ℝ)
      (planeHalfPiece_isLocalDiffeomorph ∞ b).contMDiff σ₀
  have hcompat : RoughForm.IsCompatible 𝓘(ℝ, ℝ × ℝ)
      (fun b (y : planeHalfPiece b) ↦ (y : ℝ × ℝ)) (F := ℝ) (k := 2) (fun b ↦ (α b).1) := by
    have hfun : (fun b ↦ ((α b).1 : RoughForm 𝓘(ℝ, ℝ × ℝ) (planeHalfPiece b) ℝ 2)) =
        fun b ↦ TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (Subtype.val : planeHalfPiece b → ℝ × ℝ) σ₀.1 :=
      funext fun b ↦ SmoothForm.coe_mpullback (Subtype.val : planeHalfPiece b → ℝ × ℝ)
        (planeHalfPiece_isLocalDiffeomorph ∞ b).contMDiff σ₀
    rw [hfun]
    exact RoughForm.isCompatible_mpullback (I := 𝓘(ℝ, ℝ × ℝ))
      (φ := fun b (y : planeHalfPiece b) ↦ (y : ℝ × ℝ)) σ₀.1
  have hsymp : ∀ b, (α b).IsSymplectic :=
    (SmoothTwoForm.isSymplectic_iff_forall_mpullback (planeHalfPiece_isLocalDiffeomorph ∞)
      planeHalfPiece_cover).1 (SymplecticForm.isSymplectic_constSmooth _)
  have hglue_eq : SmoothForm.glue (planeHalfPiece_isLocalDiffeomorph ∞) planeHalfPiece_cover α
      hcompat = σ₀ :=
    ((SmoothForm.forall_mpullback_eq_iff (planeHalfPiece_isLocalDiffeomorph ∞)
      planeHalfPiece_cover α hcompat).1 fun _ ↦ rfl).symm
  exact ⟨α, hcompat, hsymp,
    (SmoothTwoForm.isSymplectic_glue_iff (planeHalfPiece_isLocalDiffeomorph ∞)
      planeHalfPiece_cover α hcompat).2 hsymp, hglue_eq⟩

/-- **Negative witness for overlap compatibility.** Equipping `{p.1 < 1}` with the standard planar
symplectic form and `{p.1 > -1}` with its negative produces two individually symplectic forms that
fail `TauCeti.RoughForm.IsCompatible` on the overlap strip `{-1 < p.1 < 1}` (at `(0, 0)`). -/
theorem planeHalfSpaceCover_not_isCompatible_neg_witness :
    ∃ α : ∀ b : Bool, SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (planeHalfPiece b),
      (∀ b, (α b).IsSymplectic) ∧
      ¬ RoughForm.IsCompatible 𝓘(ℝ, ℝ × ℝ)
        (fun b (y : planeHalfPiece b) ↦ (y : ℝ × ℝ)) (F := ℝ) (k := 2) (fun b ↦ (α b).1) := by
  let σ₀ : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := (stdSymplecticForm (V := ℝ)).constSmooth
  let α : ∀ b : Bool, SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (planeHalfPiece b) := fun b ↦
    match b with
    | true => SmoothForm.mpullback (Subtype.val : planeHalfPiece true → ℝ × ℝ)
        (planeHalfPiece_isLocalDiffeomorph ∞ true).contMDiff σ₀
    | false => SmoothForm.mpullback (Subtype.val : planeHalfPiece false → ℝ × ℝ)
        (planeHalfPiece_isLocalDiffeomorph ∞ false).contMDiff (-σ₀)
  refine ⟨α, fun b ↦ ?_, fun hcompat ↦ ?_⟩
  · cases b
    · exact ⟨(SymplecticForm.isClosed_constSmooth _).neg.mpullback _ _,
        (SymplecticForm.isNondegenerate_constSmooth _).neg
          |>.isNondegenerate_mpullback_of_isLocalDiffeomorph
            (planeHalfPiece_isLocalDiffeomorph ∞ false)⟩
    · exact ⟨(SymplecticForm.isClosed_constSmooth _).mpullback _ _,
        (SymplecticForm.isNondegenerate_constSmooth _)
          |>.isNondegenerate_mpullback_of_isLocalDiffeomorph
            (planeHalfPiece_isLocalDiffeomorph ∞ true)⟩
  · let x₀ : planeHalfPiece true := ⟨(0, 0), by simp⟩
    let y₀ : planeHalfPiece false := ⟨(0, 0), by simp⟩
    let p₀ : ℝ × ℝ := (0, 0)
    let u₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p₀ := (NormedSpace.fromTangentSpace p₀).symm (1, 0)
    let u₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p₀ := (NormedSpace.fromTangentSpace p₀).symm (0, 1)
    let et :=
      (planeHalfPiece_isLocalDiffeomorph ∞ true x₀).mfderivToContinuousLinearEquiv (by simp)
    let ef :=
      (planeHalfPiece_isLocalDiffeomorph ∞ false y₀).mfderivToContinuousLinearEquiv (by simp)
    let v : Fin 2 → TangentSpace 𝓘(ℝ, ℝ × ℝ) x₀ := ![et.symm u₁, et.symm u₂]
    let w : Fin 2 → TangentSpace 𝓘(ℝ, ℝ × ℝ) y₀ := ![ef.symm u₁, ef.symm u₂]
    have ht := (planeHalfPiece_isLocalDiffeomorph ∞ true x₀).mfderivToContinuousLinearEquiv_coe
      (by simp)
    have hf := (planeHalfPiece_isLocalDiffeomorph ∞ false y₀).mfderivToContinuousLinearEquiv_coe
      (by simp)
    have hvw : ∀ i, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (Subtype.val : planeHalfPiece true → ℝ × ℝ) x₀ (v i) =
        tangentSpaceCast 𝓘(ℝ, ℝ × ℝ) (y₀ : ℝ × ℝ) (x₀ : ℝ × ℝ)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
            (Subtype.val : planeHalfPiece false → ℝ × ℝ) y₀ (w i)) := fun i ↦ by
      rw [← ht, ← hf]
      fin_cases i
      · exact (et.apply_symm_apply u₁).trans (ef.apply_symm_apply u₁).symm
      · exact (et.apply_symm_apply u₂).trans (ef.apply_symm_apply u₂).symm
    have heq := hcompat (x := x₀) (y := y₀) rfl v w hvw
    have heval_std : σ₀.1 p₀ ![u₁, u₂] = 1 := by
      rw [← SmoothBundleForm.eval₂_apply]
      have h0 := SymplecticForm.fromTangentSpace_constSmooth_apply
        (stdSymplecticForm (V := ℝ)) p₀ u₁ u₂
      simpa only [u₁, u₂, ContinuousLinearEquiv.apply_symm_apply, stdSymplecticForm_apply,
        real_inner_self_eq_norm_sq, norm_one, norm_zero, one_pow, zero_pow two_ne_zero, sub_zero]
        using h0
    have hlhs : (α true).1 x₀ v = 1 := by
      rw [SmoothForm.coe_mpullback (Subtype.val : planeHalfPiece true → ℝ × ℝ)
        (planeHalfPiece_isLocalDiffeomorph ∞ true).contMDiff σ₀, TauCeti.mpullback_apply]
      have harg : (fun i ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (Subtype.val : planeHalfPiece true → ℝ × ℝ) x₀ (v i)) = ![u₁, u₂] := by
        funext i; rw [← ht]; fin_cases i
        · exact et.apply_symm_apply u₁
        · exact et.apply_symm_apply u₂
      rw [harg]; exact heval_std
    have hrhs : (α false).1 y₀ w = -1 := by
      rw [SmoothForm.coe_mpullback (Subtype.val : planeHalfPiece false → ℝ × ℝ)
        (planeHalfPiece_isLocalDiffeomorph ∞ false).contMDiff (-σ₀), TauCeti.mpullback_apply]
      have harg : (fun i ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
          (Subtype.val : planeHalfPiece false → ℝ × ℝ) y₀ (w i)) = ![u₁, u₂] := by
        funext i; rw [← hf]; fin_cases i
        · exact ef.apply_symm_apply u₁
        · exact ef.apply_symm_apply u₂
      rw [harg, SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
        heval_std]
    rw [hlhs, hrhs] at heq
    norm_num at heq

end PlanarWitnesses

end TauCeti

end
