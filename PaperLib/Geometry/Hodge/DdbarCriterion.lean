/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hodge.DdbarDecomposition

/-!
# Hodge Filtration, Strictness, and the DGMS $\partial\bar{\partial}$-Criterion

On a complex manifold $M$ modelled without boundary on a complex normed vector space $E$, this
module develops the Hodge filtration on smooth complex-valued differential forms and complex de
Rham cohomology, and establishes the Deligne–Griffiths–Morgan–Sullivan cohomological criterion
for the global $\partial\bar{\partial}$-lemma (`TauCeti.IsDdbarManifold E M`) entirely under
standard Lean axioms:

1. **Hodge and conjugate Hodge filtrations on smooth forms**:
   `ComplexManifold.hodgeFiltrationForms` ($F^p A^k(M; \mathbb{C})$) and
   `ComplexManifold.conjHodgeFiltrationForms` ($\overline{F}^q A^k(M; \mathbb{C})$), defined by the
   vanishing of $(r, s)$-type components with $r < p$ (resp. $s < q$), together with antitonicity,
   boundary values at $p = 0$ and $p > k$, inclusion of $(p, q)$-forms, conjugation symmetry,
   stability under the exterior derivative $d$, and the $(p, q)$-component identity relating $d$ on
   $F^p A^{p+q}$ to $\bar{\partial}$ on $(p, q)$-components.
2. **Hodge and conjugate Hodge filtrations on complex de Rham cohomology**:
   `ComplexManifold.hodgeFiltrationCohomology` ($F^p H^k_{\mathrm{dR}}(M; \mathbb{C})$) and
   `ComplexManifold.conjHodgeFiltrationCohomology`
   ($\overline{F}^q H^k_{\mathrm{dR}}(M; \mathbb{C})$), identification of $\overline{F}^q H^k$
   with the image of $F^q H^k$ under canonical complex de Rham conjugation, boundary values, and
   inclusion of Bott–Chern cocycle classes.
3. **Strictness ($E_1$-degeneration) of the Hodge filtration**:
   `ComplexManifold.IsHodgeFiltrationStrict`, asserting that every $d$-exact form in
   $F^p A^{k+1}(M; \mathbb{C})$ admits a $d$-primitive in $F^p A^k(M; \mathbb{C})$, together with
   its conjugate counterpart deduced via coefficient conjugation.
4. **DGMS cohomological $\partial\bar{\partial}$-criterion**:
   `ComplexManifold.isDdbarManifold_of_strict_of_isCompl`, proving that strictness of the Hodge
   filtration together with complementarity of $F^p H^k_{\mathrm{dR}}(M; \mathbb{C})$ and
   $\overline{F}^{k+1-p} H^k_{\mathrm{dR}}(M; \mathbb{C})$ for all $k \in \mathbb{N}$ and
   $p \le k + 1$ implies `TauCeti.IsDdbarManifold E M`.
5. **Symmetry reductions and nontrivial witnesses**:
   conjugation symmetry of complementarity, the degree-$3$ (threefold) specialization
   `ComplexManifold.isDdbarManifold_of_strict_of_threefold`, a positive witness on the compact
   two-point complex manifold `Bool` modelled on `Fin 0 → ℂ`, and a negative witness on
   $\mathbb{C}$.

## Main declarations

- `ComplexManifold.hodgeFiltrationForms`, `ComplexManifold.conjHodgeFiltrationForms`,
  `ComplexManifold.mem_hodgeFiltrationForms_iff`,
  `ComplexManifold.mem_conjHodgeFiltrationForms_iff`,
  `ComplexManifold.typeForms_le_hodgeFiltrationForms`,
  `ComplexManifold.typeForms_le_conjHodgeFiltrationForms`,
  `ComplexManifold.conj_mem_conjHodgeFiltrationForms_iff`,
  `ComplexManifold.mextDeriv_mem_hodgeFiltrationForms`,
  `ComplexManifold.mextDeriv_mem_conjHodgeFiltrationForms`,
  `ComplexManifold.typeProjection_mextDeriv_eq_delBar_of_mem_hodgeFiltrationForms`,
  `ComplexManifold.delBarType_typeProjection_eq_of_mextDeriv_eq`.
- `ComplexManifold.hodgeFiltrationCohomology`, `ComplexManifold.conjHodgeFiltrationCohomology`,
  `ComplexManifold.conjHodgeFiltrationCohomology_eq_map_conjugation`,
  `ComplexManifold.bottChern_closed_mem_hodgeFiltrationCohomology`.
- `ComplexManifold.IsHodgeFiltrationStrict`, `ComplexManifold.isHodgeFiltrationStrict_iff`,
  `ComplexManifold.IsHodgeFiltrationStrict.conj_exact`.
- `ComplexManifold.isDdbarManifold_of_strict_of_isCompl`,
  `ComplexManifold.isCompl_hodgeFiltrationCohomology_symm`,
  `ComplexManifold.isDdbarManifold_of_strict_of_threefold`.
- `ComplexManifold.isHodgeFiltrationStrict_of_subsingleton`,
  `ComplexManifold.isCompl_hodgeFiltrationCohomology_of_subsingleton`,
  `ComplexManifold.dgms_criterion_witness_bool`,
  `ComplexManifold.not_dgms_criterion_complex`.

## References

- P. Deligne, P. Griffiths, J. Morgan, and D. Sullivan, *Real homotopy theory of Kähler
  manifolds*, Inventiones Mathematicae **29** (1975), 245–274.
-/

public section

noncomputable section

open scoped Manifold ContDiff Topology ComplexConjugate TauCeti.ComplexManifold
open TauCeti TauCeti.SmoothAlmostComplexStructure

namespace ComplexManifold

/-! ### 1. Hodge and conjugate Hodge filtrations on smooth complex forms -/

section FormFiltration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem conjCLE_smul_eq (c z : ℂ) :
    (Complex.conjCLE : ℂ →L[ℝ] ℂ) (c • z) = conj c • (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := by
  change conj (c * z) = conj c * conj z
  exact map_mul (starRingEnd ℂ) c z

private theorem mapCoeff_conjCLE_involutive {k : ℕ} (η : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) η) = η := by
  ext x v
  simp

variable (E M) in
/-- The `p`-th step `F^p A^k(M; ℂ)` of the Hodge filtration on smooth complex-valued `k`-forms,
consisting of forms whose `(r, s)`-type projection vanishes whenever `r + s = k` and `r < p`. -/
def hodgeFiltrationForms (k p : ℕ) : Submodule ℂ (SmoothForm 𝓘(ℝ, E) M ℂ k) where
  carrier := {η | ∀ r s : ℕ, r + s = k → r < p →
    (ofComplexManifold E M).typeProjection r s η = 0}
  add_mem' {η₁ η₂} h₁ h₂ r s hrs hr := by
    rw [map_add, h₁ r s hrs hr, h₂ r s hrs hr, add_zero]
  zero_mem' r s _ _ := map_zero _
  smul_mem' c {η} h r s hrs hr := by
    rw [map_smul, h r s hrs hr, smul_zero]

variable (E M) in
/-- The `q`-th step `conj F^q A^k(M; ℂ)` of the conjugate Hodge filtration on smooth
complex-valued `k`-forms, consisting of forms whose `(r, s)`-type projection vanishes whenever
`r + s = k` and `s < q`. -/
def conjHodgeFiltrationForms (k q : ℕ) : Submodule ℂ (SmoothForm 𝓘(ℝ, E) M ℂ k) where
  carrier := {η | ∀ r s : ℕ, r + s = k → s < q →
    (ofComplexManifold E M).typeProjection r s η = 0}
  add_mem' {η₁ η₂} h₁ h₂ r s hrs hs := by
    rw [map_add, h₁ r s hrs hs, h₂ r s hrs hs, add_zero]
  zero_mem' r s _ _ := map_zero _
  smul_mem' c {η} h r s hrs hs := by
    rw [map_smul, h r s hrs hs, smul_zero]

@[simp]
theorem mem_hodgeFiltrationForms_iff {k p : ℕ} {η : SmoothForm 𝓘(ℝ, E) M ℂ k} :
    η ∈ hodgeFiltrationForms E M k p ↔
      ∀ r s : ℕ, r + s = k → r < p → (ofComplexManifold E M).typeProjection r s η = 0 :=
  Iff.rfl

@[simp]
theorem mem_conjHodgeFiltrationForms_iff {k q : ℕ} {η : SmoothForm 𝓘(ℝ, E) M ℂ k} :
    η ∈ conjHodgeFiltrationForms E M k q ↔
      ∀ r s : ℕ, r + s = k → s < q → (ofComplexManifold E M).typeProjection r s η = 0 :=
  Iff.rfl

/-- The Hodge filtration on smooth `k`-forms is decreasing in the filtration degree. -/
theorem hodgeFiltrationForms_antitone (k : ℕ) : Antitone (hodgeFiltrationForms E M k) :=
  fun _ _ hp _ hη r s hrs hr ↦ hη r s hrs (lt_of_lt_of_le hr hp)

/-- The conjugate Hodge filtration on smooth `k`-forms is decreasing in the filtration degree. -/
theorem conjHodgeFiltrationForms_antitone (k : ℕ) :
    Antitone (conjHodgeFiltrationForms E M k) :=
  fun _ _ hq _ hη r s hrs hs ↦ hη r s hrs (lt_of_lt_of_le hs hq)

/-- At filtration degree `0`, the Hodge filtration on `k`-forms is the whole space. -/
@[simp]
theorem hodgeFiltrationForms_zero (k : ℕ) : hodgeFiltrationForms E M k 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ _ hr ↦ absurd hr (Nat.not_lt_zero _)

/-- At filtration degree `0`, the conjugate Hodge filtration on `k`-forms is the whole space. -/
@[simp]
theorem conjHodgeFiltrationForms_zero (k : ℕ) : conjHodgeFiltrationForms E M k 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ _ hs ↦ absurd hs (Nat.not_lt_zero _)

/-- Above the form degree (`k < p`), the Hodge filtration on `k`-forms vanishes. -/
theorem hodgeFiltrationForms_of_lt {k p : ℕ} (h : k < p) : hodgeFiltrationForms E M k p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro η hη
  rw [← (ofComplexManifold E M).sum_typeProjection η]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have hsum : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
  exact hη pq.1 pq.2 hsum (by omega)

/-- Above the form degree (`k < q`), the conjugate Hodge filtration on `k`-forms vanishes. -/
theorem conjHodgeFiltrationForms_of_lt {k q : ℕ} (h : k < q) :
    conjHodgeFiltrationForms E M k q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro η hη
  rw [← (ofComplexManifold E M).sum_typeProjection η]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have hsum : pq.1 + pq.2 = k := Finset.mem_antidiagonal.mp hpq
  exact hη pq.1 pq.2 hsum (by omega)

/-- Smooth `(p, q)`-forms lie in `F^p A^{p + q}(M; ℂ)`. -/
theorem typeForms_le_hodgeFiltrationForms (p q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) p q ≤ hodgeFiltrationForms E M (p + q) p := by
  intro φ hφ r s _ hr
  have htype : φ.IsOfType (ofComplexManifold E M) p q :=
    ((ofComplexManifold E M).mem_typeForms p q φ).mp hφ
  exact htype.typeProjection_of_ne (by grind)

/-- Smooth `(p, q)`-forms lie in `conj F^q A^{p + q}(M; ℂ)`. -/
theorem typeForms_le_conjHodgeFiltrationForms (p q : ℕ) :
    (ofComplexManifold E M).typeForms (F := ℂ) p q ≤
      conjHodgeFiltrationForms E M (p + q) q := by
  intro φ hφ r s _ hs
  have htype : φ.IsOfType (ofComplexManifold E M) p q :=
    ((ofComplexManifold E M).mem_typeForms p q φ).mp hφ
  exact htype.typeProjection_of_ne (by grind)

/-- Transporting a `(p, q)`-form across `p + q = k` lands in `F^p A^k(M; ℂ)`. -/
theorem cast_mem_hodgeFiltrationForms_of_mem_typeForms {p q k : ℕ} (hpq : p + q = k)
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ (p + q)}
    (hφ : φ ∈ (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq φ ∈
      hodgeFiltrationForms E M k p := by
  subst hpq
  exact typeForms_le_hodgeFiltrationForms p q hφ

/-- Transporting a `(p, q)`-form across `p + q = k` lands in `conj F^q A^k(M; ℂ)`. -/
theorem cast_mem_conjHodgeFiltrationForms_of_mem_typeForms {p q k : ℕ} (hpq : p + q = k)
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ (p + q)}
    (hφ : φ ∈ (ofComplexManifold E M).typeForms (F := ℂ) p q) :
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hpq φ ∈
      conjHodgeFiltrationForms E M k q := by
  subst hpq
  exact typeForms_le_conjHodgeFiltrationForms p q hφ

/-- Pointwise complex conjugation identifies `F^q A^k(M; ℂ)` with `conj F^q A^k(M; ℂ)`. -/
theorem conj_mem_conjHodgeFiltrationForms_iff {k q : ℕ} (η : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) η ∈
        conjHodgeFiltrationForms E M k q ↔
      η ∈ hodgeFiltrationForms E M k q := by
  constructor
  · intro hη r s hrs hr
    have hproj := hη s r (by omega) hr
    rw [← (ofComplexManifold E M).mapCoeff_typeProjection_of_map_smul_conj conjCLE_smul_eq]
      at hproj
    have hback := congrArg (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)) hproj
    simpa [mapCoeff_conjCLE_involutive] using hback
  · intro hη r s hrs hs
    rw [← (ofComplexManifold E M).mapCoeff_typeProjection_of_map_smul_conj conjCLE_smul_eq,
      hη s r (by omega) hs, map_zero]

/-- Pointwise complex conjugation maps `conj F^p A^k(M; ℂ)` onto `F^p A^k(M; ℂ)`. -/
theorem conj_mem_hodgeFiltrationForms_iff {k p : ℕ} (η : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) η ∈
        hodgeFiltrationForms E M k p ↔
      η ∈ conjHodgeFiltrationForms E M k p := by
  rw [← conj_mem_conjHodgeFiltrationForms_iff, mapCoeff_conjCLE_involutive]

/-- The exterior derivative preserves the Hodge filtration: `d (F^p A^k) ⊆ F^p A^{k + 1}`. -/
theorem mextDeriv_mem_hodgeFiltrationForms {k p : ℕ} {η : SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hη : η ∈ hodgeFiltrationForms E M k p) :
    mextDerivₗ 𝓘(ℝ, E) k η ∈ hodgeFiltrationForms E M (k + 1) p := by
  intro r s hrs hr
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add]
  have hdel : (ofComplexManifold E M).typeProjection r s ((ofComplexManifold E M).del η) = 0 := by
    cases r with
    | zero => exact (ofComplexManifold E M).typeProjection_zero_left_del_eq_zero s η
    | succ r' =>
      rw [typeProjection_del, hη r' s (by omega) (by omega), map_zero]
  have hbar :
      (ofComplexManifold E M).typeProjection r s ((ofComplexManifold E M).delBar η) = 0 := by
    cases s with
    | zero => exact (ofComplexManifold E M).typeProjection_zero_right_delBar_eq_zero r η
    | succ s' =>
      rw [typeProjection_delBar, hη r s' (by omega) hr, map_zero]
  rw [hdel, hbar, add_zero]

/-- The exterior derivative preserves the conjugate Hodge filtration:
`d (conj F^q A^k) ⊆ conj F^q A^{k + 1}`. -/
theorem mextDeriv_mem_conjHodgeFiltrationForms {k q : ℕ} {η : SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hη : η ∈ conjHodgeFiltrationForms E M k q) :
    mextDerivₗ 𝓘(ℝ, E) k η ∈ conjHodgeFiltrationForms E M (k + 1) q := by
  rw [← conj_mem_hodgeFiltrationForms_iff, ← SmoothForm.mextDerivₗ_mapCoeff]
  exact mextDeriv_mem_hodgeFiltrationForms ((conj_mem_hodgeFiltrationForms_iff η).mpr hη)

/-- For `α ∈ F^p A^{p + q}(M; ℂ)`, the `(p, q + 1)`-type projection of `d α` coincides with
`∂bar` of the `(p, q)`-type projection of `α`. -/
theorem typeProjection_mextDeriv_eq_delBar_of_mem_hodgeFiltrationForms {p q : ℕ}
    {α : SmoothForm 𝓘(ℝ, E) M ℂ (p + q)} (hα : α ∈ hodgeFiltrationForms E M (p + q) p) :
    (ofComplexManifold E M).typeProjection p (q + 1) (mextDerivₗ 𝓘(ℝ, E) (p + q) α) =
      (ofComplexManifold E M).delBar ((ofComplexManifold E M).typeProjection p q α) := by
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add, typeProjection_delBar]
  have hdel :
      (ofComplexManifold E M).typeProjection p (q + 1) ((ofComplexManifold E M).del α) = 0 := by
    cases p with
    | zero => exact (ofComplexManifold E M).typeProjection_zero_left_del_eq_zero (q + 1) α
    | succ p' =>
      rw [typeProjection_del, hα p' (q + 1) (by omega) (Nat.lt_succ_self p'), map_zero]
  rw [hdel, zero_add]

/-- If `α ∈ F^p A^{p + q}(M; ℂ)` satisfies `d α = φ` for a `(p, q + 1)`-form `φ`, then applying
`delBarType p q` to the `(p, q)`-component of `α` recovers `φ`. -/
theorem delBarType_typeProjection_eq_of_mextDeriv_eq {p q : ℕ}
    {α : SmoothForm 𝓘(ℝ, E) M ℂ (p + q)} (hα : α ∈ hodgeFiltrationForms E M (p + q) p)
    {φ : (ofComplexManifold E M).typeForms (F := ℂ) p (q + 1)}
    (hd : mextDerivₗ 𝓘(ℝ, E) (p + q) α = φ.1) :
    (ofComplexManifold E M).delBarType p q
        ⟨(ofComplexManifold E M).typeProjection p q α,
          ((ofComplexManifold E M).mem_typeForms p q _).mpr
            ((ofComplexManifold E M).isOfType_typeProjection rfl α)⟩ = φ := by
  apply Subtype.ext
  rw [coe_delBarType, ← typeProjection_mextDeriv_eq_delBar_of_mem_hodgeFiltrationForms hα, hd]
  exact (((ofComplexManifold E M).mem_typeForms p (q + 1) φ.1).mp φ.2).typeProjection_self

end FormFiltration

/-! ### 2. Hodge and conjugate Hodge filtrations on complex de Rham cohomology -/

section CohomologyFiltration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable (E M) in
/-- The `p`-th step `F^p H^k_dR(M; ℂ)` of the Hodge filtration on complex de Rham cohomology:
the complex subspace of classes represented by `d`-closed forms in `F^p A^k(M; ℂ)`. -/
def hodgeFiltrationCohomology (k p : ℕ) :
    Submodule ℂ (complexDeRhamCohomology 𝓘(ℝ, E) M k) :=
  ((hodgeFiltrationForms E M k p).comap (complexClosedForms 𝓘(ℝ, E) M k).subtype).map
    (complexDeRhamCohomology.mk 𝓘(ℝ, E) k)

variable (E M) in
/-- The `q`-th step `conj F^q H^k_dR(M; ℂ)` of the conjugate Hodge filtration on complex de Rham
cohomology: the complex subspace of classes represented by `d`-closed forms in
`conj F^q A^k(M; ℂ)`. -/
def conjHodgeFiltrationCohomology (k q : ℕ) :
    Submodule ℂ (complexDeRhamCohomology 𝓘(ℝ, E) M k) :=
  ((conjHodgeFiltrationForms E M k q).comap (complexClosedForms 𝓘(ℝ, E) M k).subtype).map
    (complexDeRhamCohomology.mk 𝓘(ℝ, E) k)

/-- Unfolding description of `hodgeFiltrationCohomology`. -/
theorem hodgeFiltrationCohomology_def (k p : ℕ) :
    hodgeFiltrationCohomology E M k p =
      ((hodgeFiltrationForms E M k p).comap (complexClosedForms 𝓘(ℝ, E) M k).subtype).map
        (complexDeRhamCohomology.mk 𝓘(ℝ, E) k) := by
  rfl

/-- Unfolding description of `conjHodgeFiltrationCohomology`. -/
theorem conjHodgeFiltrationCohomology_def (k q : ℕ) :
    conjHodgeFiltrationCohomology E M k q =
      ((conjHodgeFiltrationForms E M k q).comap (complexClosedForms 𝓘(ℝ, E) M k).subtype).map
        (complexDeRhamCohomology.mk 𝓘(ℝ, E) k) := by
  rfl

@[simp]
theorem mem_hodgeFiltrationCohomology_iff {k p : ℕ}
    {c : complexDeRhamCohomology 𝓘(ℝ, E) M k} :
    c ∈ hodgeFiltrationCohomology E M k p ↔
      ∃ φ : complexClosedForms 𝓘(ℝ, E) M k,
        φ.1 ∈ hodgeFiltrationForms E M k p ∧ complexDeRhamCohomology.mk 𝓘(ℝ, E) k φ = c := by
  simp [hodgeFiltrationCohomology_def]

@[simp]
theorem mem_conjHodgeFiltrationCohomology_iff {k q : ℕ}
    {c : complexDeRhamCohomology 𝓘(ℝ, E) M k} :
    c ∈ conjHodgeFiltrationCohomology E M k q ↔
      ∃ φ : complexClosedForms 𝓘(ℝ, E) M k,
        φ.1 ∈ conjHodgeFiltrationForms E M k q ∧ complexDeRhamCohomology.mk 𝓘(ℝ, E) k φ = c := by
  simp [conjHodgeFiltrationCohomology_def]

/-- The conjugate Hodge filtration on complex de Rham cohomology is the image of the Hodge
filtration under canonical complex de Rham conjugation. -/
theorem conjHodgeFiltrationCohomology_eq_map_conjugation (k q : ℕ) :
    conjHodgeFiltrationCohomology E M k q =
      (hodgeFiltrationCohomology E M k q).map
        (complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M k).toEquiv.toLinearMap := by
  apply le_antisymm
  · intro c hc
    obtain ⟨φ, hφ, rfl⟩ := mem_conjHodgeFiltrationCohomology_iff.mp hc
    let ψ := complexDeRhamCohomology.closedFormsConj 𝓘(ℝ, E) k φ
    have hψ : ψ.1 ∈ hodgeFiltrationForms E M k q := by
      rw [complexDeRhamCohomology.coe_closedFormsConj, conj_mem_hodgeFiltrationForms_iff]
      exact hφ
    refine ⟨complexDeRhamCohomology.mk 𝓘(ℝ, E) k ψ,
      mem_hodgeFiltrationCohomology_iff.mpr ⟨ψ, hψ, rfl⟩, ?_⟩
    change (complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M k).toEquiv
        (complexDeRhamCohomology.mk 𝓘(ℝ, E) k ψ) =
      complexDeRhamCohomology.mk 𝓘(ℝ, E) k φ
    rw [complexDeRhamCohomology.conjugation_toEquiv_mk]
    refine congrArg (complexDeRhamCohomology.mk 𝓘(ℝ, E) k) (Subtype.ext ?_)
    rw [complexDeRhamCohomology.coe_closedFormsConj, complexDeRhamCohomology.coe_closedFormsConj]
    exact mapCoeff_conjCLE_involutive φ.1
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := mem_hodgeFiltrationCohomology_iff.mp hc
    change (complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M k).toEquiv
        (complexDeRhamCohomology.mk 𝓘(ℝ, E) k φ) ∈
      conjHodgeFiltrationCohomology E M k q
    rw [complexDeRhamCohomology.conjugation_toEquiv_mk]
    refine mem_conjHodgeFiltrationCohomology_iff.mpr
      ⟨complexDeRhamCohomology.closedFormsConj 𝓘(ℝ, E) k φ, ?_, rfl⟩
    rw [complexDeRhamCohomology.coe_closedFormsConj, conj_mem_conjHodgeFiltrationForms_iff]
    exact hφ

/-- Conjugating the conjugate Hodge filtration on complex de Rham cohomology recovers the Hodge
filtration. -/
theorem hodgeFiltrationCohomology_eq_map_conjugation (k p : ℕ) :
    hodgeFiltrationCohomology E M k p =
      (conjHodgeFiltrationCohomology E M k p).map
        (complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M k).toEquiv.toLinearMap := by
  rw [conjHodgeFiltrationCohomology_eq_map_conjugation, Hodge.Conjugation.map_map_eq_self]

/-- The Hodge filtration on complex de Rham cohomology is decreasing. -/
theorem hodgeFiltrationCohomology_antitone (k : ℕ) :
    Antitone (hodgeFiltrationCohomology E M k) := by
  intro p₁ p₂ hp c hc
  obtain ⟨φ, hφ, rfl⟩ := mem_hodgeFiltrationCohomology_iff.mp hc
  exact mem_hodgeFiltrationCohomology_iff.mpr
    ⟨φ, hodgeFiltrationForms_antitone k hp hφ, rfl⟩

/-- The conjugate Hodge filtration on complex de Rham cohomology is decreasing. -/
theorem conjHodgeFiltrationCohomology_antitone (k : ℕ) :
    Antitone (conjHodgeFiltrationCohomology E M k) := by
  intro q₁ q₂ hq c hc
  obtain ⟨φ, hφ, rfl⟩ := mem_conjHodgeFiltrationCohomology_iff.mp hc
  exact mem_conjHodgeFiltrationCohomology_iff.mpr
    ⟨φ, conjHodgeFiltrationForms_antitone k hq hφ, rfl⟩

/-- At filtration degree `0`, the Hodge filtration on cohomology is the whole space. -/
@[simp]
theorem hodgeFiltrationCohomology_zero (k : ℕ) :
    hodgeFiltrationCohomology E M k 0 = ⊤ := by
  refine eq_top_iff.mpr fun c _ ↦ ?_
  obtain ⟨φ, rfl⟩ := complexDeRhamCohomology.mk_surjective 𝓘(ℝ, E) k c
  exact mem_hodgeFiltrationCohomology_iff.mpr ⟨φ, by simp, rfl⟩

/-- At filtration degree `0`, the conjugate Hodge filtration on cohomology is the whole space. -/
@[simp]
theorem conjHodgeFiltrationCohomology_zero (k : ℕ) :
    conjHodgeFiltrationCohomology E M k 0 = ⊤ := by
  refine eq_top_iff.mpr fun c _ ↦ ?_
  obtain ⟨φ, rfl⟩ := complexDeRhamCohomology.mk_surjective 𝓘(ℝ, E) k c
  exact mem_conjHodgeFiltrationCohomology_iff.mpr ⟨φ, by simp, rfl⟩

/-- Above the cohomological degree (`k < p`), the Hodge filtration on cohomology vanishes. -/
theorem hodgeFiltrationCohomology_of_lt {k p : ℕ} (h : k < p) :
    hodgeFiltrationCohomology E M k p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro c hc
  obtain ⟨φ, hφ, rfl⟩ := mem_hodgeFiltrationCohomology_iff.mp hc
  rw [hodgeFiltrationForms_of_lt h, Submodule.mem_bot] at hφ
  have hzero : φ = 0 := Subtype.ext hφ
  rw [hzero, map_zero]

/-- Above the cohomological degree (`k < q`), the conjugate Hodge filtration on cohomology
vanishes. -/
theorem conjHodgeFiltrationCohomology_of_lt {k q : ℕ} (h : k < q) :
    conjHodgeFiltrationCohomology E M k q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro c hc
  obtain ⟨φ, hφ, rfl⟩ := mem_conjHodgeFiltrationCohomology_iff.mp hc
  rw [conjHodgeFiltrationForms_of_lt h, Submodule.mem_bot] at hφ
  have hzero : φ = 0 := Subtype.ext hφ
  rw [hzero, map_zero]

/-- Every Bott–Chern `(p, q)`-cocycle represents a class in both `F^p H^{p + q}_dR(M; ℂ)` and
`conj F^q H^{p + q}_dR(M; ℂ)`. -/
theorem bottChern_closed_mem_hodgeFiltrationCohomology {p q : ℕ}
    (φ : BottChern.closedForms E M ℂ p q) :
    complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) (BottChern.toComplexClosedForms p q φ) ∈
        hodgeFiltrationCohomology E M (p + q) p ∧
      complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + q) (BottChern.toComplexClosedForms p q φ) ∈
        conjHodgeFiltrationCohomology E M (p + q) q :=
  ⟨mem_hodgeFiltrationCohomology_iff.mpr
      ⟨BottChern.toComplexClosedForms p q φ, by
        rw [BottChern.coe_toComplexClosedForms]
        exact typeForms_le_hodgeFiltrationForms p q φ.1.2, rfl⟩,
    mem_conjHodgeFiltrationCohomology_iff.mpr
      ⟨BottChern.toComplexClosedForms p q φ, by
        rw [BottChern.coe_toComplexClosedForms]
        exact typeForms_le_conjHodgeFiltrationForms p q φ.1.2, rfl⟩⟩

end CohomologyFiltration

/-! ### 3. Strictness of the Hodge filtration (`E_1`-degeneration) -/

section Strictness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

variable (E M) in
/-- Strictness of the exterior derivative with respect to the Hodge filtration (equivalent to
`E_1`-degeneration of the Frölicher spectral sequence on compact manifolds): every `d`-exact
form in `F^p A^{k + 1}(M; ℂ)` is the exterior derivative of a form in `F^p A^k(M; ℂ)`. -/
def IsHodgeFiltrationStrict : Prop :=
  ∀ (k p : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)),
    φ ∈ hodgeFiltrationForms E M (k + 1) p →
    φ ∈ complexExactForms 𝓘(ℝ, E) M (k + 1) →
    ∃ α ∈ hodgeFiltrationForms E M k p, complexMextDerivₗ 𝓘(ℝ, E) k α = φ

@[simp]
theorem isHodgeFiltrationStrict_iff :
    IsHodgeFiltrationStrict E M ↔
      ∀ (k p : ℕ) (φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)),
        φ ∈ hodgeFiltrationForms E M (k + 1) p →
        φ ∈ complexExactForms 𝓘(ℝ, E) M (k + 1) →
        ∃ α ∈ hodgeFiltrationForms E M k p, complexMextDerivₗ 𝓘(ℝ, E) k α = φ :=
  Iff.rfl

/-- Strictness of the Hodge filtration automatically implies strictness of the conjugate Hodge
filtration by coefficient conjugation. -/
theorem IsHodgeFiltrationStrict.conj_exact (hstrict : IsHodgeFiltrationStrict E M) {k q : ℕ}
    {φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1)} (hφ : φ ∈ conjHodgeFiltrationForms E M (k + 1) q)
    (hex : φ ∈ complexExactForms 𝓘(ℝ, E) M (k + 1)) :
    ∃ β ∈ conjHodgeFiltrationForms E M k q, complexMextDerivₗ 𝓘(ℝ, E) k β = φ := by
  rw [complexExactForms_succ, LinearMap.mem_range] at hex
  obtain ⟨η, rfl⟩ := hex
  have hconj_mem : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (complexMextDerivₗ 𝓘(ℝ, E) k η) ∈ hodgeFiltrationForms E M (k + 1) q :=
    (conj_mem_hodgeFiltrationForms_iff _).mpr hφ
  have hconj_ex : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (complexMextDerivₗ 𝓘(ℝ, E) k η) ∈ complexExactForms 𝓘(ℝ, E) M (k + 1) := by
    rw [complexExactForms_succ, LinearMap.mem_range]
    refine ⟨SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) η, ?_⟩
    rw [complexMextDerivₗ_apply, complexMextDerivₗ_apply]
    exact SmoothForm.mextDerivₗ_mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) η
  obtain ⟨α, hα, hdα⟩ := hstrict k q _ hconj_mem hconj_ex
  refine ⟨SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) α,
    (conj_mem_conjHodgeFiltrationForms_iff α).mpr hα, ?_⟩
  rw [complexMextDerivₗ_apply, SmoothForm.mextDerivₗ_mapCoeff, ← complexMextDerivₗ_apply, hdα,
    mapCoeff_conjCLE_involutive]

end Strictness

/-! ### 4. Deligne–Griffiths–Morgan–Sullivan cohomological $\partial\bar{\partial}$-criterion -/

section DGMSCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem cast_mem_complexExactForms {a b : ℕ} (hab : a = b)
    {η : SmoothForm 𝓘(ℝ, E) M ℂ a} (hη : η ∈ complexExactForms 𝓘(ℝ, E) M a) :
    LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hab η ∈
      complexExactForms 𝓘(ℝ, E) M b := by
  subst hab
  exact hη

private theorem exists_mextDeriv_eq_of_mem_complexExactForms {m k : ℕ} (hk : m + 1 = k)
    {η : SmoothForm 𝓘(ℝ, E) M ℂ k} (hη : η ∈ complexExactForms 𝓘(ℝ, E) M k) :
    ∃ γ : SmoothForm 𝓘(ℝ, E) M ℂ m,
      LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hk
        (mextDerivₗ 𝓘(ℝ, E) m γ) = η := by
  subst hk
  rw [complexExactForms_succ, LinearMap.mem_range] at hη
  obtain ⟨γ, rfl⟩ := hη
  exact ⟨γ, by rw [complexMextDerivₗ_apply]; rfl⟩

private theorem closedForms_inf_complexExactForms_eq_of_strict_of_isCompl
    (hstrict : IsHodgeFiltrationStrict E M)
    (hopp : ∀ (k p : ℕ), p ≤ k + 1 →
      IsCompl (hodgeFiltrationCohomology E M k p)
        (conjHodgeFiltrationCohomology E M k (k + 1 - p)))
    (p q : ℕ) :
    BottChern.closedForms E M ℂ p q ⊓
        (complexExactForms 𝓘(ℝ, E) M (p + q)).comap
          ((ofComplexManifold E M).typeForms (F := ℂ) p q).subtype =
      BottChern.exactForms E M ℂ p q := by
  refine le_antisymm ?_
    (le_inf (BottChern.exactForms_le_closedForms p q)
      fun _ h ↦ BottChern.exactForms_toComplexExactForms p q h)
  intro φ hφ
  rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype] at hφ
  rcases hφ with ⟨_, hex⟩
  cases p with
  | zero =>
    cases q with
    | zero =>
      rw [complexExactForms_zero, Submodule.mem_bot] at hex
      have hzero : φ = 0 := Subtype.ext hex
      rw [hzero]
      exact zero_mem _
    | succ q' =>
      have hconj_mem : φ.1 ∈ conjHodgeFiltrationForms E M (0 + q' + 1) (q' + 1) :=
        typeForms_le_conjHodgeFiltrationForms 0 (q' + 1) φ.2
      obtain ⟨β, hβ, hdβ⟩ := hstrict.conj_exact hconj_mem hex
      rw [conjHodgeFiltrationForms_of_lt (by omega : 0 + q' < q' + 1), Submodule.mem_bot] at hβ
      rw [hβ, map_zero] at hdβ
      have hzero : φ = 0 := Subtype.ext hdβ.symm
      rw [hzero]
      exact zero_mem _
  | succ p' =>
    cases q with
    | zero =>
      have hfil_mem : φ.1 ∈ hodgeFiltrationForms E M (p' + 1) (p' + 1) :=
        typeForms_le_hodgeFiltrationForms (p' + 1) 0 φ.2
      obtain ⟨α, hα, hdα⟩ := hstrict p' (p' + 1) φ.1 hfil_mem hex
      rw [hodgeFiltrationForms_of_lt (Nat.lt_succ_self p'), Submodule.mem_bot] at hα
      rw [hα, map_zero] at hdα
      have hzero : φ = 0 := Subtype.ext hdα.symm
      rw [hzero]
      exact zero_mem _
    | succ q' =>
      set k₁ := p' + 1 + q'
      have hfil_mem : φ.1 ∈ hodgeFiltrationForms E M (k₁ + 1) (p' + 1) :=
        typeForms_le_hodgeFiltrationForms (p' + 1) (q' + 1) φ.2
      have hconj_mem : φ.1 ∈ conjHodgeFiltrationForms E M (k₁ + 1) (q' + 1) :=
        typeForms_le_conjHodgeFiltrationForms (p' + 1) (q' + 1) φ.2
      obtain ⟨α, hα, hdα⟩ := hstrict k₁ (p' + 1) φ.1 hfil_mem hex
      obtain ⟨β, hβ, hdβ⟩ := hstrict.conj_exact hconj_mem hex
      have hd_sub : mextDerivₗ 𝓘(ℝ, E) k₁ (α - β) = 0 := by
        rw [map_sub, ← complexMextDerivₗ_apply, ← complexMextDerivₗ_apply, hdα, hdβ, sub_self]
      let diffCl : complexClosedForms 𝓘(ℝ, E) M k₁ :=
        ⟨α - β, (mem_complexClosedForms 𝓘(ℝ, E) _).mpr hd_sub⟩
      have hcodisj := (hopp k₁ (p' + 1) (by omega)).codisjoint.eq_top
      rw [show k₁ + 1 - (p' + 1) = q' + 1 by omega] at hcodisj
      have hmem_sup : complexDeRhamCohomology.mk 𝓘(ℝ, E) k₁ diffCl ∈
          hodgeFiltrationCohomology E M k₁ (p' + 1) ⊔
            conjHodgeFiltrationCohomology E M k₁ (q' + 1) :=
        hcodisj ▸ Submodule.mem_top
      obtain ⟨c₁, hc₁, c₂, hc₂, hc_eq⟩ := Submodule.mem_sup.mp hmem_sup
      obtain ⟨α₀, hα₀, rfl⟩ := mem_hodgeFiltrationCohomology_iff.mp hc₁
      obtain ⟨β₀, hβ₀, rfl⟩ := mem_conjHodgeFiltrationCohomology_iff.mp hc₂
      set α' := α - α₀.1
      set β' := β + β₀.1
      have hα' : α' ∈ hodgeFiltrationForms E M k₁ (p' + 1) := sub_mem hα hα₀
      have hβ' : β' ∈ conjHodgeFiltrationForms E M k₁ (q' + 1) := add_mem hβ hβ₀
      have hdα' : mextDerivₗ 𝓘(ℝ, E) k₁ α' = φ.1 := by
        rw [map_sub, ← complexMextDerivₗ_apply, hdα,
          (mem_complexClosedForms 𝓘(ℝ, E) _).mp α₀.2, sub_zero]
      have hsub_exact : α' - β' ∈ complexExactForms 𝓘(ℝ, E) M k₁ := by
        have hmk_zero :
            complexDeRhamCohomology.mk 𝓘(ℝ, E) k₁ (diffCl - α₀ - β₀) = 0 := by
          rw [map_sub, map_sub, ← hc_eq]
          abel
        have hmem := (complexDeRhamCohomology.mk_eq_zero_iff 𝓘(ℝ, E) k₁ _).mp hmk_zero
        have heq : (diffCl - α₀ - β₀).1 = α' - β' := by
          simp only [diffCl, α', β', Submodule.coe_sub]
          abel
        rwa [heq] at hmem
      have hk : p' + q' + 1 = k₁ := by omega
      obtain ⟨γ, hγ⟩ := exists_mextDeriv_eq_of_mem_complexExactForms hk hsub_exact
      have hproj_β' : (ofComplexManifold E M).typeProjection (p' + 1) q' β' = 0 :=
        hβ' (p' + 1) q' rfl (Nat.lt_succ_self q')
      have hproj_α' :
          (ofComplexManifold E M).typeProjection (p' + 1) q' α' =
            LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hk
              ((ofComplexManifold E M).del ((ofComplexManifold E M).typeProjection p' q' γ) +
                (ofComplexManifold E M).typeProjection (p' + 1) q'
                  ((ofComplexManifold E M).delBar γ)) := by
        have hproj := congrArg ((ofComplexManifold E M).typeProjection (p' + 1) q') hγ.symm
        rw [map_sub, hproj_β', sub_zero, typeProjection_cast,
          mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add, typeProjection_del] at hproj
        exact hproj
      have hbar_kill :
          (ofComplexManifold E M).delBar
              ((ofComplexManifold E M).typeProjection (p' + 1) q'
                ((ofComplexManifold E M).delBar γ)) = 0 := by
        cases q' with
        | zero =>
          rw [(ofComplexManifold E M).typeProjection_zero_right_delBar_eq_zero (p' + 1) γ,
            map_zero]
        | succ q'' =>
          rw [typeProjection_delBar, delBar_delBar_ofComplexManifold]
      have hdelBar_eq :
          φ.1 =
            LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n)
              (by omega : p' + q' + 1 + 1 = p' + 1 + (q' + 1))
              ((ofComplexManifold E M).delBar
                ((ofComplexManifold E M).del
                  ((ofComplexManifold E M).typeProjection p' q' γ))) := by
        have h1 :
            (ofComplexManifold E M).delBar
                ((ofComplexManifold E M).typeProjection (p' + 1) q' α') = φ.1 := by
          rw [← typeProjection_mextDeriv_eq_delBar_of_mem_hodgeFiltrationForms hα', hdα']
          exact (((ofComplexManifold E M).mem_typeForms (p' + 1) (q' + 1) φ.1).mp
            φ.2).typeProjection_self
        rw [← h1, hproj_α', delBar_cast, map_add, hbar_kill, add_zero]
      let ψ : (ofComplexManifold E M).typeForms (F := ℂ) p' q' :=
        -⟨(ofComplexManifold E M).typeProjection p' q' γ,
          ((ofComplexManifold E M).mem_typeForms p' q' _).mpr
            ((ofComplexManifold E M).isOfType_typeProjection rfl γ)⟩
      rw [BottChern.mem_exactForms_succ_succ]
      refine ⟨ψ, Subtype.ext ?_⟩
      rw [coe_delDelBarType_eq_neg_delBar_del]
      change -LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n)
          (by omega : p' + q' + 1 + 1 = p' + 1 + (q' + 1))
          ((ofComplexManifold E M).delBar
            ((ofComplexManifold E M).del (-((ofComplexManifold E M).typeProjection p' q' γ)))) =
        φ.1
      rw [map_neg, map_neg, map_neg, _root_.neg_neg, hdelBar_eq]

/-- **Deligne–Griffiths–Morgan–Sullivan cohomological $\partial\bar{\partial}$-criterion**:
if the Hodge filtration on smooth complex forms is strict (`IsHodgeFiltrationStrict E M`) and
in every degree `k` and filtration index `p ≤ k + 1` the filtrations
`F^p H^k_dR(M; ℂ)` and `conj F^{k + 1 - p} H^k_dR(M; ℂ)` are complementary, then `M` satisfies
the global $\partial\bar{\partial}$-lemma (`TauCeti.IsDdbarManifold E M`). -/
theorem isDdbarManifold_of_strict_of_isCompl
    (hstrict : IsHodgeFiltrationStrict E M)
    (hopp : ∀ (k p : ℕ), p ≤ k + 1 →
      IsCompl (hodgeFiltrationCohomology E M k p)
        (conjHodgeFiltrationCohomology E M k (k + 1 - p))) :
    TauCeti.IsDdbarManifold E M where
  closedForms_inf_complexExactForms_eq :=
    closedForms_inf_complexExactForms_eq_of_strict_of_isCompl hstrict hopp
  closedForms_inf_delExactForms_eq p q := by
    refine le_antisymm ?_
      (le_inf (BottChern.exactForms_le_closedForms p q)
        (BottChern.exactForms_le_delExactForms p q))
    intro φ hφ
    rw [Submodule.mem_inf] at hφ
    rcases hφ with ⟨hbc, hdel⟩
    cases p with
    | zero =>
      rw [Aeppli.delExactForms_zero, Submodule.mem_bot] at hdel
      rw [hdel]
      exact zero_mem _
    | succ p' =>
      rw [Aeppli.mem_delExactForms_succ] at hdel
      obtain ⟨u, rfl⟩ := hdel
      have hdeg : p' + (q + 1) = p' + 1 + q := by omega
      let φCl : complexClosedForms 𝓘(ℝ, E) M (p' + 1 + q) :=
        BottChern.toComplexClosedForms (p' + 1) q ⟨_, hbc⟩
      have hex_du :
          LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hdeg
              (mextDerivₗ 𝓘(ℝ, E) (p' + q) u.1) ∈
            complexExactForms 𝓘(ℝ, E) M (p' + 1 + q) :=
        cast_mem_complexExactForms hdeg (by
          change mextDerivₗ 𝓘(ℝ, E) (p' + q) u.1 ∈ complexExactForms 𝓘(ℝ, E) M (p' + q + 1)
          rw [complexExactForms_succ]
          exact ⟨u.1, complexMextDerivₗ_apply 𝓘(ℝ, E) (p' + q) u.1⟩)
      let duCl : complexClosedForms 𝓘(ℝ, E) M (p' + 1 + q) :=
        ⟨_, complexExactForms_le_complexClosedForms 𝓘(ℝ, E) (p' + 1 + q) hex_du⟩
      have hmk_eq :
          complexDeRhamCohomology.mk 𝓘(ℝ, E) (p' + 1 + q) φCl =
            complexDeRhamCohomology.mk 𝓘(ℝ, E) (p' + 1 + q) (φCl - duCl) := by
        rw [map_sub, (complexDeRhamCohomology.mk_eq_zero_iff 𝓘(ℝ, E) _ duCl).mpr hex_du, sub_zero]
      have hsub_val :
          (φCl - duCl).1 =
            -LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hdeg
              ((ofComplexManifold E M).delBar u.1) := by
        rw [Submodule.coe_sub, BottChern.coe_toComplexClosedForms, coe_delType]
        change LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hdeg
            ((ofComplexManifold E M).del u.1) -
            LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hdeg
              (mextDerivₗ 𝓘(ℝ, E) (p' + q) u.1) = _
        rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, map_add, sub_add_cancel_left]
      have hmem_F :
          complexDeRhamCohomology.mk 𝓘(ℝ, E) (p' + 1 + q) φCl ∈
            hodgeFiltrationCohomology E M (p' + 1 + q) (p' + 1) :=
        (bottChern_closed_mem_hodgeFiltrationCohomology ⟨_, hbc⟩).1
      have hmem_conjF :
          complexDeRhamCohomology.mk 𝓘(ℝ, E) (p' + 1 + q) φCl ∈
            conjHodgeFiltrationCohomology E M (p' + 1 + q) (q + 1) := by
        rw [hmk_eq]
        refine mem_conjHodgeFiltrationCohomology_iff.mpr ⟨φCl - duCl, ?_, rfl⟩
        rw [hsub_val]
        refine neg_mem ?_
        have hbar_mem :
            (ofComplexManifold E M).delBar u.1 ∈
              (ofComplexManifold E M).typeForms (F := ℂ) p' (q + 1) :=
          ((ofComplexManifold E M).mem_typeForms p' (q + 1) _).mpr
            ((((ofComplexManifold E M).mem_typeForms p' q u.1).mp u.2).delBar)
        exact cast_mem_conjHodgeFiltrationForms_of_mem_typeForms hdeg hbar_mem
      have hdisj := (hopp (p' + 1 + q) (p' + 1) (by omega)).disjoint
      rw [show p' + 1 + q + 1 - (p' + 1) = q + 1 by omega] at hdisj
      have hmk0 : complexDeRhamCohomology.mk 𝓘(ℝ, E) (p' + 1 + q) φCl = 0 :=
        Submodule.disjoint_def.mp hdisj _ hmem_F hmem_conjF
      have hex_φ :
          ((ofComplexManifold E M).delType p' q u).1 ∈
            complexExactForms 𝓘(ℝ, E) M (p' + 1 + q) := by
        have h := (complexDeRhamCohomology.mk_eq_zero_iff 𝓘(ℝ, E) (p' + 1 + q) φCl).mp hmk0
        rwa [BottChern.coe_toComplexClosedForms] at h
      rw [← closedForms_inf_complexExactForms_eq_of_strict_of_isCompl hstrict hopp (p' + 1) q]
      exact ⟨hbc, hex_φ⟩
  closedForms_inf_delBarExactForms_eq p q := by
    refine le_antisymm ?_
      (le_inf (BottChern.exactForms_le_closedForms p q)
        (BottChern.exactForms_le_delBarExactForms p q))
    intro φ hφ
    rw [Submodule.mem_inf] at hφ
    rcases hφ with ⟨hbc, hbar⟩
    cases q with
    | zero =>
      rw [Aeppli.delBarExactForms_zero, Submodule.mem_bot] at hbar
      rw [hbar]
      exact zero_mem _
    | succ q' =>
      rw [Aeppli.mem_delBarExactForms_succ] at hbar
      obtain ⟨v, rfl⟩ := hbar
      let φCl : complexClosedForms 𝓘(ℝ, E) M (p + (q' + 1)) :=
        BottChern.toComplexClosedForms p (q' + 1) ⟨_, hbc⟩
      have hex_dv :
          mextDerivₗ 𝓘(ℝ, E) (p + q') v.1 ∈ complexExactForms 𝓘(ℝ, E) M (p + (q' + 1)) := by
        change mextDerivₗ 𝓘(ℝ, E) (p + q') v.1 ∈ complexExactForms 𝓘(ℝ, E) M (p + q' + 1)
        rw [complexExactForms_succ]
        exact ⟨v.1, complexMextDerivₗ_apply 𝓘(ℝ, E) (p + q') v.1⟩
      let dvCl : complexClosedForms 𝓘(ℝ, E) M (p + (q' + 1)) :=
        ⟨_, complexExactForms_le_complexClosedForms 𝓘(ℝ, E) (p + (q' + 1)) hex_dv⟩
      have hmk_eq :
          complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + (q' + 1)) φCl =
            complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + (q' + 1)) (φCl - dvCl) := by
        rw [map_sub, (complexDeRhamCohomology.mk_eq_zero_iff 𝓘(ℝ, E) _ dvCl).mpr hex_dv, sub_zero]
      have hsub_val : (φCl - dvCl).1 = -(ofComplexManifold E M).del v.1 := by
        rw [Submodule.coe_sub, BottChern.coe_toComplexClosedForms, coe_delBarType]
        change (ofComplexManifold E M).delBar v.1 - mextDerivₗ 𝓘(ℝ, E) (p + q') v.1 = _
        rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold, sub_add_cancel_right]
      have hmem_conjF :
          complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + (q' + 1)) φCl ∈
            conjHodgeFiltrationCohomology E M (p + (q' + 1)) (q' + 1) :=
        (bottChern_closed_mem_hodgeFiltrationCohomology ⟨_, hbc⟩).2
      have hmem_F :
          complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + (q' + 1)) φCl ∈
            hodgeFiltrationCohomology E M (p + (q' + 1)) (p + 1) := by
        rw [hmk_eq]
        refine mem_hodgeFiltrationCohomology_iff.mpr ⟨φCl - dvCl, ?_, rfl⟩
        rw [hsub_val]
        refine neg_mem ?_
        have hdel_type :
            ((ofComplexManifold E M).del v.1).IsOfType (ofComplexManifold E M) (p + 1) q' :=
          (((ofComplexManifold E M).mem_typeForms p q' v.1).mp v.2).del
        intro r s _ hr
        exact hdel_type.typeProjection_of_ne (by grind)
      have hdisj := (hopp (p + (q' + 1)) (p + 1) (by omega)).disjoint
      rw [show p + (q' + 1) + 1 - (p + 1) = q' + 1 by omega] at hdisj
      have hmk0 : complexDeRhamCohomology.mk 𝓘(ℝ, E) (p + (q' + 1)) φCl = 0 :=
        Submodule.disjoint_def.mp hdisj _ hmem_F hmem_conjF
      have hex_φ :
          ((ofComplexManifold E M).delBarType p q' v).1 ∈
            complexExactForms 𝓘(ℝ, E) M (p + (q' + 1)) := by
        have h := (complexDeRhamCohomology.mk_eq_zero_iff 𝓘(ℝ, E) (p + (q' + 1)) φCl).mp hmk0
        rwa [BottChern.coe_toComplexClosedForms] at h
      rw [← closedForms_inf_complexExactForms_eq_of_strict_of_isCompl hstrict hopp p (q' + 1)]
      exact ⟨hbc, hex_φ⟩

end DGMSCriterion

/-! ### 5. Conjugation symmetry, threefold specialization, and witnesses -/

section CorollariesAndWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem isCompl_map_semilinearEquiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : W ≃ₛₗ[starRingEnd ℂ] W) {A B : Submodule ℂ W} (h : IsCompl A B) :
    IsCompl (A.map e.toLinearMap) (B.map e.toLinearMap) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have heq : a = b := e.injective hab.symm
    rw [heq] at ha ⊢
    rw [Submodule.disjoint_def.mp h.disjoint b ha hb, map_zero]
  · have hx : e.symm x ∈ A ⊔ B := h.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    have hsum : e a + e b = x := by rw [← map_add, hab, e.apply_symm_apply]
    rw [← hsum]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem ha) (Submodule.mem_map_of_mem hb)

/-- Conjugation symmetry of opposing filtrations: if `F^p H^k` and `conj F^q H^k` are
complementary, then `F^q H^k` and `conj F^p H^k` are also complementary. -/
theorem isCompl_hodgeFiltrationCohomology_symm {k p q : ℕ}
    (h : IsCompl (hodgeFiltrationCohomology E M k p)
      (conjHodgeFiltrationCohomology E M k q)) :
    IsCompl (hodgeFiltrationCohomology E M k q)
      (conjHodgeFiltrationCohomology E M k p) := by
  have hmap :=
    isCompl_map_semilinearEquiv (complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M k).toEquiv h
  rw [← conjHodgeFiltrationCohomology_eq_map_conjugation,
    ← hodgeFiltrationCohomology_eq_map_conjugation] at hmap
  exact hmap.symm

/-- At filtration index `p = 0`, `F^0 H^k = ⊤` and `conj F^{k + 1} H^k = ⊥` are trivially
complementary. -/
theorem isCompl_hodgeFiltrationCohomology_zero (k : ℕ) :
    IsCompl (hodgeFiltrationCohomology E M k 0)
      (conjHodgeFiltrationCohomology E M k (k + 1)) := by
  rw [hodgeFiltrationCohomology_zero,
    conjHodgeFiltrationCohomology_of_lt (Nat.lt_succ_self k)]
  exact isCompl_top_bot

/-- At filtration index `p = k + 1`, `F^{k + 1} H^k = ⊥` and `conj F^0 H^k = ⊤` are trivially
complementary. -/
theorem isCompl_hodgeFiltrationCohomology_succ (k : ℕ) :
    IsCompl (hodgeFiltrationCohomology E M k (k + 1))
      (conjHodgeFiltrationCohomology E M k 0) := by
  rw [hodgeFiltrationCohomology_of_lt (Nat.lt_succ_self k),
    conjHodgeFiltrationCohomology_zero]
  exact isCompl_bot_top

/-- Threefold specialization of the DGMS criterion: in degree `3`, checking complementarity at
`(3, 1)` and `(2, 2)` suffices because `(1, 3)` follows by conjugation symmetry and `(0, 4)`,
`(4, 0)` hold automatically. -/
theorem isDdbarManifold_of_strict_of_threefold
    (hstrict : IsHodgeFiltrationStrict E M)
    (hne3 : ∀ k : ℕ, k ≠ 3 → ∀ p : ℕ, p ≤ k + 1 →
      IsCompl (hodgeFiltrationCohomology E M k p)
        (conjHodgeFiltrationCohomology E M k (k + 1 - p)))
    (h33 : IsCompl (hodgeFiltrationCohomology E M 3 3)
      (conjHodgeFiltrationCohomology E M 3 1))
    (h32 : IsCompl (hodgeFiltrationCohomology E M 3 2)
      (conjHodgeFiltrationCohomology E M 3 2)) :
    TauCeti.IsDdbarManifold E M := by
  refine isDdbarManifold_of_strict_of_isCompl hstrict fun k p hp ↦ ?_
  by_cases hk : k = 3
  · subst hk
    match p with
    | 0 => exact isCompl_hodgeFiltrationCohomology_zero 3
    | 1 => exact isCompl_hodgeFiltrationCohomology_symm h33
    | 2 => exact h32
    | 3 => exact h33
    | 4 => exact isCompl_hodgeFiltrationCohomology_succ 3
    | n + 5 => omega
  · exact hne3 k hk p hp

private theorem smoothForm_eq_zero_of_subsingleton [Subsingleton E] {k : ℕ} (hk : 0 < k)
    (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) : φ = 0 := by
  ext x v
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  exact (φ.1 x).map_coord_zero 0 (@Subsingleton.elim E _ (v 0) 0)

/-- Every `0`-dimensional complex manifold (modelled on a `Subsingleton` space `E`) has a strict
Hodge filtration. -/
theorem isHodgeFiltrationStrict_of_subsingleton [Subsingleton E] :
    IsHodgeFiltrationStrict E M := by
  intro k p φ _ _
  refine ⟨0, zero_mem _, ?_⟩
  rw [map_zero, smoothForm_eq_zero_of_subsingleton (Nat.succ_pos k) φ]

/-- On every `0`-dimensional complex manifold (modelled on a `Subsingleton` space `E`), the
Hodge and conjugate Hodge filtrations on complex de Rham cohomology are complementary in every
degree and filtration index. -/
theorem isCompl_hodgeFiltrationCohomology_of_subsingleton [Subsingleton E] (k p : ℕ)
    (hp : p ≤ k + 1) :
    IsCompl (hodgeFiltrationCohomology E M k p)
      (conjHodgeFiltrationCohomology E M k (k + 1 - p)) := by
  cases k with
  | zero =>
    match p with
    | 0 => exact isCompl_hodgeFiltrationCohomology_zero 0
    | 1 => exact isCompl_hodgeFiltrationCohomology_succ 0
    | n + 2 => omega
  | succ m =>
    have hsub : Subsingleton (complexDeRhamCohomology 𝓘(ℝ, E) M (m + 1)) := by
      refine ⟨fun c₁ c₂ ↦ ?_⟩
      obtain ⟨φ₁, rfl⟩ := complexDeRhamCohomology.mk_surjective 𝓘(ℝ, E) (m + 1) c₁
      obtain ⟨φ₂, rfl⟩ := complexDeRhamCohomology.mk_surjective 𝓘(ℝ, E) (m + 1) c₂
      congr 1
      apply Subtype.ext
      rw [smoothForm_eq_zero_of_subsingleton (Nat.succ_pos m) φ₁.1,
        smoothForm_eq_zero_of_subsingleton (Nat.succ_pos m) φ₂.1]
    refine ⟨Submodule.disjoint_def.mpr fun x _ _ ↦ Subsingleton.elim x 0,
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    rw [Subsingleton.elim x 0]
    exact zero_mem _

/-- Concrete `[Nontrivial]` compact positive witness: on `Bool` modelled on `Fin 0 → ℂ`, both
hypotheses of the DGMS criterion hold directly and yield `TauCeti.IsDdbarManifold`. -/
theorem dgms_criterion_witness_bool :
    ∃ (_ : ChartedSpace (Fin 0 → ℂ) Bool) (_ : IsManifold 𝓘(ℂ, Fin 0 → ℂ) ∞ Bool),
      IsHodgeFiltrationStrict (Fin 0 → ℂ) Bool ∧
        (∀ (k p : ℕ), p ≤ k + 1 →
          IsCompl (hodgeFiltrationCohomology (Fin 0 → ℂ) Bool k p)
            (conjHodgeFiltrationCohomology (Fin 0 → ℂ) Bool k (k + 1 - p))) ∧
        TauCeti.IsDdbarManifold (Fin 0 → ℂ) Bool := by
  let hchart : ChartedSpace (Fin 0 → ℂ) Bool := ChartedSpace.ofDiscreteTopology
  have hman : IsManifold 𝓘(ℂ, Fin 0 → ℂ) ∞ Bool := IsManifold.of_discreteTopology ∞
  have hstrict : IsHodgeFiltrationStrict (Fin 0 → ℂ) Bool :=
    isHodgeFiltrationStrict_of_subsingleton
  have hopp : ∀ (k p : ℕ), p ≤ k + 1 →
      IsCompl (hodgeFiltrationCohomology (Fin 0 → ℂ) Bool k p)
        (conjHodgeFiltrationCohomology (Fin 0 → ℂ) Bool k (k + 1 - p)) :=
    isCompl_hodgeFiltrationCohomology_of_subsingleton
  exact ⟨hchart, hman, hstrict, hopp, isDdbarManifold_of_strict_of_isCompl hstrict hopp⟩

/-- Concrete `[Nontrivial]` negative witness: `ℂ` does not jointly satisfy the strictness and
opposing-filtration hypotheses of the DGMS criterion. -/
theorem not_dgms_criterion_complex :
    ¬ (IsHodgeFiltrationStrict ℂ ℂ ∧
      ∀ (k p : ℕ), p ≤ k + 1 →
        IsCompl (hodgeFiltrationCohomology ℂ ℂ k p)
          (conjHodgeFiltrationCohomology ℂ ℂ k (k + 1 - p))) :=
  fun ⟨hstrict, hopp⟩ ↦
    TauCeti.not_isDdbarManifold_complex (isDdbarManifold_of_strict_of_isCompl hstrict hopp)

end CorollariesAndWitnesses

end ComplexManifold
