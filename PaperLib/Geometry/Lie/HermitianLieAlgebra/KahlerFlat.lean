module

public import PaperLib.Geometry.Lie.HermitianLieAlgebra.Basic
public import PaperLib.Geometry.Lie.HermitianLieAlgebra.FlatMetric

/-!
# Structure of Kähler Flat Metric Lie Algebras

Characterization of finite-dimensional real Kähler flat metric Lie algebras via the
Barberis--Dotti--Fino normal forms:

1. **Orthogonal Kähler flat normal form**
   (`PaperLib.LieAlgebra.IsOrthogonalKahlerFlatNormalForm`):
   orthogonal decomposition $L = \mathfrak{h} \oplus^\perp \mathfrak{z}(L) \oplus^\perp [L, L]$
   with $\mathfrak{h}$ and $[L, L]$ abelian, $J([L, L]) = [L, L]$ admitting an orthonormal basis
   $(\varepsilon_0, \varepsilon_1, \dots, \varepsilon_{2p-1})$ with
   $\varepsilon_{2i+1} = J\varepsilon_{2i}$ on which $\mathfrak{h}$ acts by simultaneous
   $2 \times 2$ rotations with injective weight map $f : \mathfrak{h} \to \mathbb{R}^p$ having
   all components nonzero, and $\mathrm{proj}_{\mathfrak{z}(L)} \circ J$ mapping the orthogonal
   complement $\mathfrak{h}_1 = (\mathfrak{h} \cap J\mathfrak{h})^\perp \cap \mathfrak{h}$
   linearly isomorphically onto
   $\mathfrak{z}_1 = (\mathfrak{z}(L) \cap J\mathfrak{z}(L))^\perp \cap \mathfrak{z}(L)$.
2. **Non-orthogonal $J$-isometric complement normal form**
   (`PaperLib.LieAlgebra.IsNonorthogonalKahlerFlatNormalForm`): decomposition
   $L = (\tilde{\mathfrak{h}} \oplus \mathfrak{z}(L)) \oplus^\perp [L, L]$ with the same
   $J$-compatible $2 \times 2$ rotation action on $[L, L]$ and $J$ itself restricting to a
   linear isometric equivalence $\tilde{\mathfrak{h}}_1 \simeq_{\mathrm{li}} \mathfrak{z}_1$.
3. **Three-way equivalence** (`PaperLib.LieAlgebra.isKahler_and_isFlat_tfae`,
   `PaperLib.LieAlgebra.isKahler_and_isFlat_iff_orthogonal_bdf`,
   `PaperLib.LieAlgebra.isKahler_and_isFlat_iff_nonorthogonal_bdf`): for any Hermitian structure
   $J$ on a finite-dimensional real metric Lie algebra $L$, being Kähler and flat is equivalent to
   both normal forms.

## Main declarations

* `PaperLib.LieAlgebra.IsOrthogonalKahlerFlatNormalForm`,
  `PaperLib.LieAlgebra.isOrthogonalKahlerFlatNormalForm_def`,
  `PaperLib.LieAlgebra.isOrthogonalKahlerFlatNormalForm_iff`.
* `PaperLib.LieAlgebra.IsNonorthogonalKahlerFlatNormalForm`,
  `PaperLib.LieAlgebra.isNonorthogonalKahlerFlatNormalForm_def`,
  `PaperLib.LieAlgebra.isNonorthogonalKahlerFlatNormalForm_iff`.
* `PaperLib.LieAlgebra.isKahler_and_isFlat_tfae`,
  `PaperLib.LieAlgebra.isKahler_and_isFlat_iff_orthogonal_bdf`,
  `PaperLib.LieAlgebra.isKahler_and_isFlat_iff_nonorthogonal_bdf`.
-/

public section

open scoped RealInnerProductSpace

noncomputable section

namespace PaperLib.LieAlgebra

open _root_.LieAlgebra

/-! ### 1. Kähler Flat Normal Form Predicates -/

section KahlerFlatNormalForms

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- **Orthogonal Kähler flat normal form**: `L` splits orthogonally as
`h ⊕ center ℝ L ⊕ derivedSeries ℝ L 1` with `h` and `derivedSeries ℝ L 1` abelian,
`J` preserving `derivedSeries ℝ L 1` with a `J`-adapted orthonormal basis
`(ε_{2i}, ε_{2i+1} = J ε_{2i})` on which `h` acts by simultaneous $2 \times 2$ rotations with
injective weight map `f : h →ₗ[ℝ] (Fin p → ℝ)` having nonzero components, and orthogonal
projection onto `center ℝ L` composed with `J` restricting to a linear equivalence between the
non-`J`-invariant orthogonal complements `h₁ ≃ₗ[ℝ] z₁`. -/
def IsOrthogonalKahlerFlatNormalForm (J : Module.End ℝ L) : Prop :=
  IsLieAbelian (derivedSeries ℝ L 1) ∧
  ∃ (h : LieSubalgebra ℝ L),
    IsLieAbelian h ∧
    h.toSubmodule ⊔ (center ℝ L).toSubmodule ⊔ (derivedSeries ℝ L 1).toSubmodule = ⊤ ∧
    (∀ x ∈ h, ∀ y ∈ center ℝ L, ⟪x, y⟫ = 0) ∧
    (∀ x ∈ h, ∀ y ∈ derivedSeries ℝ L 1, ⟪x, y⟫ = 0) ∧
    (∀ x ∈ center ℝ L, ∀ y ∈ derivedSeries ℝ L 1, ⟪x, y⟫ = 0) ∧
    (∀ x ∈ derivedSeries ℝ L 1, J x ∈ derivedSeries ℝ L 1) ∧
    (∃ (p : ℕ) (ε : OrthonormalBasis (Fin (2 * p)) ℝ (derivedSeries ℝ L 1).toSubmodule)
      (f : h →ₗ[ℝ] (Fin p → ℝ)),
      Function.Injective f ∧ (∀ i : Fin p, ∃ x : h, f x i ≠ 0) ∧
      (∀ i : Fin p, (ε ⟨2 * i.1 + 1, by omega⟩ : L) = J (ε ⟨2 * i.1, by omega⟩)) ∧
      ∀ (x : h) (i : Fin p),
        ⁅(x : L), (ε ⟨2 * i.1, by omega⟩ : L)⁆ = f x i • (ε ⟨2 * i.1 + 1, by omega⟩ : L) ∧
        ⁅(x : L), (ε ⟨2 * i.1 + 1, by omega⟩ : L)⁆ = -(f x i) • (ε ⟨2 * i.1, by omega⟩ : L)) ∧
    let h₀ := h.toSubmodule ⊓ (h.toSubmodule.map J); let h₁ := h₀ᗮ ⊓ h.toSubmodule
    let z₀ := (center ℝ L).toSubmodule ⊓ ((center ℝ L).toSubmodule.map J)
    let z₁ := z₀ᗮ ⊓ (center ℝ L).toSubmodule
    ∃ (φ : h₁ ≃ₗ[ℝ] z₁),
      ∀ x : h₁, (φ x : L) = (center ℝ L).toSubmodule.starProjection (J (x : L))

/-- Definitional unfolding of `PaperLib.LieAlgebra.IsOrthogonalKahlerFlatNormalForm`. -/
theorem isOrthogonalKahlerFlatNormalForm_def (J : Module.End ℝ L) :
    IsOrthogonalKahlerFlatNormalForm J =
      (IsLieAbelian (derivedSeries ℝ L 1) ∧
      ∃ (h : LieSubalgebra ℝ L),
        IsLieAbelian h ∧
        h.toSubmodule ⊔ (center ℝ L).toSubmodule ⊔ (derivedSeries ℝ L 1).toSubmodule = ⊤ ∧
        (∀ x ∈ h, ∀ y ∈ center ℝ L, ⟪x, y⟫ = 0) ∧
        (∀ x ∈ h, ∀ y ∈ derivedSeries ℝ L 1, ⟪x, y⟫ = 0) ∧
        (∀ x ∈ center ℝ L, ∀ y ∈ derivedSeries ℝ L 1, ⟪x, y⟫ = 0) ∧
        (∀ x ∈ derivedSeries ℝ L 1, J x ∈ derivedSeries ℝ L 1) ∧
        (∃ (p : ℕ) (ε : OrthonormalBasis (Fin (2 * p)) ℝ (derivedSeries ℝ L 1).toSubmodule)
          (f : h →ₗ[ℝ] (Fin p → ℝ)),
          Function.Injective f ∧ (∀ i : Fin p, ∃ x : h, f x i ≠ 0) ∧
          (∀ i : Fin p, (ε ⟨2 * i.1 + 1, by omega⟩ : L) = J (ε ⟨2 * i.1, by omega⟩)) ∧
          ∀ (x : h) (i : Fin p),
            ⁅(x : L), (ε ⟨2 * i.1, by omega⟩ : L)⁆ = f x i • (ε ⟨2 * i.1 + 1, by omega⟩ : L) ∧
            ⁅(x : L), (ε ⟨2 * i.1 + 1, by omega⟩ : L)⁆ =
              -(f x i) • (ε ⟨2 * i.1, by omega⟩ : L)) ∧
        let h₀ := h.toSubmodule ⊓ (h.toSubmodule.map J); let h₁ := h₀ᗮ ⊓ h.toSubmodule
        let z₀ := (center ℝ L).toSubmodule ⊓ ((center ℝ L).toSubmodule.map J)
        let z₁ := z₀ᗮ ⊓ (center ℝ L).toSubmodule
        ∃ (φ : h₁ ≃ₗ[ℝ] z₁),
          ∀ x : h₁, (φ x : L) = (center ℝ L).toSubmodule.starProjection (J (x : L))) := by
  rfl

/-- Characterization of `PaperLib.LieAlgebra.IsOrthogonalKahlerFlatNormalForm`. -/
@[grind =]
theorem isOrthogonalKahlerFlatNormalForm_iff {J : Module.End ℝ L} :
    IsOrthogonalKahlerFlatNormalForm J ↔
      IsLieAbelian (derivedSeries ℝ L 1) ∧
      ∃ (h : LieSubalgebra ℝ L),
        IsLieAbelian h ∧
        h.toSubmodule ⊔ (center ℝ L).toSubmodule ⊔ (derivedSeries ℝ L 1).toSubmodule = ⊤ ∧
        (∀ x ∈ h, ∀ y ∈ center ℝ L, ⟪x, y⟫ = 0) ∧
        (∀ x ∈ h, ∀ y ∈ derivedSeries ℝ L 1, ⟪x, y⟫ = 0) ∧
        (∀ x ∈ center ℝ L, ∀ y ∈ derivedSeries ℝ L 1, ⟪x, y⟫ = 0) ∧
        (∀ x ∈ derivedSeries ℝ L 1, J x ∈ derivedSeries ℝ L 1) ∧
        (∃ (p : ℕ) (ε : OrthonormalBasis (Fin (2 * p)) ℝ (derivedSeries ℝ L 1).toSubmodule)
          (f : h →ₗ[ℝ] (Fin p → ℝ)),
          Function.Injective f ∧ (∀ i : Fin p, ∃ x : h, f x i ≠ 0) ∧
          (∀ i : Fin p, (ε ⟨2 * i.1 + 1, by omega⟩ : L) = J (ε ⟨2 * i.1, by omega⟩)) ∧
          ∀ (x : h) (i : Fin p),
            ⁅(x : L), (ε ⟨2 * i.1, by omega⟩ : L)⁆ = f x i • (ε ⟨2 * i.1 + 1, by omega⟩ : L) ∧
            ⁅(x : L), (ε ⟨2 * i.1 + 1, by omega⟩ : L)⁆ =
              -(f x i) • (ε ⟨2 * i.1, by omega⟩ : L)) ∧
        let h₀ := h.toSubmodule ⊓ (h.toSubmodule.map J); let h₁ := h₀ᗮ ⊓ h.toSubmodule
        let z₀ := (center ℝ L).toSubmodule ⊓ ((center ℝ L).toSubmodule.map J)
        let z₁ := z₀ᗮ ⊓ (center ℝ L).toSubmodule
        ∃ (φ : h₁ ≃ₗ[ℝ] z₁),
          ∀ x : h₁, (φ x : L) = (center ℝ L).toSubmodule.starProjection (J (x : L)) := by
  exact Iff.rfl

/-- **Non-orthogonal $J$-isometric complement Kähler flat normal form**: `L` splits as
`(h' ⊕ center ℝ L) ⊕⊥ derivedSeries ℝ L 1` with `h'` and `derivedSeries ℝ L 1` abelian,
`J` preserving `derivedSeries ℝ L 1` with a `J`-adapted orthonormal basis on which `h'` acts by
simultaneous $2 \times 2$ rotations with injective weight map `f : h' →ₗ[ℝ] (Fin p → ℝ)` having
nonzero components, and `J` itself restricting to a linear isometric equivalence `h'₁ ≃ₗᵢ[ℝ] z₁`
between the non-`J`-invariant orthogonal complements. -/
def IsNonorthogonalKahlerFlatNormalForm (J : Module.End ℝ L) : Prop :=
  IsLieAbelian (derivedSeries ℝ L 1) ∧
  ∃ (h' : LieSubalgebra ℝ L),
    IsLieAbelian h' ∧
    Disjoint h'.toSubmodule (center ℝ L).toSubmodule ∧
    h'.toSubmodule ⊔ (center ℝ L).toSubmodule = ((derivedSeries ℝ L 1).toSubmodule)ᗮ ∧
    (∀ x ∈ derivedSeries ℝ L 1, J x ∈ derivedSeries ℝ L 1) ∧
    (∃ (p : ℕ) (ε : OrthonormalBasis (Fin (2 * p)) ℝ (derivedSeries ℝ L 1).toSubmodule)
      (f : h' →ₗ[ℝ] (Fin p → ℝ)),
      Function.Injective f ∧ (∀ i : Fin p, ∃ x : h', f x i ≠ 0) ∧
      (∀ i : Fin p, (ε ⟨2 * i.1 + 1, by omega⟩ : L) = J (ε ⟨2 * i.1, by omega⟩)) ∧
      ∀ (x : h') (i : Fin p),
        ⁅(x : L), (ε ⟨2 * i.1, by omega⟩ : L)⁆ = f x i • (ε ⟨2 * i.1 + 1, by omega⟩ : L) ∧
        ⁅(x : L), (ε ⟨2 * i.1 + 1, by omega⟩ : L)⁆ = -(f x i) • (ε ⟨2 * i.1, by omega⟩ : L)) ∧
    let h'₀ := h'.toSubmodule ⊓ (h'.toSubmodule.map J); let h'₁ := h'₀ᗮ ⊓ h'.toSubmodule
    let z₀ := (center ℝ L).toSubmodule ⊓ ((center ℝ L).toSubmodule.map J)
    let z₁ := z₀ᗮ ⊓ (center ℝ L).toSubmodule
    ∃ (ψ : h'₁ ≃ₗᵢ[ℝ] z₁), ∀ x : h'₁, (ψ x : L) = J (x : L)

omit [FiniteDimensional ℝ L] in
/-- Definitional unfolding of `PaperLib.LieAlgebra.IsNonorthogonalKahlerFlatNormalForm`. -/
theorem isNonorthogonalKahlerFlatNormalForm_def (J : Module.End ℝ L) :
    IsNonorthogonalKahlerFlatNormalForm J =
      (IsLieAbelian (derivedSeries ℝ L 1) ∧
      ∃ (h' : LieSubalgebra ℝ L),
        IsLieAbelian h' ∧
        Disjoint h'.toSubmodule (center ℝ L).toSubmodule ∧
        h'.toSubmodule ⊔ (center ℝ L).toSubmodule = ((derivedSeries ℝ L 1).toSubmodule)ᗮ ∧
        (∀ x ∈ derivedSeries ℝ L 1, J x ∈ derivedSeries ℝ L 1) ∧
        (∃ (p : ℕ) (ε : OrthonormalBasis (Fin (2 * p)) ℝ (derivedSeries ℝ L 1).toSubmodule)
          (f : h' →ₗ[ℝ] (Fin p → ℝ)),
          Function.Injective f ∧ (∀ i : Fin p, ∃ x : h', f x i ≠ 0) ∧
          (∀ i : Fin p, (ε ⟨2 * i.1 + 1, by omega⟩ : L) = J (ε ⟨2 * i.1, by omega⟩)) ∧
          ∀ (x : h') (i : Fin p),
            ⁅(x : L), (ε ⟨2 * i.1, by omega⟩ : L)⁆ = f x i • (ε ⟨2 * i.1 + 1, by omega⟩ : L) ∧
            ⁅(x : L), (ε ⟨2 * i.1 + 1, by omega⟩ : L)⁆ =
              -(f x i) • (ε ⟨2 * i.1, by omega⟩ : L)) ∧
        let h'₀ := h'.toSubmodule ⊓ (h'.toSubmodule.map J); let h'₁ := h'₀ᗮ ⊓ h'.toSubmodule
        let z₀ := (center ℝ L).toSubmodule ⊓ ((center ℝ L).toSubmodule.map J)
        let z₁ := z₀ᗮ ⊓ (center ℝ L).toSubmodule
        ∃ (ψ : h'₁ ≃ₗᵢ[ℝ] z₁), ∀ x : h'₁, (ψ x : L) = J (x : L)) := by
  rfl

omit [FiniteDimensional ℝ L] in
/-- Characterization of `PaperLib.LieAlgebra.IsNonorthogonalKahlerFlatNormalForm`. -/
@[grind =]
theorem isNonorthogonalKahlerFlatNormalForm_iff {J : Module.End ℝ L} :
    IsNonorthogonalKahlerFlatNormalForm J ↔
      IsLieAbelian (derivedSeries ℝ L 1) ∧
      ∃ (h' : LieSubalgebra ℝ L),
        IsLieAbelian h' ∧
        Disjoint h'.toSubmodule (center ℝ L).toSubmodule ∧
        h'.toSubmodule ⊔ (center ℝ L).toSubmodule = ((derivedSeries ℝ L 1).toSubmodule)ᗮ ∧
        (∀ x ∈ derivedSeries ℝ L 1, J x ∈ derivedSeries ℝ L 1) ∧
        (∃ (p : ℕ) (ε : OrthonormalBasis (Fin (2 * p)) ℝ (derivedSeries ℝ L 1).toSubmodule)
          (f : h' →ₗ[ℝ] (Fin p → ℝ)),
          Function.Injective f ∧ (∀ i : Fin p, ∃ x : h', f x i ≠ 0) ∧
          (∀ i : Fin p, (ε ⟨2 * i.1 + 1, by omega⟩ : L) = J (ε ⟨2 * i.1, by omega⟩)) ∧
          ∀ (x : h') (i : Fin p),
            ⁅(x : L), (ε ⟨2 * i.1, by omega⟩ : L)⁆ = f x i • (ε ⟨2 * i.1 + 1, by omega⟩ : L) ∧
            ⁅(x : L), (ε ⟨2 * i.1 + 1, by omega⟩ : L)⁆ =
              -(f x i) • (ε ⟨2 * i.1, by omega⟩ : L)) ∧
        let h'₀ := h'.toSubmodule ⊓ (h'.toSubmodule.map J); let h'₁ := h'₀ᗮ ⊓ h'.toSubmodule
        let z₀ := (center ℝ L).toSubmodule ⊓ ((center ℝ L).toSubmodule.map J)
        let z₁ := z₀ᗮ ⊓ (center ℝ L).toSubmodule
        ∃ (ψ : h'₁ ≃ₗᵢ[ℝ] z₁), ∀ x : h'₁, (ψ x : L) = J (x : L) := by
  exact Iff.rfl

end KahlerFlatNormalForms

/-! ### 2. `J`-Compatible Simultaneous Skew-Adjoint Normal Form -/

section ComplexSkewNormalForm

private lemma isSymmetric_comp_skew_of_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A B : Module.End ℝ E}
    (hA : ∀ u v : E, ⟪A u, v⟫ + ⟪u, A v⟫ = 0)
    (hB : ∀ u v : E, ⟪B u, v⟫ + ⟪u, B v⟫ = 0)
    (hcomm : A ∘ₗ B = B ∘ₗ A) : (A ∘ₗ B).IsSymmetric := fun u v ↦ by
  have h1 := hA (B u) v; have h2 := hB u (A v)
  have hcomv : A (B v) = B (A v) := LinearMap.congr_fun hcomm v
  change ⟪A (B u), v⟫ = ⟪u, A (B v)⟫; rw [hcomv]; linarith

private lemma skew_orthogonal_invariant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : Module.End ℝ E}
    (hA : ∀ u v : E, ⟪A u, v⟫ + ⟪u, A v⟫ = 0) {W : Submodule ℝ E}
    (hW : ∀ w ∈ W, A w ∈ W) : ∀ v ∈ Wᗮ, A v ∈ Wᗮ := fun v hv w hw ↦ by
  linarith [hA w v, hv (A w) (hW w hw)]

private lemma eigenspace_invariant_of_comm {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T A : Module.End ℝ E} (hTA : T ∘ₗ A = A ∘ₗ T) (μ : ℝ) :
    ∀ v ∈ Module.End.eigenspace T μ, A v ∈ Module.End.eigenspace T μ := fun v hv ↦ by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  calc T (A v) = (T ∘ₗ A) v := rfl
    _ = (A ∘ₗ T) v := by rw [hTA]
    _ = A (μ • v) := by rw [LinearMap.comp_apply, hv]
    _ = μ • A v := map_smul A μ v

private lemma exists_eigen_splitting_or_forall_scalar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hpos : 0 < Module.finrank ℝ E)
    (T : Module.End ℝ E) (hT : T.IsSymmetric) :
    (∃ μ : ℝ, Module.End.eigenspace T μ ≠ ⊥ ∧ Module.End.eigenspace T μ ≠ ⊤) ∨
      ∃ μ : ℝ, T = μ • LinearMap.id := by
  by_cases hnt : Nontrivial E
  · let b := hT.eigenvectorBasis rfl; let ev := hT.eigenvalues rfl
    let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hpos⟩; let μ := ev i₀
    have hne_bot : Module.End.eigenspace T μ ≠ ⊥ := fun hbot ↦ by
      have hmem : b i₀ ∈ Module.End.eigenspace T μ :=
        (hT.hasEigenvector_eigenvectorBasis rfl i₀).1
      rw [hbot, Submodule.mem_bot] at hmem
      exact (hT.hasEigenvector_eigenvectorBasis rfl i₀).2 hmem
    by_cases htop : Module.End.eigenspace T μ = ⊤
    · right; exact ⟨μ, LinearMap.ext fun v ↦
        Module.End.mem_eigenspace_iff.mp (htop ▸ Submodule.mem_top)⟩
    · left; exact ⟨μ, hne_bot, htop⟩
  · exfalso; rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton; omega

private lemma combine_orthonormalBasis_of_submodules {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {W : Submodule ℝ E}
    {p₁ p₂ : ℕ} (ε₁ : OrthonormalBasis (Fin (2 * p₁)) ℝ W)
    (ε₂ : OrthonormalBasis (Fin (2 * p₂)) ℝ Wᗮ) :
    ∃ ε : OrthonormalBasis (Fin (2 * (p₁ + p₂))) ℝ E,
      (∀ i : Fin p₁, (ε ⟨2 * i.1, by omega⟩ : E) = (ε₁ ⟨2 * i.1, by omega⟩ : E) ∧
        (ε ⟨2 * i.1 + 1, by omega⟩ : E) = (ε₁ ⟨2 * i.1 + 1, by omega⟩ : E)) ∧
      (∀ i : Fin p₂, (ε ⟨2 * (p₁ + i.1), by omega⟩ : E) = (ε₂ ⟨2 * i.1, by omega⟩ : E) ∧
        (ε ⟨2 * (p₁ + i.1) + 1, by omega⟩ : E) = (ε₂ ⟨2 * i.1 + 1, by omega⟩ : E)) := by
  let v : Fin (2 * (p₁ + p₂)) → E := fun k ↦
    if hk : k.1 < 2 * p₁ then (ε₁ ⟨k.1, hk⟩ : E) else (ε₂ ⟨k.1 - 2 * p₁, by omega⟩ : E)
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.1 < 2 * p₁ <;> by_cases hj : j.1 < 2 * p₁
    · simp only [v, hi, hj, ↓reduceDIte]
      change ⟪ε₁ ⟨i.1, hi⟩, ε₁ ⟨j.1, hj⟩⟫ = if i = j then 1 else 0
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : (⟨i.1, hi⟩ : Fin (2 * p₁)) ≠ ⟨j.1, hj⟩ := fun h ↦
          hij (Fin.ext (congrArg (fun x : Fin (2 * p₁) ↦ x.1) h))
        simp [hij, hij']
    · simp only [v, hi, hj, ↓reduceDIte]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (fun h ↦ by subst h; exact hj hi))]
      exact (Submodule.mem_orthogonal W _).mp (ε₂ ⟨j.1 - 2 * p₁, by omega⟩).2 _
        (ε₁ ⟨i.1, hi⟩).2
    · simp only [v, hi, hj, ↓reduceDIte]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (fun h ↦ by subst h; exact hi hj)),
        real_inner_comm]
      exact (Submodule.mem_orthogonal W _).mp (ε₂ ⟨i.1 - 2 * p₁, by omega⟩).2 _
        (ε₁ ⟨j.1, hj⟩).2
    · simp only [v, hi, hj, ↓reduceDIte]
      change ⟪ε₂ ⟨i.1 - 2 * p₁, by omega⟩, ε₂ ⟨j.1 - 2 * p₁, by omega⟩⟫ =
        if i = j then 1 else 0
      rw [ε₂.inner_eq_ite]; split_ifs with hij1 hij2 hij2
      · rfl
      · exfalso; apply hij2; simp only [Fin.ext_iff] at hij1 ⊢; omega
      · exfalso; apply hij1; simp only [Fin.ext_iff] at hij2 ⊢; omega
      · rfl
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := fun x _ ↦ by
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := W) x
    refine Submodule.add_mem _ ?_ ?_
    · have hw₁_E : w₁ = ∑ i : Fin (2 * p₁), ε₁.repr ⟨w₁, hw₁⟩ i • (ε₁ i : E) := by
        simpa using congrArg (fun z : W ↦ (z : E)) (ε₁.sum_repr ⟨w₁, hw₁⟩).symm
      rw [hw₁_E]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨i.1, by omega⟩, by simp [v, i.isLt]⟩
    · have hw₂_E : w₂ = ∑ i : Fin (2 * p₂), ε₂.repr ⟨w₂, hw₂⟩ i • (ε₂ i : E) := by
        simpa using congrArg (fun z : Wᗮ ↦ (z : E)) (ε₂.sum_repr ⟨w₂, hw₂⟩).symm
      rw [hw₂_E]; refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨⟨2 * p₁ + i.1, by omega⟩, ?_⟩
      have hlt : ¬ (2 * p₁ + i.1 < 2 * p₁) := by omega
      simp [v, hlt]
  let ε := OrthonormalBasis.mk hon hsp
  refine ⟨ε, fun i ↦ ⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [OrthonormalBasis.coe_mk]; dsimp only [v]; exact dite_eq_left (by omega)
  · rw [OrthonormalBasis.coe_mk]; dsimp only [v]; exact dite_eq_left (by omega)
  · rw [OrthonormalBasis.coe_mk]; dsimp only [v]; split_ifs with h
    · exfalso; omega
    · congr 2; exact Fin.ext (by dsimp; omega)
  · rw [OrthonormalBasis.coe_mk]; dsimp only [v]; split_ifs with h
    · exfalso; omega
    · congr 2; exact Fin.ext (by dsimp; omega)

private lemma two_dim_orthonormalBasis_of_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {J : Module.End ℝ E}
    (hJskew : ∀ u v : E, ⟪J u, v⟫ + ⟪u, J v⟫ = 0)
    (hJsq : J ∘ₗ J = -LinearMap.id) {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    let W := Submodule.span ℝ {e₀, J e₀}
    ∃ ε : OrthonormalBasis (Fin (2 * 1)) ℝ W,
      (ε ⟨0, by omega⟩ : E) = e₀ ∧ (ε ⟨1, by omega⟩ : E) = J e₀ := by
  intro W
  have he₀_sq : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀]; norm_num
  have horth : ⟪e₀, J e₀⟫ = 0 := by linarith [hJskew e₀ e₀, real_inner_comm (J e₀) e₀]
  have hJe₀_sq : ⟪J e₀, J e₀⟫ = 1 := by
    have hJJ : J (J e₀) = -e₀ := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJsq e₀
    have h1 := hJskew e₀ (J e₀); rw [hJJ, inner_neg_right, he₀_sq] at h1; linarith
  have hmem0 : e₀ ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  have hmem1 : J e₀ ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let v : Fin (2 * 1) → W := ![⟨e₀, hmem0⟩, ⟨J e₀, hmem1⟩]
  have hon_W : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
    · change ⟪e₀, e₀⟫ = 1; exact he₀_sq
    · change ⟪e₀, J e₀⟫ = 0; exact horth
    · change ⟪J e₀, e₀⟫ = 0; rw [real_inner_comm]; exact horth
    · change ⟪J e₀, J e₀⟫ = 1; exact hJe₀_sq
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨x, hx⟩ _; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    have hsm1 : a • (⟨e₀, hmem0⟩ : W) + b • (⟨J e₀, hmem1⟩ : W) =
        ⟨a • e₀ + b • J e₀, Submodule.add_mem _ (Submodule.smul_mem _ a hmem0)
          (Submodule.smul_mem _ b hmem1)⟩ := rfl
    rw [← hsm1]; exact Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩))
      (Submodule.smul_mem _ b (Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩))
  let ε := OrthonormalBasis.mk hon_W hsp
  exact ⟨ε, by simp [ε, OrthonormalBasis.coe_mk, v], by simp [ε, OrthonormalBasis.coe_mk, v]⟩

private lemma combine_linearMaps {H : Type*} [AddCommGroup H] [Module ℝ H] {p₁ p₂ : ℕ}
    (f₁ : H →ₗ[ℝ] (Fin p₁ → ℝ)) (f₂ : H →ₗ[ℝ] (Fin p₂ → ℝ)) :
    ∃ f : H →ₗ[ℝ] (Fin (p₁ + p₂) → ℝ),
      (∀ x : H, ∀ i : Fin p₁, f x ⟨i.1, by omega⟩ = f₁ x i) ∧
      (∀ x : H, ∀ i : Fin p₂, f x ⟨p₁ + i.1, by omega⟩ = f₂ x i) := by
  let f : H →ₗ[ℝ] (Fin (p₁ + p₂) → ℝ) :=
    { toFun := fun x j ↦ if hj : j.1 < p₁ then f₁ x ⟨j.1, hj⟩ else f₂ x ⟨j.1 - p₁, by omega⟩
      map_add' := fun x y ↦ by ext j; dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext j; dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp }
  refine ⟨f, fun x i ↦ ?_, fun x i ↦ ?_⟩
  · change (if hj : i.1 < p₁ then f₁ x ⟨i.1, hj⟩ else f₂ x ⟨i.1 - p₁, by omega⟩) = f₁ x i
    exact dite_eq_left i.isLt
  · change (if hj : p₁ + i.1 < p₁ then f₁ x ⟨p₁ + i.1, hj⟩
      else f₂ x ⟨p₁ + i.1 - p₁, by omega⟩) = f₂ x i
    rw [dite_eq_right (by omega)]
    exact congrArg (f₂ x) (Fin.ext (Nat.add_sub_cancel_left p₁ i.1))

private lemma combine_complex_normal_form {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup H] [Module ℝ H]
    (J₀ : Module.End ℝ E) (ρ : H →ₗ[ℝ] Module.End ℝ E)
    {W : Submodule ℝ E} (hWJ : ∀ w ∈ W, J₀ w ∈ W) (hWinv : ∀ x : H, ∀ w ∈ W, ρ x w ∈ W)
    (hWJ_orth : ∀ w ∈ Wᗮ, J₀ w ∈ Wᗮ) (hW_orth_inv : ∀ x : H, ∀ w ∈ Wᗮ, ρ x w ∈ Wᗮ)
    {p₁ p₂ : ℕ} (ε₁ : OrthonormalBasis (Fin (2 * p₁)) ℝ W) (f₁ : H →ₗ[ℝ] (Fin p₁ → ℝ))
    (hf₁_ne : ∀ i : Fin p₁, ∃ x : H, f₁ x i ≠ 0)
    (hε₁J : ∀ i : Fin p₁, ε₁ ⟨2 * i.1 + 1, by omega⟩ = J₀.restrict hWJ (ε₁ ⟨2 * i.1, by omega⟩))
    (hf₁ : ∀ (x : H) (i : Fin p₁),
      (ρ x).restrict (hWinv x) (ε₁ ⟨2 * i.1, by omega⟩) =
        f₁ x i • ε₁ ⟨2 * i.1 + 1, by omega⟩ ∧
      (ρ x).restrict (hWinv x) (ε₁ ⟨2 * i.1 + 1, by omega⟩) =
        -(f₁ x i) • ε₁ ⟨2 * i.1, by omega⟩)
    (ε₂ : OrthonormalBasis (Fin (2 * p₂)) ℝ Wᗮ) (f₂ : H →ₗ[ℝ] (Fin p₂ → ℝ))
    (hf₂_ne : ∀ i : Fin p₂, ∃ x : H, f₂ x i ≠ 0)
    (hε₂J : ∀ i : Fin p₂,
      ε₂ ⟨2 * i.1 + 1, by omega⟩ = J₀.restrict hWJ_orth (ε₂ ⟨2 * i.1, by omega⟩))
    (hf₂ : ∀ (x : H) (i : Fin p₂),
      (ρ x).restrict (hW_orth_inv x) (ε₂ ⟨2 * i.1, by omega⟩) =
        f₂ x i • ε₂ ⟨2 * i.1 + 1, by omega⟩ ∧
      (ρ x).restrict (hW_orth_inv x) (ε₂ ⟨2 * i.1 + 1, by omega⟩) =
        -(f₂ x i) • ε₂ ⟨2 * i.1, by omega⟩) :
    ∃ (p : ℕ) (ε : OrthonormalBasis (Fin (2 * p)) ℝ E) (f : H →ₗ[ℝ] (Fin p → ℝ)),
      (∀ i : Fin p, ∃ x : H, f x i ≠ 0) ∧
      (∀ i : Fin p, ε ⟨2 * i.1 + 1, by omega⟩ = J₀ (ε ⟨2 * i.1, by omega⟩)) ∧
      ∀ (x : H) (i : Fin p),
        ρ x (ε ⟨2 * i.1, by omega⟩) = f x i • ε ⟨2 * i.1 + 1, by omega⟩ ∧
        ρ x (ε ⟨2 * i.1 + 1, by omega⟩) = -(f x i) • ε ⟨2 * i.1, by omega⟩ := by
  obtain ⟨ε, hε1, hε2⟩ := combine_orthonormalBasis_of_submodules ε₁ ε₂
  obtain ⟨f, hf1, hf2⟩ := combine_linearMaps f₁ f₂
  refine ⟨p₁ + p₂, ε, f, fun i ↦ ?_, fun i ↦ ?_, fun x i ↦ ?_⟩
  · by_cases hi : i.1 < p₁
    · obtain ⟨x, hx⟩ := hf₁_ne ⟨i.1, hi⟩
      exact ⟨x, by calc f x i = f x ⟨i.1, by omega⟩ := congrArg (f x) (Fin.ext rfl)
          _ = f₁ x ⟨i.1, hi⟩ := hf1 x ⟨i.1, hi⟩
          _ ≠ 0 := hx⟩
    · obtain ⟨x, hx⟩ := hf₂_ne ⟨i.1 - p₁, by omega⟩
      refine ⟨x, ?_⟩
      have hi' : i = ⟨p₁ + (i.1 - p₁), by omega⟩ := Fin.ext (by dsimp; omega)
      calc f x i = f x ⟨p₁ + (i.1 - p₁), by omega⟩ := congrArg (f x) hi'
        _ = f₂ x ⟨i.1 - p₁, by omega⟩ := hf2 x ⟨i.1 - p₁, by omega⟩
        _ ≠ 0 := hx
  · by_cases hi : i.1 < p₁
    · obtain ⟨ha, hb⟩ := hε1 ⟨i.1, hi⟩
      rw [ha, hb]; exact congrArg Subtype.val (hε₁J ⟨i.1, hi⟩)
    · obtain ⟨ha, hb⟩ := hε2 ⟨i.1 - p₁, by omega⟩
      rw [show (⟨2 * i.1, by omega⟩ : Fin (2 * (p₁ + p₂))) =
          ⟨2 * (p₁ + (i.1 - p₁)), by omega⟩ from Fin.ext (by dsimp; omega),
        show (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * (p₁ + p₂))) =
          ⟨2 * (p₁ + (i.1 - p₁)) + 1, by omega⟩ from Fin.ext (by dsimp; omega), ha, hb]
      exact congrArg Subtype.val (hε₂J ⟨i.1 - p₁, by omega⟩)
  · by_cases hi : i.1 < p₁
    · obtain ⟨ha, hb⟩ := hε1 ⟨i.1, hi⟩; obtain ⟨hfa, hfb⟩ := hf₁ x ⟨i.1, hi⟩
      have hfeq : f x i = f₁ x ⟨i.1, hi⟩ := by
        calc f x i = f x ⟨i.1, by omega⟩ := congrArg (f x) (Fin.ext rfl)
          _ = f₁ x ⟨i.1, hi⟩ := hf1 x ⟨i.1, hi⟩
      rw [ha, hb, hfeq]; exact ⟨congrArg Subtype.val hfa, congrArg Subtype.val hfb⟩
    · obtain ⟨ha, hb⟩ := hε2 ⟨i.1 - p₁, by omega⟩; obtain ⟨hfa, hfb⟩ := hf₂ x ⟨i.1 - p₁, by omega⟩
      have hfeq : f x i = f₂ x ⟨i.1 - p₁, by omega⟩ := by
        calc f x i = f x ⟨p₁ + (i.1 - p₁), by omega⟩ :=
              congrArg (f x) (Fin.ext (by dsimp; omega))
          _ = f₂ x ⟨i.1 - p₁, by omega⟩ := hf2 x ⟨i.1 - p₁, by omega⟩
      rw [show (⟨2 * i.1, by omega⟩ : Fin (2 * (p₁ + p₂))) =
          ⟨2 * (p₁ + (i.1 - p₁)), by omega⟩ from Fin.ext (by dsimp; omega),
        show (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * (p₁ + p₂))) =
          ⟨2 * (p₁ + (i.1 - p₁)) + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        ha, hb, hfeq]
      exact ⟨congrArg Subtype.val hfa, congrArg Subtype.val hfb⟩

private lemma exists_orthonormalBasis_complex_skewAdjoint_family_aux :
    ∀ n : ℕ, ∀ {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H],
      Module.finrank ℝ E ≤ n →
      ∀ (J₀ : Module.End ℝ E) (ρ : H →ₗ[ℝ] Module.End ℝ E),
      J₀ ∘ₗ J₀ = -LinearMap.id →
      (∀ u v : E, ⟪J₀ u, v⟫ + ⟪u, J₀ v⟫ = 0) →
      (∀ x : H, ∀ u v : E, ⟪ρ x u, v⟫ + ⟪u, ρ x v⟫ = 0) →
      (∀ x y : H, ρ x ∘ₗ ρ y = ρ y ∘ₗ ρ x) →
      (∀ x : H, ρ x ∘ₗ J₀ = J₀ ∘ₗ ρ x) →
      (∀ v : E, (∀ x : H, ρ x v = 0) → v = 0) →
      ∃ (p : ℕ) (ε : OrthonormalBasis (Fin (2 * p)) ℝ E) (f : H →ₗ[ℝ] (Fin p → ℝ)),
        (∀ i : Fin p, ∃ x : H, f x i ≠ 0) ∧
        (∀ i : Fin p, ε ⟨2 * i.1 + 1, by omega⟩ = J₀ (ε ⟨2 * i.1, by omega⟩)) ∧
        ∀ (x : H) (i : Fin p),
          ρ x (ε ⟨2 * i.1, by omega⟩) = f x i • ε ⟨2 * i.1 + 1, by omega⟩ ∧
          ρ x (ε ⟨2 * i.1 + 1, by omega⟩) = -(f x i) • ε ⟨2 * i.1, by omega⟩ := by
  intro n; induction n with
  | zero =>
    intro E H _ _ _ _ _ _ hle _ _ _ _ _ _ _ _
    have h0 : Module.finrank ℝ E = 0 := by omega
    have : Subsingleton E := Module.finrank_zero_iff.mp h0
    let v : Fin (2 * 0) → E := Fin.elim0
    have hon : Orthonormal ℝ v := by rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := fun x _ ↦ by
      rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    refine ⟨0, OrthonormalBasis.mk hon hsp, 0,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro E H _ _ _ _ _ _ hle J₀ ρ hJ₀_sq hJ₀_skew hskew hcomm hJ₀_comm hker
    by_cases h0 : Module.finrank ℝ E = 0
    · exact ih (by omega) J₀ ρ hJ₀_sq hJ₀_skew hskew hcomm hJ₀_comm hker
    have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero h0
    have : Nontrivial E := Module.finrank_pos_iff.mp hpos
    have restrict_ih : ∀ (W : Submodule ℝ E) (hWJ : ∀ w ∈ W, J₀ w ∈ W)
        (hWinv : ∀ x : H, ∀ w ∈ W, ρ x w ∈ W), Module.finrank ℝ W ≤ n →
        ∃ (p : ℕ) (ε : OrthonormalBasis (Fin (2 * p)) ℝ W) (f : H →ₗ[ℝ] (Fin p → ℝ)),
          (∀ i : Fin p, ∃ x : H, f x i ≠ 0) ∧
          (∀ i : Fin p,
            ε ⟨2 * i.1 + 1, by omega⟩ = J₀.restrict hWJ (ε ⟨2 * i.1, by omega⟩)) ∧
          ∀ (x : H) (i : Fin p),
            (ρ x).restrict (hWinv x) (ε ⟨2 * i.1, by omega⟩) =
              f x i • ε ⟨2 * i.1 + 1, by omega⟩ ∧
            (ρ x).restrict (hWinv x) (ε ⟨2 * i.1 + 1, by omega⟩) =
              -(f x i) • ε ⟨2 * i.1, by omega⟩ := fun W hWJ hWinv hWle ↦
      ih hWle (J₀.restrict hWJ)
        { toFun := fun x ↦ (ρ x).restrict (hWinv x)
          map_add' := fun x y ↦ by ext ⟨w, hw⟩; simp
          map_smul' := fun c x ↦ by ext ⟨w, hw⟩; simp }
        (by ext ⟨w, hw⟩; exact LinearMap.congr_fun hJ₀_sq w)
        (fun u v ↦ hJ₀_skew u.1 v.1) (fun x u v ↦ hskew x u.1 v.1)
        (fun x y ↦ by ext ⟨w, hw⟩; exact LinearMap.congr_fun (hcomm x y) w)
        (fun x ↦ by ext ⟨w, hw⟩; exact LinearMap.congr_fun (hJ₀_comm x) w)
        (fun v hv ↦ Subtype.ext (hker v.1 fun x ↦ congrArg Subtype.val (hv x)))
    let S : H →ₗ[ℝ] Module.End ℝ E :=
      { toFun := fun x ↦ ρ x ∘ₗ J₀
        map_add' := fun x y ↦ by ext v; simp [map_add]
        map_smul' := fun r x ↦ by ext v; simp }
    have hS_comm_ρ : ∀ x y : H, S x ∘ₗ ρ y = ρ y ∘ₗ S x := fun x y ↦ by
      ext v; exact congrArg (ρ x) (LinearMap.congr_fun (hJ₀_comm y).symm v) |>.trans
        (LinearMap.congr_fun (hcomm x y) (J₀ v))
    have hS_comm_J : ∀ x : H, S x ∘ₗ J₀ = J₀ ∘ₗ S x := fun x ↦ by
      ext v; exact LinearMap.congr_fun (hJ₀_comm x) (J₀ v)
    by_cases hsplit : ∃ x : H, ∃ μ : ℝ,
        Module.End.eigenspace (S x) μ ≠ ⊥ ∧ Module.End.eigenspace (S x) μ ≠ ⊤
    · obtain ⟨x₁, μ₁, hWbot, hWtop⟩ := hsplit
      let W := Module.End.eigenspace (S x₁) μ₁
      have hWJ := eigenspace_invariant_of_comm (hS_comm_J x₁) μ₁
      have hWinv : ∀ y : H, ∀ w ∈ W, ρ y w ∈ W := fun y ↦
        eigenspace_invariant_of_comm (hS_comm_ρ x₁ y) μ₁
      have hWJ_orth := skew_orthogonal_invariant hJ₀_skew hWJ
      have hW_orth_inv : ∀ y : H, ∀ w ∈ Wᗮ, ρ y w ∈ Wᗮ := fun y ↦
        skew_orthogonal_invariant (hskew y) (hWinv y)
      have hdim_sum := Submodule.finrank_add_finrank_orthogonal W
      have hdimW_pos : 0 < Module.finrank ℝ W :=
        Nat.pos_of_ne_zero fun h ↦ hWbot (Submodule.finrank_eq_zero.mp h)
      have hdimW_orth_pos : 0 < Module.finrank ℝ Wᗮ :=
        Nat.pos_of_ne_zero fun h ↦
          hWtop (Submodule.orthogonal_eq_bot_iff.mp (Submodule.finrank_eq_zero.mp h))
      obtain ⟨p₁, ε₁, f₁, hf₁_ne, hε₁J, hf₁⟩ := restrict_ih W hWJ hWinv (by omega)
      obtain ⟨p₂, ε₂, f₂, hf₂_ne, hε₂J, hf₂⟩ := restrict_ih Wᗮ hWJ_orth hW_orth_inv (by omega)
      exact combine_complex_normal_form J₀ ρ hWJ hWinv hWJ_orth hW_orth_inv
        ε₁ f₁ hf₁_ne hε₁J hf₁ ε₂ f₂ hf₂_ne hε₂J hf₂
    · push Not at hsplit
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
      obtain ⟨x₀, hx₀v₀⟩ : ∃ x₀ : H, ρ x₀ v₀ ≠ 0 := by
        by_contra hnone; push Not at hnone; exact hv₀ (hker v₀ hnone)
      have hscalar : ∀ x : H, ∃ μ : ℝ, S x = μ • LinearMap.id := fun x ↦
        (exists_eigen_splitting_or_forall_scalar hpos (S x)
          (isSymmetric_comp_skew_of_comm (hskew x) hJ₀_skew (hJ₀_comm x))).resolve_left
          fun ⟨μ, h1, h2⟩ ↦ h2 (hsplit x μ h1)
      let e₀ : E := ‖v₀‖⁻¹ • v₀
      have he₀_norm : ‖e₀‖ = 1 := norm_smul_inv_norm hv₀
      let g : H →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ -⟪e₀, S x e₀⟫
          map_add' := fun x y ↦ by simp [S, inner_add_right]; ring
          map_smul' := fun r x ↦ by simp [S, real_inner_smul_right] }
      have hρ_eq : ∀ x : H, ρ x = g x • J₀ := fun x ↦ by
        obtain ⟨μ, hμ⟩ := hscalar x
        have hg_eq : g x = -μ := by
          have hSe₀ : S x e₀ = μ • e₀ := by simpa using LinearMap.congr_fun hμ e₀
          simp only [g, LinearMap.coe_mk, AddHom.coe_mk, hSe₀, real_inner_smul_right,
            real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one]
        ext v
        have hSJv := congrArg (ρ x) (show J₀ (J₀ v) = -v by
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ₀_sq v)
        have h1 : ρ x (J₀ (J₀ v)) = μ • J₀ v := by simpa [S] using LinearMap.congr_fun hμ (J₀ v)
        rw [map_neg] at hSJv
        have h3 : ρ x v = (-μ) • J₀ v := by
          have := congrArg Neg.neg (hSJv.symm.trans h1); simpa [neg_smul] using this
        rw [h3, hg_eq]; rfl
      let W : Submodule ℝ E := Submodule.span ℝ {e₀, J₀ e₀}
      have hJJ : J₀ (J₀ e₀) = -e₀ := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hJ₀_sq e₀
      have hWJ : ∀ w ∈ W, J₀ w ∈ W := fun w hw ↦ by
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
        have h1 : J₀ (a • e₀ + b • J₀ e₀) = a • J₀ e₀ + b • J₀ (J₀ e₀) := by
          simp only [map_add, map_smul]
        rw [h1, hJJ, smul_neg, ← neg_smul, add_comm]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      have hWinv : ∀ x : H, ∀ w ∈ W, ρ x w ∈ W := fun x w hw ↦ by
        rw [hρ_eq x, LinearMap.smul_apply]; exact W.smul_mem _ (hWJ w hw)
      have hWJ_orth := skew_orthogonal_invariant hJ₀_skew hWJ
      have hW_orth_inv : ∀ x : H, ∀ w ∈ Wᗮ, ρ x w ∈ Wᗮ := fun x ↦
        skew_orthogonal_invariant (hskew x) (hWinv x)
      have hdimW_pos : 0 < Module.finrank ℝ W := Nat.pos_of_ne_zero fun hW0 ↦ by
        have he₀0 : e₀ = 0 := by
          have hm : e₀ ∈ W := Submodule.subset_span (Set.mem_insert _ _)
          rwa [Submodule.finrank_eq_zero.mp hW0, Submodule.mem_bot] at hm
        rw [he₀0, norm_zero] at he₀_norm; norm_num at he₀_norm
      have hdim_sum := Submodule.finrank_add_finrank_orthogonal W
      obtain ⟨p₂, ε₂, f₂, hf₂_ne, hε₂J, hf₂⟩ := restrict_ih Wᗮ hWJ_orth hW_orth_inv (by omega)
      obtain ⟨ε₁, hε₁0, hε₁1⟩ := two_dim_orthonormalBasis_of_complex hJ₀_skew hJ₀_sq he₀_norm
      let f₁ : H →ₗ[ℝ] (Fin 1 → ℝ) :=
        { toFun := fun x _ ↦ g x
          map_add' := fun x y ↦ by ext; simp
          map_smul' := fun r x ↦ by ext; simp }
      refine combine_complex_normal_form J₀ ρ hWJ hWinv hWJ_orth hW_orth_inv
        ε₁ f₁ ?_ ?_ ?_ ε₂ f₂ hf₂_ne hε₂J hf₂
      · intro i; refine ⟨x₀, fun hg0 ↦ ?_⟩
        change g x₀ = 0 at hg0
        have hρ0 := hρ_eq x₀; rw [hg0, zero_smul] at hρ0; exact hx₀v₀ (by rw [hρ0]; rfl)
      · intro i; fin_cases i; apply Subtype.ext
        change (ε₁ ⟨1, by omega⟩ : E) = J₀ (ε₁ ⟨0, by omega⟩ : E); rw [hε₁0, hε₁1]
      · intro x i; fin_cases i; refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
        · change ρ x (ε₁ ⟨0, by omega⟩ : E) = g x • (ε₁ ⟨1, by omega⟩ : E)
          rw [hε₁0, hε₁1, hρ_eq x, LinearMap.smul_apply]
        · change ρ x (ε₁ ⟨1, by omega⟩ : E) = -(g x) • (ε₁ ⟨0, by omega⟩ : E)
          rw [hε₁0, hε₁1, hρ_eq x, LinearMap.smul_apply, hJJ, smul_neg, neg_smul]

private lemma exists_orthonormalBasis_complex_skewAdjoint_family {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (J₀ : Module.End ℝ E) (ρ : H →ₗ[ℝ] Module.End ℝ E)
    (hJ₀_sq : J₀ ∘ₗ J₀ = -LinearMap.id)
    (hJ₀_skew : ∀ u v : E, ⟪J₀ u, v⟫ + ⟪u, J₀ v⟫ = 0)
    (hskew : ∀ x : H, ∀ u v : E, ⟪ρ x u, v⟫ + ⟪u, ρ x v⟫ = 0)
    (hcomm : ∀ x y : H, ρ x ∘ₗ ρ y = ρ y ∘ₗ ρ x)
    (hJ₀_comm : ∀ x : H, ρ x ∘ₗ J₀ = J₀ ∘ₗ ρ x)
    (hker : ∀ v : E, (∀ x : H, ρ x v = 0) → v = 0) :
    ∃ (p : ℕ) (ε : OrthonormalBasis (Fin (2 * p)) ℝ E) (f : H →ₗ[ℝ] (Fin p → ℝ)),
      (∀ i : Fin p, ∃ x : H, f x i ≠ 0) ∧
      (∀ i : Fin p, ε ⟨2 * i.1 + 1, by omega⟩ = J₀ (ε ⟨2 * i.1, by omega⟩)) ∧
      ∀ (x : H) (i : Fin p),
        ρ x (ε ⟨2 * i.1, by omega⟩) = f x i • ε ⟨2 * i.1 + 1, by omega⟩ ∧
        ρ x (ε ⟨2 * i.1 + 1, by omega⟩) = -(f x i) • ε ⟨2 * i.1, by omega⟩ :=
  exists_orthonormalBasis_complex_skewAdjoint_family_aux (Module.finrank ℝ E) le_rfl
    J₀ ρ hJ₀_sq hJ₀_skew hskew hcomm hJ₀_comm hker

end ComplexSkewNormalForm

/-! ### 3. Subspace and Projection Helpers -/

section SubspaceHelpersNoFinDim

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

private lemma orthogonal_invariant_of_isHermitian {J : Module.End ℝ L}
    (hJ : IsHermitianLieStructure J) {W : Submodule ℝ L}
    (hW : ∀ w ∈ W, J w ∈ W) : ∀ v ∈ Wᗮ, J v ∈ Wᗮ := fun v hv w hw ↦ by
  linarith [hJ.inner_apply_left w v, hv (J w) (hW w hw)]

private lemma bracket_mem_derivedSeries_one (a b : L) : ⁅a, b⁆ ∈ derivedSeries ℝ L 1 := by
  change ⁅a, b⁆ ∈ (derivedSeries ℝ L 1).toSubmodule
  rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq]
  exact Submodule.subset_span ⟨a, b, rfl⟩

private lemma bracket_eq_of_sub_mem_center {x₁ x₂ : L} (h : x₁ - x₂ ∈ center ℝ L) (y : L) :
    ⁅x₁, y⁆ = ⁅x₂, y⁆ := by
  have h0 : ⁅x₁ - x₂, y⁆ = 0 := by rw [← lie_skew]; simp [h y]
  rw [sub_lie] at h0; exact sub_eq_zero.mp h0

private lemma bracket_zero_of_mem_sup_center {h : LieSubalgebra ℝ L} (hhab : IsLieAbelian h)
    {x y : L} (hx : x ∈ h.toSubmodule ⊔ (center ℝ L).toSubmodule)
    (hy : y ∈ h.toSubmodule ⊔ (center ℝ L).toSubmodule) : ⁅x, y⁆ = 0 := by
  obtain ⟨x₁, hx₁, z₁, hz₁, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨x₂, hx₂, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hy
  have hxx : ⁅x₁, x₂⁆ = 0 :=
    congrArg Subtype.val (LieModule.IsTrivial.trivial (⟨x₁, hx₁⟩ : h) ⟨x₂, hx₂⟩)
  have hxz : ⁅x₁, z₂⁆ = 0 := by rw [← lie_skew]; simp [hz₂ x₁]
  have hzx : ⁅z₁, x₂⁆ = 0 := by rw [← lie_skew]; simp [hz₁ x₂]
  have hzz : ⁅z₁, z₂⁆ = 0 := by rw [← lie_skew]; simp [hz₁ z₂]
  rw [add_lie, lie_add, lie_add, hxx, hxz, hzx, hzz, add_zero, add_zero]

private lemma sup_center_eq_orthogonal_derivedSeries_one {H : Submodule ℝ L}
    (hsup : H ⊔ (center ℝ L).toSubmodule ⊔ (derivedSeries ℝ L 1).toSubmodule = ⊤)
    (horth_Hu : ∀ x ∈ H, ∀ y ∈ derivedSeries ℝ L 1, ⟪x, y⟫ = 0)
    (horth_zu : ∀ x ∈ center ℝ L, ∀ y ∈ derivedSeries ℝ L 1, ⟪x, y⟫ = 0) :
    H ⊔ (center ℝ L).toSubmodule = (derivedSeries ℝ L 1).toSubmoduleᗮ := by
  refine le_antisymm ?_ ?_
  · intro w hw; obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp hw; intro y hy
    rw [real_inner_comm, inner_add_left, horth_Hu x hx y hy, horth_zu z hz y hy, add_zero]
  · intro w hw
    obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top :
      w ∈ (H ⊔ (center ℝ L).toSubmodule) ⊔ (derivedSeries ℝ L 1).toSubmodule)
    have ha_orth : a ∈ (derivedSeries ℝ L 1).toSubmoduleᗮ := by
      obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp ha; intro u hu
      rw [real_inner_comm, inner_add_left, horth_Hu x hx u hu, horth_zu z hz u hu, add_zero]
    have hy0 : y = 0 := inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp (by simpa using Submodule.sub_mem _ hw ha_orth) y hy)
    rw [hy0, add_zero]; exact ha

private lemma transfer_action_along_center_diff {H₁ H₂ : LieSubalgebra ℝ L}
    (α : H₁ ≃ₗ[ℝ] H₂) (hdiff : ∀ x : H₁, (x : L) - (α x : L) ∈ center ℝ L)
    {p : ℕ} (ε : OrthonormalBasis (Fin (2 * p)) ℝ (derivedSeries ℝ L 1).toSubmodule)
    (f₁ : H₁ →ₗ[ℝ] (Fin p → ℝ)) (hf₁_inj : Function.Injective f₁)
    (hf₁_ne : ∀ i : Fin p, ∃ x : H₁, f₁ x i ≠ 0)
    (hf₁_act : ∀ (x : H₁) (i : Fin p),
      ⁅(x : L), (ε ⟨2 * i.1, by omega⟩ : L)⁆ = f₁ x i • (ε ⟨2 * i.1 + 1, by omega⟩ : L) ∧
      ⁅(x : L), (ε ⟨2 * i.1 + 1, by omega⟩ : L)⁆ = -(f₁ x i) • (ε ⟨2 * i.1, by omega⟩ : L)) :
    let f₂ : H₂ →ₗ[ℝ] (Fin p → ℝ) := f₁.comp α.symm.toLinearMap
    Function.Injective f₂ ∧ (∀ i : Fin p, ∃ x : H₂, f₂ x i ≠ 0) ∧
    ∀ (x : H₂) (i : Fin p),
      ⁅(x : L), (ε ⟨2 * i.1, by omega⟩ : L)⁆ = f₂ x i • (ε ⟨2 * i.1 + 1, by omega⟩ : L) ∧
      ⁅(x : L), (ε ⟨2 * i.1 + 1, by omega⟩ : L)⁆ = -(f₂ x i) • (ε ⟨2 * i.1, by omega⟩ : L) := by
  intro f₂; refine ⟨hf₁_inj.comp α.symm.injective, fun i ↦ ?_, fun x i ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hf₁_ne i; exact ⟨α x, by simpa [f₂] using hx⟩
  · have hsub : (x : L) - (α.symm x : L) ∈ center ℝ L := by
      have hd := hdiff (α.symm x); rw [α.apply_symm_apply] at hd
      have hn := (center ℝ L).toSubmodule.neg_mem hd; simpa using hn
    rw [bracket_eq_of_sub_mem_center hsub, bracket_eq_of_sub_mem_center hsub]
    exact hf₁_act (α.symm x) i

end SubspaceHelpersNoFinDim

section SubspaceHelpers

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

private lemma inner_starProjection_left (K : Submodule ℝ L) (x : L) {y : L} (hy : y ∈ K) :
    ⟪K.starProjection x, y⟫ = ⟪x, y⟫ := by
  have h1 : ⟪x - K.starProjection x, y⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x) y hy
  rw [inner_sub_left] at h1; linarith

private lemma lieSubalgebraEquiv_complement_center {a : Submodule ℝ L}
    (H₁ H₂ : LieSubalgebra ℝ L)
    (hsup₁ : H₁.toSubmodule ⊔ (center ℝ L).toSubmodule = a)
    (hdisj₁ : Disjoint H₁.toSubmodule (center ℝ L).toSubmodule)
    (hsup₂ : H₂.toSubmodule ⊔ (center ℝ L).toSubmodule = a)
    (horth₂ : ∀ x ∈ H₂, ∀ z ∈ center ℝ L, ⟪x, z⟫ = 0) :
    ∃ α : H₁ ≃ₗ[ℝ] H₂, ∀ x : H₁, (x : L) - (α x : L) ∈ center ℝ L := by
  have hdisj₂ : Disjoint H₂.toSubmodule (center ℝ L).toSubmodule := by
    rw [Submodule.disjoint_def]; intro v hv₂ hvz
    exact inner_self_eq_zero.mp (horth₂ v hv₂ v hvz)
  let α₀ : H₁ →ₗ[ℝ] H₂ :=
    { toFun := fun x ↦
        ⟨H₂.toSubmodule.starProjection (x : L), Submodule.starProjection_apply_mem _ _⟩
      map_add' := fun x y ↦ Subtype.ext (map_add H₂.toSubmodule.starProjection _ _)
      map_smul' := fun r x ↦ Subtype.ext (map_smul H₂.toSubmodule.starProjection _ _) }
  have hdiff : ∀ x : H₁, (x : L) - (α₀ x : L) ∈ center ℝ L := fun x ↦ by
    have hsub_orth : (x : L) - (α₀ x : L) ∈ H₂.toSubmoduleᗮ :=
      Submodule.sub_starProjection_mem_orthogonal (x : L)
    have hsub_a : (x : L) - (α₀ x : L) ∈ a :=
      a.sub_mem (hsup₁ ▸ Submodule.mem_sup_left x.2) (hsup₂ ▸ Submodule.mem_sup_left (α₀ x).2)
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hsup₂.symm ▸ hsub_a)
    have hz_orth : z ∈ H₂.toSubmoduleᗮ :=
      (Submodule.mem_orthogonal H₂.toSubmodule z).mpr fun w hw ↦ horth₂ w hw z hz
    have hy_orth : y ∈ H₂.toSubmoduleᗮ := by
      rw [eq_sub_of_add_eq hyz]
      exact H₂.toSubmoduleᗮ.sub_mem hsub_orth hz_orth
    have hy0 : y = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal H₂.toSubmodule y).mp hy_orth y hy)
    rw [← hyz, hy0, zero_add]; exact hz
  have hinj : Function.Injective α₀ := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hxz : (x : L) ∈ (center ℝ L).toSubmodule := by
      simpa [congrArg Subtype.val hx] using hdiff x
    exact Subtype.ext ((Submodule.mem_bot ℝ).mp (hdisj₁.le_bot ⟨x.2, hxz⟩))
  have hdim₁ := Submodule.finrank_sup_add_finrank_inf_eq H₁.toSubmodule (center ℝ L).toSubmodule
  have hdim₂ := Submodule.finrank_sup_add_finrank_inf_eq H₂.toSubmodule (center ℝ L).toSubmodule
  rw [hsup₁, hdisj₁.eq_bot, finrank_bot, add_zero] at hdim₁
  rw [hsup₂, hdisj₂.eq_bot, finrank_bot, add_zero] at hdim₂
  have hfin : Module.finrank ℝ H₁ = Module.finrank ℝ H₂ := by
    change Module.finrank ℝ H₁.toSubmodule = Module.finrank ℝ H₂.toSubmodule; omega
  refine ⟨LinearEquiv.ofBijective α₀
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩, hdiff⟩

end SubspaceHelpers

/-! ### 4. Barberis--Dotti--Fino Kähler Flat Structure Theorem -/

section KahlerFlatTheorem

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

private lemma isNonorthogonalKahlerFlatNormalForm_of_isKahler_of_isFlat
    {J : Module.End ℝ L} (hJ : IsHermitianLieStructure J)
    (hkah : IsKahlerLieStructure J) (hflat : IsFlatMetricLieAlgebra L) :
    IsNonorthogonalKahlerFlatNormalForm J := by
  let u := derivedSeries ℝ L 1
  let _ : FiniteDimensional ℝ u := FiniteDimensional.finiteDimensional_submodule _
  obtain ⟨hu_ab, h0, hh0_ab, hsup0, horth0_hz, horth0_hu, horth0_zu,
    p₀, ε₀, f₀, _, hf₀_ne, hf₀_act⟩ := isFlatMetricLieAlgebra_iff_bdf.mp hflat
  let a : Submodule ℝ L := u.toSubmoduleᗮ
  have ha0_eq : h0.toSubmodule ⊔ (center ℝ L).toSubmodule = a :=
    sup_center_eq_orthogonal_derivedSeries_one hsup0 horth0_hu horth0_zu
  have hh0_le : h0.toSubmodule ≤ u.toSubmoduleᗮ := by
    calc h0.toSubmodule ≤ h0.toSubmodule ⊔ (center ℝ L).toSubmodule := le_sup_left
      _ = u.toSubmoduleᗮ := ha0_eq
  have hnabla_h0 : ∀ (x : h0) (y : L), metricLeviCivita (x : L) y = ⁅(x : L), y⁆ := fun x y ↦ by
    rw [hflat.metricLeviCivita_eq_bracket_orthogonalProjection,
      Submodule.starProjection_eq_self_iff.mpr (hh0_le x.2)]
  have hJu : ∀ y ∈ u, J y ∈ u := by
    have hstep : ∀ (x : h0) (v w : L) (c : ℝ),
        c ≠ 0 → ⁅(x : L), v⁆ = c • w → J w ∈ u := fun x v w c hc hbr ↦ by
      have h1 : J ⁅(x : L), v⁆ = c • J w := by rw [hbr, map_smul]
      have hJbr : J ⁅(x : L), v⁆ = ⁅(x : L), J v⁆ := by
        rw [← hnabla_h0 x v, ← hkah.2 (x : L) v, hnabla_h0 x (J v)]
      have h3 : c⁻¹ • (c • J w) ∈ u := by
        rw [← h1, hJbr]; exact u.smul_mem c⁻¹ (bracket_mem_derivedSeries_one (x : L) (J v))
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
    have hJeps : ∀ k : Fin (2 * p₀), J (ε₀ k : L) ∈ u := fun k ↦ by
      rcases Nat.even_or_odd' k.1 with ⟨i, hi | hi⟩
      · obtain ⟨x, hx⟩ := hf₀_ne ⟨i, by omega⟩
        rw [show k = ⟨2 * i, by omega⟩ from Fin.ext hi]
        exact hstep x _ _ _ (neg_ne_zero.mpr hx) (hf₀_act x ⟨i, by omega⟩).2
      · obtain ⟨x, hx⟩ := hf₀_ne ⟨i, by omega⟩
        rw [show k = ⟨2 * i + 1, by omega⟩ from Fin.ext hi]
        exact hstep x _ _ _ hx (hf₀_act x ⟨i, by omega⟩).1
    intro y hy
    have hy_exp : y = ∑ k : Fin (2 * p₀), ε₀.repr ⟨y, hy⟩ k • (ε₀ k : L) := by
      simpa using congrArg Subtype.val (ε₀.sum_repr ⟨y, hy⟩).symm
    rw [hy_exp, map_sum]; refine u.sum_mem fun k _ ↦ ?_; rw [map_smul]; exact u.smul_mem _ (hJeps k)
  let J_u : Module.End ℝ u.toSubmodule := J.restrict hJu
  let ρ₀ : h0 →ₗ[ℝ] Module.End ℝ u.toSubmodule :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨⁅(x : L), (y : L)⁆, u.lie_mem y.2⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (lie_add _ _ _)
          map_smul' := fun c y ↦ Subtype.ext (lie_smul _ _ _) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext (add_lie _ _ _)
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ Subtype.ext (smul_lie _ _ _) }
  have hρ₀_ker : ∀ v : u.toSubmodule, (∀ x : h0, ρ₀ x v = 0) → v = 0 := fun v hv ↦ by
    have hv_cent : (v : L) ∈ center ℝ L := by
      rw [LieModule.mem_maxTrivSubmodule]; intro w
      obtain ⟨x₀, hx₀, y₀, hy₀, rfl⟩ := Submodule.mem_sup.mp (hsup0 ▸ Submodule.mem_top :
        w ∈ (h0.toSubmodule ⊔ (center ℝ L).toSubmodule) ⊔ u.toSubmodule)
      obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp hx₀
      have hxv : ⁅x, (v : L)⁆ = 0 := congrArg Subtype.val (hv ⟨x, hx⟩)
      have hzv : ⁅z, (v : L)⁆ = 0 := by rw [← lie_skew]; simp [hz v.1]
      have hyv : ⁅y₀, (v : L)⁆ = 0 := congrArg Subtype.val
        (LieModule.IsTrivial.trivial (⟨y₀, hy₀⟩ : u) v)
      rw [add_lie, add_lie, hxv, hzv, hyv, add_zero, add_zero]
    exact Subtype.ext (inner_self_eq_zero.mp (horth0_zu v.1 hv_cent v.1 v.2))
  let _ : FiniteDimensional ℝ h0 := FiniteDimensional.finiteDimensional_submodule _
  obtain ⟨p, ε, f₀', hf₀'_ne, hεJ, hf₀'_act⟩ :=
    exists_orthonormalBasis_complex_skewAdjoint_family J_u ρ₀
      (by ext ⟨y, hy⟩; exact hJ.apply_apply y)
      (fun y₁ y₂ ↦ by change ⟪J y₁.1, y₂.1⟫ + ⟪y₁.1, J y₂.1⟫ = 0; rw [hJ.inner_apply_left]; ring)
      (fun x y₁ y₂ ↦ hflat.skewAdjoint_ad_of_mem_orthogonal_derivedSeries_one
        (hh0_le x.2) y₁.1 y₂.1)
      (fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext (by
        change ⁅(x₁ : L), ⁅(x₂ : L), (y : L)⁆⁆ = ⁅(x₂ : L), ⁅(x₁ : L), (y : L)⁆⁆
        have h12 : ⁅(x₁ : L), (x₂ : L)⁆ = 0 :=
          congrArg Subtype.val (LieModule.IsTrivial.trivial x₁ x₂)
        have hj := leibniz_lie (x₁ : L) (x₂ : L) (y : L)
        rw [h12, zero_lie, zero_add] at hj; exact hj))
      (fun x ↦ LinearMap.ext fun y ↦ Subtype.ext (by
        change ⁅(x : L), J (y : L)⁆ = J ⁅(x : L), (y : L)⁆
        rw [← hnabla_h0 x (J (y : L)), hkah.2, hnabla_h0 x (y : L)]))
      hρ₀_ker
  have hf₀'_inj : Function.Injective f₀' := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hxu : ∀ y : u.toSubmodule, ⁅(x : L), (y : L)⁆ = 0 := fun y ↦ by
      have hy_sum : (y : L) = ∑ k : Fin (2 * p), ε.repr y k • (ε k : L) := by
        simpa using congrArg Subtype.val (ε.sum_repr y).symm
      rw [hy_sum, lie_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [lie_smul]
      have hk : ⁅(x : L), (ε k : L)⁆ = 0 := by
        rcases Nat.even_or_odd' k.1 with ⟨i, hi | hi⟩
        · have hfx : f₀' x ⟨i, by omega⟩ = 0 := congrFun hx ⟨i, by omega⟩
          rw [show k = ⟨2 * i, by omega⟩ from Fin.ext hi]
          simpa [ρ₀, hfx] using congrArg Subtype.val (hf₀'_act x ⟨i, by omega⟩).1
        · have hfx : f₀' x ⟨i, by omega⟩ = 0 := congrFun hx ⟨i, by omega⟩
          rw [show k = ⟨2 * i + 1, by omega⟩ from Fin.ext hi]
          simpa [ρ₀, hfx] using congrArg Subtype.val (hf₀'_act x ⟨i, by omega⟩).2
      rw [hk, smul_zero]
    have hx_cent : (x : L) ∈ center ℝ L := by
      rw [LieModule.mem_maxTrivSubmodule]; intro w
      obtain ⟨x₀, hx₀, y₀, hy₀, rfl⟩ := Submodule.mem_sup.mp (hsup0 ▸ Submodule.mem_top :
        w ∈ (h0.toSubmodule ⊔ (center ℝ L).toSubmodule) ⊔ u.toSubmodule)
      obtain ⟨x', hx', z, hz, rfl⟩ := Submodule.mem_sup.mp hx₀
      have hxx' : ⁅(x : L), x'⁆ = 0 :=
        congrArg Subtype.val (LieModule.IsTrivial.trivial x ⟨x', hx'⟩)
      have hxz : ⁅(x : L), z⁆ = 0 := by rw [← lie_skew]; simp [hz x.1]
      have hxy : ⁅(x : L), y₀⁆ = 0 := hxu ⟨y₀, hy₀⟩
      rw [add_lie, add_lie, ← lie_skew x' x.1, hxx', neg_zero,
        ← lie_skew z x.1, hxz, neg_zero, ← lie_skew y₀ x.1, hxy, neg_zero, add_zero, add_zero]
    exact Subtype.ext (inner_self_eq_zero.mp (horth0_hz x.1 x.2 x.1 hx_cent))
  have hJa : ∀ w ∈ a, J w ∈ a := orthogonal_invariant_of_isHermitian hJ hJu
  let z₀ : Submodule ℝ L := (center ℝ L).toSubmodule ⊓ ((center ℝ L).toSubmodule.map J)
  let z₁ : Submodule ℝ L := z₀ᗮ ⊓ (center ℝ L).toSubmodule
  have hz_split : z₀ ⊔ z₁ = (center ℝ L).toSubmodule :=
    Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
      (inf_le_left : (center ℝ L).toSubmodule ⊓ ((center ℝ L).toSubmodule.map J) ≤
        (center ℝ L).toSubmodule)
  let h'₁Sub : Submodule ℝ L := z₁.map J
  have hh'₁_le_a : h'₁Sub ≤ a := by
    rintro w ⟨z, hz, rfl⟩; exact hJa z (ha0_eq ▸ Submodule.mem_sup_right hz.2)
  have hdisj_h'₁_z : Disjoint h'₁Sub (center ℝ L).toSubmodule := by
    rw [Submodule.disjoint_def]; rintro w ⟨z, hz, rfl⟩ hwz
    have hz_map : z ∈ (center ℝ L).toSubmodule.map J :=
      ⟨-(J z), (center ℝ L).toSubmodule.neg_mem hwz, by rw [map_neg, hJ.apply_apply, neg_neg]⟩
    have hz_eq0 : z = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hz.1 z ⟨hz.2, hz_map⟩)
    rw [hz_eq0, map_zero]
  let h'₀Sub : Submodule ℝ L := ((center ℝ L).toSubmodule ⊔ h'₁Sub)ᗮ ⊓ a
  have hJ_sum_inv : ∀ y ∈ (center ℝ L).toSubmodule ⊔ h'₁Sub,
      J y ∈ (center ℝ L).toSubmodule ⊔ h'₁Sub := fun y hy ↦ by
    obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hy; rw [map_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [← hz_split] at hz; obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp hz; rw [map_add]
      refine Submodule.add_mem _ ?_ ?_
      · obtain ⟨v₀, hv₀, rfl⟩ := hu₀.2; rw [hJ.apply_apply]
        exact Submodule.mem_sup_left ((center ℝ L).toSubmodule.neg_mem hv₀)
      · exact Submodule.mem_sup_right ⟨u₁, hu₁, rfl⟩
    · obtain ⟨u₁, hu₁, rfl⟩ := hw; rw [hJ.apply_apply]
      exact Submodule.mem_sup_left ((center ℝ L).toSubmodule.neg_mem hu₁.2)
  have hJh'₀ : ∀ w ∈ h'₀Sub, J w ∈ h'₀Sub := fun w hw ↦ ⟨fun y hy ↦ by
    linarith [hJ.inner_apply_left y w, hw.1 (J y) (hJ_sum_inv y hy)], hJa w hw.2⟩
  let h'Sub : Submodule ℝ L := h'₀Sub ⊔ h'₁Sub
  have hh'_sup_z : h'Sub ⊔ (center ℝ L).toSubmodule = a := by
    have h1 := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
      (sup_le (ha0_eq ▸ le_sup_right) hh'₁_le_a : (center ℝ L).toSubmodule ⊔ h'₁Sub ≤ a)
    calc (h'₀Sub ⊔ h'₁Sub) ⊔ (center ℝ L).toSubmodule
        = ((center ℝ L).toSubmodule ⊔ h'₁Sub) ⊔ h'₀Sub := by
            rw [sup_comm ((center ℝ L).toSubmodule ⊔ h'₁Sub), sup_assoc,
              sup_comm h'₁Sub (center ℝ L).toSubmodule]
      _ = a := h1
  have hdisj_h'_z : Disjoint h'Sub (center ℝ L).toSubmodule := by
    rw [Submodule.disjoint_def]; intro v hv hvz
    obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp hv
    have hw₀_mem : w₀ ∈ (center ℝ L).toSubmodule ⊔ h'₁Sub := by
      have heq : w₀ = (w₀ + w₁) - w₁ := by abel
      rw [heq]; exact Submodule.sub_mem _ (Submodule.mem_sup_left hvz) (Submodule.mem_sup_right hw₁)
    have hw₀_zero : w₀ = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hw₀.1 w₀ hw₀_mem)
    rw [hw₀_zero, zero_add] at hvz ⊢
    exact (Submodule.mem_bot ℝ).mp (hdisj_h'₁_z.le_bot ⟨hw₁, hvz⟩)
  have hh'_le_a : h'Sub ≤ a := hh'_sup_z ▸ le_sup_left
  let h' : LieSubalgebra ℝ L :=
    { h'Sub with
      lie_mem' := fun {x y} hx hy ↦ by
        rw [bracket_zero_of_mem_sup_center hh0_ab (ha0_eq.symm ▸ hh'_le_a hx)
          (ha0_eq.symm ▸ hh'_le_a hy)]
        exact Submodule.zero_mem _ }
  have hh'_ab : IsLieAbelian h' := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext
    (bracket_zero_of_mem_sup_center hh0_ab (ha0_eq.symm ▸ hh'_le_a hx)
      (ha0_eq.symm ▸ hh'_le_a hy))⟩
  obtain ⟨β, hβdiff⟩ :=
    lieSubalgebraEquiv_complement_center h' h0 hh'_sup_z hdisj_h'_z ha0_eq horth0_hz
  have hβsymm_diff : ∀ y : h0, (y : L) - (β.symm y : L) ∈ center ℝ L := fun y ↦ by
    have hd := hβdiff (β.symm y); rw [β.apply_symm_apply] at hd
    have hn := (center ℝ L).toSubmodule.neg_mem hd; simpa using hn
  obtain ⟨hf_inj, hf_ne, hf_act⟩ :=
    transfer_action_along_center_diff β.symm hβsymm_diff ε f₀' hf₀'_inj hf₀'_ne fun x i ↦
      ⟨congrArg Subtype.val (hf₀'_act x i).1, congrArg Subtype.val (hf₀'_act x i).2⟩
  have hh'₀_eq : h'.toSubmodule ⊓ (h'.toSubmodule.map J) = h'₀Sub := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨hy, w, hw, hyw⟩; subst hyw
      obtain ⟨w₀, hw₀, w₁, ⟨z, hz, rfl⟩, hw_eq⟩ := Submodule.mem_sup.mp hy
      have hJy : J (w₀ + J z) ∈ h'Sub := by
        have heq : J (w₀ + J z) = -w := by
          have := congrArg J hw_eq; rw [hJ.apply_apply] at this; exact this
        rw [heq]; exact h'Sub.neg_mem hw
      have hz_in_h' : z ∈ h'Sub := by
        have heq : z = J w₀ - J (w₀ + J z) := by rw [map_add, hJ.apply_apply]; abel
        rw [heq]; exact h'Sub.sub_mem (Submodule.mem_sup_left (hJh'₀ w₀ hw₀)) hJy
      have hz0 : z = 0 := (Submodule.mem_bot ℝ).mp (hdisj_h'_z.le_bot ⟨hz_in_h', hz.2⟩)
      rw [← hw_eq, hz0, map_zero, add_zero]; exact hw₀
    · intro w hw
      refine ⟨Submodule.mem_sup_left hw, -(J w),
        h'Sub.neg_mem (Submodule.mem_sup_left (hJh'₀ w hw)), ?_⟩
      rw [map_neg, hJ.apply_apply, neg_neg]
  have hh'₁_eq : (h'.toSubmodule ⊓ (h'.toSubmodule.map J))ᗮ ⊓ h'.toSubmodule = h'₁Sub := by
    rw [hh'₀_eq]; refine le_antisymm ?_ ?_
    · rintro y ⟨hy_orth, hy⟩; obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp hy
      have hw₁_orth : w₁ ∈ h'₀Subᗮ := fun v hv ↦ by
        rw [real_inner_comm]; exact hv.1 w₁ (Submodule.mem_sup_right hw₁)
      have hw₀_zero : w₀ = 0 := inner_self_eq_zero.mp
        ((Submodule.mem_orthogonal _ _).mp (by simpa using Submodule.sub_mem _ hy_orth hw₁_orth)
          w₀ hw₀)
      rw [hw₀_zero, zero_add]; exact hw₁
    · intro w₁ hw₁; refine ⟨fun v hv ↦ ?_, Submodule.mem_sup_right hw₁⟩
      rw [real_inner_comm]; exact hv.1 w₁ (Submodule.mem_sup_right hw₁)
  let h'₀ := h'.toSubmodule ⊓ (h'.toSubmodule.map J)
  let h'₁ := h'₀ᗮ ⊓ h'.toSubmodule
  have hJ_h'₁_mem : ∀ x : h'₁, J (x : L) ∈ z₁ := fun x ↦ by
    obtain ⟨z, hz, hzx⟩ := (hh'₁_eq ▸ x.2 : (x : L) ∈ h'₁Sub)
    rw [← hzx, hJ.apply_apply]; exact z₁.neg_mem hz
  have hJ_z₁_mem : ∀ z : z₁, -(J (z : L)) ∈ h'₁ := fun z ↦ by
    rw [show (h'₁ : Submodule ℝ L) = h'₁Sub from hh'₁_eq]
    exact ⟨-(z : L), z₁.neg_mem z.2, map_neg J (z : L)⟩
  let ψEquiv : h'₁ ≃ₗ[ℝ] z₁ :=
    { toFun := fun x ↦ ⟨J (x : L), hJ_h'₁_mem x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add J _ _)
      map_smul' := fun r x ↦ Subtype.ext (map_smul J _ _)
      invFun := fun z ↦ ⟨-(J (z : L)), hJ_z₁_mem z⟩
      left_inv := fun x ↦ Subtype.ext (by simp [hJ.apply_apply])
      right_inv := fun z ↦ Subtype.ext (by simp [hJ.apply_apply]) }
  let ψ : h'₁ ≃ₗᵢ[ℝ] z₁ :=
    { ψEquiv with
      norm_map' := fun x ↦ by
        change ‖J (x : L)‖ = ‖(x : L)‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ.inner_apply_apply] }
  refine ⟨hu_ab, h', hh'_ab, hdisj_h'_z, hh'_sup_z, hJu,
    ⟨p, ε, f₀'.comp β.toLinearMap, hf_inj, hf_ne,
      fun i ↦ congrArg Subtype.val (hεJ i), hf_act⟩, ψ, fun _ ↦ rfl⟩

private lemma isOrthogonalKahlerFlatNormalForm_of_isNonorthogonal
    {J : Module.End ℝ L} (hJ : IsHermitianLieStructure J)
    (hc : IsNonorthogonalKahlerFlatNormalForm J) :
    IsOrthogonalKahlerFlatNormalForm J := by
  let u := derivedSeries ℝ L 1
  let a : Submodule ℝ L := u.toSubmoduleᗮ
  obtain ⟨hu_ab, h', hh'_ab, hdisj, hsup_uorth, hJu,
    ⟨p, ε, f', hf'_inj, hf'_ne, hεJ, hf'_act⟩, _⟩ := hc
  have hsup_uorth' : h'.toSubmodule ⊔ (center ℝ L).toSubmodule = a := hsup_uorth
  have hcent_le_a : (center ℝ L).toSubmodule ≤ a := hsup_uorth' ▸ le_sup_right
  let hSub : Submodule ℝ L := (center ℝ L).toSubmoduleᗮ ⊓ a
  have hhSub_le_a : hSub ≤ a := inf_le_right
  let h : LieSubalgebra ℝ L :=
    { hSub with
      lie_mem' := fun {x y} hx hy ↦ by
        rw [bracket_zero_of_mem_sup_center hh'_ab (hsup_uorth.symm ▸ hhSub_le_a hx)
          (hsup_uorth.symm ▸ hhSub_le_a hy)]
        exact Submodule.zero_mem _ }
  have hh_ab : IsLieAbelian h := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext
    (bracket_zero_of_mem_sup_center hh'_ab (hsup_uorth.symm ▸ hhSub_le_a hx)
      (hsup_uorth.symm ▸ hhSub_le_a hy))⟩
  have hsup_a : h.toSubmodule ⊔ (center ℝ L).toSubmodule = a := by
    rw [sup_comm]; exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hcent_le_a
  have hsup_top : h.toSubmodule ⊔ (center ℝ L).toSubmodule ⊔ u.toSubmodule = ⊤ := by
    rw [hsup_a, sup_comm]; exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
  have horth_hz : ∀ x ∈ h, ∀ y ∈ center ℝ L, ⟪x, y⟫ = 0 := fun x hx y hy ↦ by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp hx.1 y hy
  have horth_hu : ∀ x ∈ h, ∀ y ∈ u, ⟪x, y⟫ = 0 := fun x hx y hy ↦ by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp (hhSub_le_a hx) y hy
  have horth_zu : ∀ x ∈ center ℝ L, ∀ y ∈ u, ⟪x, y⟫ = 0 := fun x hx y hy ↦ by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp (hcent_le_a hx) y hy
  obtain ⟨α, hαdiff⟩ :=
    lieSubalgebraEquiv_complement_center h' h hsup_uorth' hdisj hsup_a horth_hz
  obtain ⟨hf_inj, hf_ne, hf_act⟩ :=
    transfer_action_along_center_diff α hαdiff ε f' hf'_inj hf'_ne hf'_act
  have hJa : ∀ w ∈ a, J w ∈ a := orthogonal_invariant_of_isHermitian hJ hJu
  let h₀ := h.toSubmodule ⊓ (h.toSubmodule.map J)
  let h₁ := h₀ᗮ ⊓ h.toSubmodule
  let z₀ := (center ℝ L).toSubmodule ⊓ ((center ℝ L).toSubmodule.map J)
  let z₁ := z₀ᗮ ⊓ (center ℝ L).toSubmodule
  let Pz := (center ℝ L).toSubmodule.starProjection
  have hPz_mem : ∀ x : h₁, Pz (J (x : L)) ∈ z₁ := fun x ↦ ⟨fun w hw ↦ by
    have hJw : J w ∈ center ℝ L := by
      obtain ⟨z', hz', rfl⟩ := hw.2; rw [hJ.apply_apply]
      exact (center ℝ L).toSubmodule.neg_mem hz'
    rw [real_inner_comm, inner_starProjection_left _ _ hw.1, hJ.inner_apply_left]
    linarith [horth_hz (x : L) x.2.2 (J w) hJw], Submodule.starProjection_apply_mem _ _⟩
  let T : h₁ →ₗ[ℝ] z₁ :=
    { toFun := fun x ↦ ⟨Pz (J (x : L)), hPz_mem x⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [Pz, map_add])
      map_smul' := fun r x ↦ Subtype.ext (by simp [Pz, map_smul]) }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hPz0 : Pz (J (x : L)) = 0 := congrArg Subtype.val hx
    have hJx_orth_z : J (x : L) ∈ (center ℝ L).toSubmoduleᗮ := by
      simpa [Pz, hPz0] using Submodule.sub_starProjection_mem_orthogonal
        (K := (center ℝ L).toSubmodule) (J (x : L))
    have hJx_h : J (x : L) ∈ h.toSubmodule := ⟨hJx_orth_z, hJa (x : L) (hhSub_le_a x.2.2)⟩
    have hx_map : (x : L) ∈ h.toSubmodule.map J :=
      ⟨-(J (x : L)), h.toSubmodule.neg_mem hJx_h, by rw [map_neg, hJ.apply_apply, neg_neg]⟩
    exact Subtype.ext (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp x.2.1 _ ⟨x.2.2, hx_map⟩))
  have hT_surj : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro v hv; rw [Submodule.mem_bot]
    have hv_orth_h : ∀ x' ∈ h.toSubmodule, ⟪x', J (v : L)⟫ = 0 := fun x' hx' ↦ by
      have hsplit_h : h₀ ⊔ h₁ = h.toSubmodule :=
        Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
          (inf_le_left : h₀ ≤ h.toSubmodule)
      rw [← hsplit_h] at hx'; obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hx'
      have hJx₀ : J x₀ ∈ h.toSubmodule := by
        obtain ⟨u₀, hu₀, rfl⟩ := hx₀.2; rw [hJ.apply_apply]; exact h.toSubmodule.neg_mem hu₀
      have h0 : ⟪J x₀, (v : L)⟫ = 0 := horth_hz (J x₀) hJx₀ (v : L) v.2.2
      have h1 : ⟪J x₁, (v : L)⟫ = 0 := by
        rw [← inner_starProjection_left (center ℝ L).toSubmodule (J x₁) v.2.2]
        exact hv (T ⟨x₁, hx₁⟩) (LinearMap.mem_range_self T ⟨x₁, hx₁⟩)
      have ha0 := hJ.inner_apply_left x₀ (v : L)
      have ha1 := hJ.inner_apply_left x₁ (v : L)
      rw [inner_add_left]; linarith
    have hJv_a : J (v : L) ∈ a := hJa (v : L) (hcent_le_a v.2.2)
    have hJv_orth_h : J (v : L) ∈ h.toSubmoduleᗮ := fun x' hx' ↦ hv_orth_h x' hx'
    have hJv_z : J (v : L) ∈ (center ℝ L).toSubmodule := by
      rw [← hsup_a] at hJv_a; obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hJv_a
      have hy_orth : y ∈ h.toSubmoduleᗮ := by
        rw [eq_sub_of_add_eq hyz]; exact Submodule.sub_mem _ hJv_orth_h
          fun w hw ↦ horth_hz w hw z hz
      have hy0 : y = 0 := inner_self_eq_zero.mp
        ((Submodule.mem_orthogonal h.toSubmodule y).mp hy_orth y hy)
      rw [← hyz, hy0, zero_add]; exact hz
    have hv_z₀ : (v : L) ∈ z₀ :=
      ⟨v.2.2, ⟨-(J (v : L)), (center ℝ L).toSubmodule.neg_mem hJv_z,
        by rw [map_neg, hJ.apply_apply, neg_neg]⟩⟩
    exact Subtype.ext (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp v.2.1 _ hv_z₀))
  refine ⟨hu_ab, h, hh_ab, hsup_top, horth_hz, horth_hu, horth_zu, hJu,
    ⟨p, ε, f'.comp α.symm.toLinearMap, hf_inj, hf_ne, hεJ, hf_act⟩,
    LinearEquiv.ofBijective T ⟨hT_inj, hT_surj⟩, fun _ ↦ rfl⟩

private lemma isKahler_and_isFlat_of_isOrthogonal
    {J : Module.End ℝ L} (hJ : IsHermitianLieStructure J)
    (hb : IsOrthogonalKahlerFlatNormalForm J) :
    IsKahlerLieStructure J ∧ IsFlatMetricLieAlgebra L := by
  let u := derivedSeries ℝ L 1
  obtain ⟨hu_ab, h, hh_ab, hsup_top, horth_hz, horth_hu, horth_zu, hJu,
    ⟨p, ε, f, hf_inj, hf_ne, hεJ, hf_act⟩, _⟩ := hb
  have hflat : IsFlatMetricLieAlgebra L :=
    isFlatMetricLieAlgebra_iff_bdf.mpr
      ⟨hu_ab, h, hh_ab, hsup_top, horth_hz, horth_hu, horth_zu,
        p, ε, f, hf_inj, hf_ne, hf_act⟩
  have hsup_uorth : h.toSubmodule ⊔ (center ℝ L).toSubmodule = u.toSubmoduleᗮ :=
    sup_center_eq_orthogonal_derivedSeries_one hsup_top horth_hu horth_zu
  have hbr_uorth_u : ∀ x' ∈ u.toSubmoduleᗮ, ∀ y ∈ u, ⁅x', J y⁆ = J ⁅x', y⁆ := by
    have hbr_h : ∀ (x : h) (y : u.toSubmodule),
        ⁅(x : L), J (y : L)⁆ = J ⁅(x : L), (y : L)⁆ := fun x y ↦ by
      have hy_exp : (y : L) = ∑ k : Fin (2 * p), ε.repr y k • (ε k : L) := by
        simpa using congrArg Subtype.val (ε.sum_repr y).symm
      rw [hy_exp, map_sum, lie_sum, lie_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, lie_smul, lie_smul, map_smul]; congr 1
      rcases Nat.even_or_odd' k.1 with ⟨i, hi | hi⟩
      · have hik : k = ⟨2 * i, by omega⟩ := Fin.ext hi
        have hJ0 : J (ε ⟨2 * i, by omega⟩ : L) = (ε ⟨2 * i + 1, by omega⟩ : L) :=
          (hεJ ⟨i, by omega⟩).symm
        rw [hik, hJ0, (hf_act x ⟨i, by omega⟩).2, (hf_act x ⟨i, by omega⟩).1,
          map_smul, ← hJ0, hJ.apply_apply, smul_neg, neg_smul]
      · have hik : k = ⟨2 * i + 1, by omega⟩ := Fin.ext hi
        have hJ0 : (ε ⟨2 * i + 1, by omega⟩ : L) = J (ε ⟨2 * i, by omega⟩ : L) :=
          hεJ ⟨i, by omega⟩
        have hact1 : ⁅(x : L), (ε ⟨2 * i, by omega⟩ : L)⁆ =
            f x ⟨i, by omega⟩ • (ε ⟨2 * i + 1, by omega⟩ : L) := (hf_act x ⟨i, by omega⟩).1
        have hact2 : ⁅(x : L), (ε ⟨2 * i + 1, by omega⟩ : L)⁆ =
            -(f x ⟨i, by omega⟩) • (ε ⟨2 * i, by omega⟩ : L) := (hf_act x ⟨i, by omega⟩).2
        rw [hik, hact2, hJ0, hJ.apply_apply, lie_neg, hact1, map_smul, ← hJ0, neg_smul]
    intro x' hx' y hy
    rw [← hsup_uorth] at hx'; obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
    have hzy : ⁅z, y⁆ = 0 := by rw [← lie_skew]; simp [hz y]
    have hzJy : ⁅z, J y⁆ = 0 := by rw [← lie_skew]; simp [hz (J y)]
    rw [add_lie, hzJy, add_zero, add_lie, hzy, add_zero]; exact hbr_h ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨⟨hJ, fun X Y ↦ ?_⟩, hflat⟩
  let P := u.toSubmoduleᗮ.starProjection
  have hPX : P X ∈ u.toSubmoduleᗮ := Submodule.starProjection_apply_mem _ X
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := u.toSubmodule) Y
  have hJy₂ : J y₂ ∈ u.toSubmoduleᗮ := orthogonal_invariant_of_isHermitian hJ hJu y₂ hy₂
  have hbr_y₂ : ⁅P X, y₂⁆ = 0 :=
    bracket_zero_of_mem_sup_center hh_ab (hsup_uorth.symm ▸ hPX) (hsup_uorth.symm ▸ hy₂)
  have hbr_Jy₂ : ⁅P X, J y₂⁆ = 0 :=
    bracket_zero_of_mem_sup_center hh_ab (hsup_uorth.symm ▸ hPX) (hsup_uorth.symm ▸ hJy₂)
  rw [hflat.metricLeviCivita_eq_bracket_orthogonalProjection,
    hflat.metricLeviCivita_eq_bracket_orthogonalProjection,
    map_add, lie_add, lie_add, hbr_y₂, hbr_Jy₂, add_zero, add_zero]
  exact hbr_uorth_u (P X) hPX y₁ hy₁

/-- **Barberis--Dotti--Fino structure theorem for Kähler flat metric Lie algebras**: for a
Hermitian structure `J` on a finite-dimensional real metric Lie algebra `L`, the following three
conditions are equivalent:
1. `(L, J)` is Kähler and flat (`IsKahlerLieStructure J ∧ IsFlatMetricLieAlgebra L`).
2. `(L, J)` admits the orthogonal Kähler flat normal form
   (`IsOrthogonalKahlerFlatNormalForm J`).
3. `(L, J)` admits the non-orthogonal $J$-isometric complement normal form
   (`IsNonorthogonalKahlerFlatNormalForm J`). -/
theorem isKahler_and_isFlat_tfae {J : Module.End ℝ L} (hJ : IsHermitianLieStructure J) :
    [IsKahlerLieStructure J ∧ IsFlatMetricLieAlgebra L,
      IsOrthogonalKahlerFlatNormalForm J,
      IsNonorthogonalKahlerFlatNormalForm J].TFAE := by
  tfae_have 1 → 3 := fun ⟨hkah, hflat⟩ ↦
    isNonorthogonalKahlerFlatNormalForm_of_isKahler_of_isFlat hJ hkah hflat
  tfae_have 3 → 2 := isOrthogonalKahlerFlatNormalForm_of_isNonorthogonal hJ
  tfae_have 2 → 1 := isKahler_and_isFlat_of_isOrthogonal hJ
  tfae_finish

/-- A finite-dimensional real Hermitian metric Lie algebra `(L, J)` is Kähler and flat if and only
if it admits the orthogonal Barberis--Dotti--Fino Kähler flat normal form. -/
theorem isKahler_and_isFlat_iff_orthogonal_bdf {J : Module.End ℝ L}
    (hJ : IsHermitianLieStructure J) :
    IsKahlerLieStructure J ∧ IsFlatMetricLieAlgebra L ↔ IsOrthogonalKahlerFlatNormalForm J :=
  (isKahler_and_isFlat_tfae hJ).out 1 2

/-- A finite-dimensional real Hermitian metric Lie algebra `(L, J)` is Kähler and flat if and only
if it admits the non-orthogonal $J$-isometric complement Barberis--Dotti--Fino Kähler flat normal
form. -/
theorem isKahler_and_isFlat_iff_nonorthogonal_bdf {J : Module.End ℝ L}
    (hJ : IsHermitianLieStructure J) :
    IsKahlerLieStructure J ∧ IsFlatMetricLieAlgebra L ↔ IsNonorthogonalKahlerFlatNormalForm J :=
  (isKahler_and_isFlat_tfae hJ).out 1 3

end KahlerFlatTheorem

end PaperLib.LieAlgebra
