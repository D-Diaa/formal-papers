module

public import PaperLib.Geometry.HamiltonianCircle.CartanCohomology
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Manifold.GroupAction.TangentRepresentation

import PaperLib.Geometry.IndexTheory.CompactLinearization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Geometry.Symplectic.Darboux.Basis
import TauCeti.Geometry.Symplectic.Manifold.Invariants
import TauCeti.Geometry.Symplectic.WeightDecomposition

/-!
# Symplectic Circle Isotropy Weights, Uniqueness, and Fixed-Point Isolation

Develops equivariant Darboux weight decompositions and canonical sorted isotropy weight tuples
$w(p) \in \mathbb{Z}^n$ at `Circle`-fixed points of smooth symplectic `Circle`-manifolds, their
infinitesimal generator formulas and Sylvester-inertia multiset uniqueness, their compatibility
with symplectic orientation and `TauCeti.HasOrientedRotationWeights`, and the Bochner-linearization
equivalence between isolated fixed points and nonvanishing isotropy weights.

## Main declarations

- `TauCeti.circleTangentRepresentation`, `TauCeti.IsEquivariantDarbouxWeights`,
  `TauCeti.circleIsotropyWeights`, `TauCeti.monotone_circleIsotropyWeights`,
  `TauCeti.exists_isEquivariantDarbouxWeights_circleIsotropyWeights`: `Circle` isotropy
  representation on `T_p M`, equivariant Darboux bases, and canonical sorted weights $w(p)$.
- `TauCeti.IsEquivariantDarbouxWeights.isotropyInfinitesimalEndo_unit_fst`,
  `TauCeti.IsEquivariantDarbouxWeights.isotropyInfinitesimalEndo_unit_snd`,
  `TauCeti.circleIsotropyBilinForm`, `TauCeti.circleIsotropyGenEigenspace`,
  `TauCeti.multiset_eq_of_isEquivariantDarbouxWeights`,
  `TauCeti.eq_circleIsotropyWeights_of_isEquivariantDarbouxWeights`: action of
  `isotropyInfinitesimalEndo`, Sylvester-inertia multiplicities, and multiset/sorted uniqueness.
- `TauCeti.hasOrientedRotationWeights_of_isEquivariantDarbouxWeights_unit`,
  `TauCeti.hasOrientedRotationWeights_of_isEquivariantDarbouxWeights_integral`,
  `TauCeti.hasOrientedRotationWeights_circleIsotropyWeights_unit`,
  `TauCeti.hasOrientedRotationWeights_circleIsotropyWeights_integral`: symplectic orientation of
  equivariant Darboux bases and `HasOrientedRotationWeights` for unit and integral generators.
- `TauCeti.isolated_fixedPoint_iff_circleIsotropyWeights_ne_zero`,
  `TauCeti.discreteTopology_fixedPoints_iff_circleIsotropyWeights_ne_zero`,
  `TauCeti.isClosed_fixedPoints_circle`, `TauCeti.finite_fixedPoints_of_discreteTopology`:
  Bochner-linearization equivalences for isolated fixed points and finiteness on compact manifolds.
-/

@[expose] public section

noncomputable section

open Filter Manifold Module PaperLib.Geometry.Symplectic.HamiltonianCircle QuadraticMap Set
open scoped ContDiff Manifold Topology

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Tangent Isotropy Representation, Equivariant Darboux Bases, and Sorted Weights -/

section CircleTangentRep
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [MulAction Circle M]
  [ContMDiffSMul (𝓡 1) I ∞ Circle M]

variable (I) in
/-- Continuous linear isotropy representation of `Circle` on `TangentSpace I p.1` at a fixed
point `p : MulAction.fixedPoints Circle M`, acting by `g ↦ mfderiv I I (g • ·) p.1`. -/
def circleTangentRepresentation (p : MulAction.fixedPoints Circle M) :
    ContRepresentation ℝ Circle (TangentSpace I p.1) :=
  let hd : ∀ g' ∈ MulAction.stabilizer Circle p.1, MDifferentiableAt I I (fun y : M ↦ g' • y) p.1 :=
    fun g' _ ↦ ((ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (I' := I) (n := ∞) g')
      p.1).mdifferentiableAt (by simp)
  .ofMonoidHom
    { toFun := fun g ↦ tangentRepresentation hd ⟨g, p.2 g⟩
      map_one' := map_one (tangentRepresentation hd)
      map_mul' := fun g₁ g₂ ↦ map_mul (tangentRepresentation hd) ⟨g₁, p.2 g₁⟩ ⟨g₂, p.2 g₂⟩ }

variable (I) in
/-- Definitional unfolding of `TauCeti.circleTangentRepresentation`. -/
theorem circleTangentRepresentation_def (p : MulAction.fixedPoints Circle M) :
    circleTangentRepresentation I p =
      let hd : ∀ g' ∈ MulAction.stabilizer Circle p.1,
          MDifferentiableAt I I (fun y : M ↦ g' • y) p.1 :=
        fun g' _ ↦ ((ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (I' := I) (n := ∞) g')
          p.1).mdifferentiableAt (by simp)
      .ofMonoidHom
        { toFun := fun g ↦ tangentRepresentation hd ⟨g, p.2 g⟩
          map_one' := map_one (tangentRepresentation hd)
          map_mul' := fun g₁ g₂ ↦
            map_mul (tangentRepresentation hd) ⟨g₁, p.2 g₁⟩ ⟨g₂, p.2 g₂⟩ } := rfl

@[simp, grind =]
theorem circleTangentRepresentation_apply (p : MulAction.fixedPoints Circle M) (g : Circle) :
    circleTangentRepresentation I p g = mfderiv I I (fun y : M ↦ g • y) p.1 :=
  tangentRepresentation_apply _ ⟨g, p.2 g⟩

/-- Identification of `TauCeti.circleTangentRepresentation` with `TauCeti.tangentRepresentation` on
`MulAction.stabilizer Circle p.1`. -/
theorem circleTangentRepresentation_eq_tangentRepresentation (p : MulAction.fixedPoints Circle M)
    (hd : ∀ g ∈ MulAction.stabilizer Circle p.1, MDifferentiableAt I I (fun y : M ↦ g • y) p.1)
    (g : Circle) :
    circleTangentRepresentation I p g = tangentRepresentation hd ⟨g, p.2 g⟩ := by
  rw [circleTangentRepresentation_apply, tangentRepresentation_apply]
end CircleTangentRep

section DarbouxWeights
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]

variable (I) in
/-- Continuity of the `Circle` tangent isotropy representation at a fixed point. -/
theorem continuous_circleTangentRepresentation (p : MulAction.fixedPoints Circle M) :
    Continuous (circleTangentRepresentation I p) := by
  have : ContMDiffSMul (𝓡 1) I 1 Circle M :=
    ContMDiffSMul.of_le (I := 𝓡 1) (I' := I) (M := M) ENat.LEInfty.out
  exact (continuous_tangentRepresentation (𝓡 1) fun g' _ ↦
    ((ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (I' := I) (n := ∞) g') p.1).mdifferentiableAt
      (by simp)).comp (continuous_id.subtype_mk fun g ↦ p.2 g)

/-- If the `Circle`-action preserves a nondegenerate two-form `σ`, then
`circleTangentRepresentation` preserves the tangent symplectic form `σ_p` at every fixed point. -/
theorem symplecticFormAt_circleTangentRepresentation {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate)
    (hσ_inv : ∀ g : Circle, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    (p : MulAction.fixedPoints Circle M) (g : Circle) (u v : TangentSpace I p.1) :
    hσ.symplecticFormAt p.1 (circleTangentRepresentation I p g u)
        (circleTangentRepresentation I p g v) = hσ.symplecticFormAt p.1 u v := by
  have : ContMDiffConstSMul I ∞ Circle M := ⟨ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1)⟩
  exact hσ.symplecticFormAt_tangentRepresentation (fun g' _ ↦ hσ_inv g')
    (fun g' _ ↦ ((ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (I' := I) (n := ∞) g')
      p.1).mdifferentiableAt (by simp)) ⟨g, p.2 g⟩ u v

/-- Predicate asserting that `b` is a Darboux basis of `(T_p M, σ_p)` at a `Circle`-fixed point `p`
in which `Circle` acts on the `j`-th symplectic plane `span(b (j, 0), b (j, 1))` by complex rotation
of integer weight `w j`. -/
structure IsEquivariantDarbouxWeights {n : ℕ} {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (p : MulAction.fixedPoints Circle M)
    (b : Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)) (w : Fin n → ℤ) : Prop where
  /-- `b` is a Darboux basis of `(T_p M, σ_p)`. -/
  isDarbouxBasis : (hσ.symplecticFormAt p.1).IsDarbouxBasis b
  /-- Action of `g ∈ Circle` on `q_j = b (j, 0)` with integer weight `w j`. -/
  map_fst : ∀ (g : Circle) (j : Fin n), circleTangentRepresentation I p g (b (j, 0)) =
    ((g ^ w j : Circle) : ℂ).re • b (j, 0) + ((g ^ w j : Circle) : ℂ).im • b (j, 1)
  /-- Action of `g ∈ Circle` on `p_j = b (j, 1)` with integer weight `w j`. -/
  map_snd : ∀ (g : Circle) (j : Fin n), circleTangentRepresentation I p g (b (j, 1)) =
    -((g ^ w j : Circle) : ℂ).im • b (j, 0) + ((g ^ w j : Circle) : ℂ).re • b (j, 1)

@[grind =]
theorem isEquivariantDarbouxWeights_iff {n : ℕ} {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (p : MulAction.fixedPoints Circle M)
    (b : Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)) (w : Fin n → ℤ) :
    IsEquivariantDarbouxWeights hσ p b w ↔ (hσ.symplecticFormAt p.1).IsDarbouxBasis b ∧
      (∀ (g : Circle) (j : Fin n), circleTangentRepresentation I p g (b (j, 0)) =
        ((g ^ w j : Circle) : ℂ).re • b (j, 0) + ((g ^ w j : Circle) : ℂ).im • b (j, 1)) ∧
      (∀ (g : Circle) (j : Fin n), circleTangentRepresentation I p g (b (j, 1)) =
        -((g ^ w j : Circle) : ℂ).im • b (j, 0) + ((g ^ w j : Circle) : ℂ).re • b (j, 1)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Permuting the `n` symplectic planes by `π : Equiv.Perm (Fin n)` permutes the Darboux isotropy
weights by `w ∘ π`. -/
theorem IsEquivariantDarbouxWeights.reindex_perm {n : ℕ} {σ : SmoothTwoForm I M}
    {hσ : σ.IsNondegenerate} {p : MulAction.fixedPoints Circle M}
    {b : Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)} {w : Fin n → ℤ}
    (hb : IsEquivariantDarbouxWeights hσ p b w) (π : Equiv.Perm (Fin n)) :
    IsEquivariantDarbouxWeights hσ p (b.reindex (π.symm.prodCongr (Equiv.refl (Fin 2))))
      (w ∘ π) := by
  refine ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩, fun g j ↦ ?_, fun g j ↦ ?_⟩
  · simpa using hb.isDarbouxBasis.apply_fst_fst (π i) (π j)
  · simpa using hb.isDarbouxBasis.apply_snd_snd (π i) (π j)
  · simp [hb.isDarbouxBasis.apply_fst_snd (π i) (π j), π.injective.eq_iff]
  · simpa using hb.map_fst g (π j)
  · simpa using hb.map_snd g (π j)

section Existence
variable [FiniteDimensional ℝ E]

/-- Existence of an equivariant Darboux basis with nondecreasing integer isotropy weights at every
`Circle`-fixed point of a $2n$-dimensional manifold with a `Circle`-invariant nondegenerate
two-form. -/
theorem exists_isEquivariantDarbouxWeights {n : ℕ} (hdim : finrank ℝ E = 2 * n)
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (hσ_inv : ∀ g : Circle, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    (p : MulAction.fixedPoints Circle M) :
    ∃ (b : Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)) (w : Fin n → ℤ),
      Monotone w ∧ IsEquivariantDarbouxWeights hσ p b w := by
  let : NormedAddCommGroup (TangentSpace I p.1) := inferInstanceAs (NormedAddCommGroup E)
  let : NormedSpace ℝ (TangentSpace I p.1) := inferInstanceAs (NormedSpace ℝ E)
  have : FiniteDimensional ℝ (TangentSpace I p.1) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨m, b₀, χ, hb₀, hact⟩ :=
    (hσ.symplecticFormAt p.1).exists_isDarbouxBasis_forall_apply_eq
      (circleTangentRepresentation I p) (continuous_circleTangentRepresentation I p)
      (symplecticFormAt_circleTangentRepresentation hσ hσ_inv p)
  have hm : m = n := by
    have hcard : finrank ℝ (TangentSpace I p.1) = m * 2 := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using finrank_eq_card_basis b₀
    change finrank ℝ E = m * 2 at hcard; omega
  subst hm
  choose w₀ hw₀ using fun j : Fin m ↦ (χ j).existsUnique_circle_eq_zpow
  have hb₀w : IsEquivariantDarbouxWeights hσ p b₀ w₀ :=
    ⟨hb₀, fun g j ↦ by rw [← (hw₀ j).1 g]; exact (hact g j).1,
      fun g j ↦ by rw [← (hw₀ j).1 g]; exact (hact g j).2⟩
  exact ⟨_, w₀ ∘ Tuple.sort w₀, Tuple.monotone_sort w₀, hb₀w.reindex_perm (Tuple.sort w₀)⟩

/-- Canonical sorted **isotropy weight tuple** $w(p) \in \mathbb{Z}^n$ at a fixed point
$p \in M^{S^1}$ of a smooth `Circle`-action preserving a nondegenerate two-form `σ`. -/
def circleIsotropyWeights {n : ℕ} (hdim : finrank ℝ E = 2 * n)
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (hσ_inv : ∀ g : Circle, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    (p : MulAction.fixedPoints Circle M) : Fin n → ℤ :=
  (exists_isEquivariantDarbouxWeights hdim hσ hσ_inv p).choose_spec.choose

variable {n : ℕ} (hdim : finrank ℝ E = 2 * n) {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
  (hσ_inv : ∀ g : Circle, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)

/-- Definitional unfolding of `TauCeti.circleIsotropyWeights`. -/
theorem circleIsotropyWeights_def (p : MulAction.fixedPoints Circle M) :
    circleIsotropyWeights hdim hσ hσ_inv p =
      (exists_isEquivariantDarbouxWeights hdim hσ hσ_inv p).choose_spec.choose := rfl

/-- The canonical isotropy weight tuple `circleIsotropyWeights` is nondecreasing. -/
theorem monotone_circleIsotropyWeights (p : MulAction.fixedPoints Circle M) :
    Monotone (circleIsotropyWeights hdim hσ hσ_inv p) :=
  (exists_isEquivariantDarbouxWeights hdim hσ hσ_inv p).choose_spec.choose_spec.1

/-- At every fixed point $p \in M^{S^1}$, there exists an equivariant Darboux basis realizing
`circleIsotropyWeights hdim hσ hσ_inv p`. -/
theorem exists_isEquivariantDarbouxWeights_circleIsotropyWeights
    (p : MulAction.fixedPoints Circle M) :
    ∃ b : Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1),
      IsEquivariantDarbouxWeights hσ p b (circleIsotropyWeights hdim hσ hσ_inv p) :=
  ⟨(exists_isEquivariantDarbouxWeights hdim hσ hσ_inv p).choose,
    (exists_isEquivariantDarbouxWeights hdim hσ hσ_inv p).choose_spec.choose_spec.2⟩
end Existence
end DarbouxWeights

/-! ### 2. Infinitesimal Generator, Inertia Multiplicities, and Weight Uniqueness -/

section IntrinsicInfinitesimalDefs
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

section GenEigenspace
variable (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [MulAction Circle M]

/-- Generalized eigenspace $\ker\bigl(L_x(\xi_{\mathrm{unit}})^2 + m^2 \mathrm{id}_{T_x M}\bigr)
\subseteq T_x M$ associated to frequency $m \in \mathbb{N}$. -/
def circleIsotropyGenEigenspace (x : M) (m : ℕ) : Submodule ℝ (TangentSpace I x) :=
  let L := (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator x).toLinearMap
  LinearMap.ker (L.comp L + ((m : ℝ) ^ 2) • LinearMap.id)

/-- Definitional unfolding of `TauCeti.circleIsotropyGenEigenspace`. -/
theorem circleIsotropyGenEigenspace_def (x : M) (m : ℕ) :
    circleIsotropyGenEigenspace I x m = LinearMap.ker
      ((isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator x).toLinearMap.comp
        (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator x).toLinearMap +
        ((m : ℝ) ^ 2) • LinearMap.id) := rfl

@[simp, grind =]
theorem mem_circleIsotropyGenEigenspace_iff {I : ModelWithCorners ℝ E H} {x : M} {m : ℕ}
    (v : TangentSpace I x) : v ∈ circleIsotropyGenEigenspace I x m ↔
      isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator x
        (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator x v) + (m : ℝ) ^ 2 • v = 0 :=
  LinearMap.mem_ker
end GenEigenspace

section BilinForm
variable {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction Circle M]

/-- Intrinsic infinitesimal bilinear form $(u, v) \mapsto -\sigma_x(L_x(\xi_{\mathrm{unit}}) u, v)$
on $T_x M$, used to characterize isotropy weight multiplicities via Sylvester's law of inertia. -/
def circleIsotropyBilinForm {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  -((hσ.symplecticFormAt x).toBilinForm.compl₁₂
    (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator x).toLinearMap LinearMap.id)

/-- Definitional unfolding of `TauCeti.circleIsotropyBilinForm`. -/
theorem circleIsotropyBilinForm_def {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (x : M) :
    circleIsotropyBilinForm hσ x = -((hσ.symplecticFormAt x).toBilinForm.compl₁₂
      (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator x).toLinearMap LinearMap.id) := rfl

@[simp, grind =]
theorem circleIsotropyBilinForm_apply {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (x : M)
    (u v : TangentSpace I x) : circleIsotropyBilinForm hσ x u v =
      -hσ.symplecticFormAt x (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator x u) v := rfl
end BilinForm
end IntrinsicInfinitesimalDefs

private def coordSubspaceEquiv {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis (Fin n × Fin 2) ℝ V) {W : Submodule ℝ V} (P : Fin n → Prop) [DecidablePred P]
    (hW : ∀ v : V, v ∈ W ↔ ∀ idx : Fin n × Fin 2, ¬ P idx.1 → b.repr v idx = 0) :
    W ≃ₗ[ℝ] ({idx : Fin n × Fin 2 // P idx.1} → ℝ) where
  toFun v x := b.repr v.1 x.1
  map_add' u v := by funext x; simp
  map_smul' r v := by funext x; simp
  invFun c := ⟨b.equivFun.symm (fun idx ↦ if h : P idx.1 then c ⟨idx, h⟩ else 0),
    (hW _).mpr fun idx hnot ↦ by rw [← b.equivFun_apply, b.equivFun.apply_symm_apply]; simp [hnot]⟩
  left_inv v := Subtype.ext <| b.equivFun.injective <| funext fun idx ↦ by
    rw [b.equivFun.apply_symm_apply, b.equivFun_apply]
    split_ifs with h
    · rfl
    · exact ((hW v.1).mp v.2 idx h).symm
  right_inv c := funext fun x ↦ by
    change b.repr (b.equivFun.symm (fun idx ↦ if h : P idx.1 then c ⟨idx, h⟩ else 0)) x.1 = c x
    rw [← b.equivFun_apply, b.equivFun.apply_symm_apply]; simp [x.2]

private lemma card_subtype_prod_fin_two {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    Fintype.card {idx : Fin n × Fin 2 // P idx.1} = 2 * (Finset.univ.filter P).card := by
  have heq : {idx : Fin n × Fin 2 // P idx.1} ≃ {j : Fin n // P j} × Fin 2 :=
    ⟨fun x ↦ (⟨x.1.1, x.2⟩, x.1.2), fun y ↦ ⟨(y.1.1, y.2), y.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, mul_comm]

private lemma card_filter_sub_prod {n : ℕ} (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (hQP : ∀ j, Q j → P j) {R : {idx : Fin n × Fin 2 // P idx.1} → Prop} [DecidablePred R]
    (hR : ∀ x : {idx : Fin n × Fin 2 // P idx.1}, R x ↔ Q x.1.1) :
    (Finset.univ.filter R).card = 2 * (Finset.univ.filter Q).card := by
  have hbij : (Finset.univ.filter R).card = Fintype.card {idx : Fin n × Fin 2 // Q idx.1} := by
    rw [← Finset.card_univ]
    exact Finset.card_bij (fun x hx ↦ ⟨x.1, (hR x).mp (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      fun y _ ↦ ⟨⟨y.1, hQP y.1.1 y.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hR _).mpr y.2⟩, rfl⟩
  exact hbij.trans (card_subtype_prod_fin_two Q)

private lemma mulInvariantExp_circleUnitGenerator_eq (t : ℝ) :
    mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleUnitGenerator) = Circle.exp t := by
  have h := lieExp_circleExpGenerator t; rwa [lieExp_eq_mulInvariantExp, map_smul] at h

private lemma circle_exp_zpow (t : ℝ) (k : ℤ) :
    (Circle.exp t) ^ k = Circle.exp ((k : ℝ) * t) := by
  simpa only [Circle.expContinuousMonoidHom_apply, ← ofAdd_zsmul, toAdd_ofAdd, zsmul_eq_mul]
    using (map_zpow Circle.expContinuousMonoidHom (Multiplicative.ofAdd t) k).symm

private lemma re_coe_circle_exp (s : ℝ) : (Circle.exp s : ℂ).re = Real.cos s := by
  simp [Circle.coe_exp, Complex.exp_mul_I, Complex.cos_ofReal_re]

private lemma im_coe_circle_exp (s : ℝ) : (Circle.exp s : ℂ).im = Real.sin s := by
  simp [Circle.coe_exp, Complex.exp_mul_I, Complex.sin_ofReal_re]

section InfinitesimalAndUniqueness
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]

section FixedBasis
variable {n : ℕ} {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
  {p : MulAction.fixedPoints Circle M}
  {b : Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)} {w : Fin n → ℤ}

private lemma exists_hasDerivAt_isotropy_exp (hb : IsEquivariantDarbouxWeights hσ p b w) :
    ∃ L : E →L[ℝ] E,
      HasDerivAt (fun t : ℝ ↦ (mfderiv I I (fun y : M ↦
        mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleUnitGenerator) • y) p.1 : E →L[ℝ] E))
        L 0 ∧ ∀ v : TangentSpace I p.1, L (v : E) =
        ∑ j : Fin n, (w j : ℝ) • (b.repr v (j, 0) • b (j, 1) - b.repr v (j, 1) • b (j, 0)) := by
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let φ : Fin n × Fin 2 → (E →L[ℝ] ℝ) := fun idx ↦ (b.coord idx).toContinuousLinearMap
  let A : Fin n → (E →L[ℝ] E) := fun j ↦
    (φ (j, 0)).smulRight (b (j, 0) : E) + (φ (j, 1)).smulRight (b (j, 1) : E)
  let B : Fin n → (E →L[ℝ] E) := fun j ↦
    (φ (j, 0)).smulRight (b (j, 1) : E) - (φ (j, 1)).smulRight (b (j, 0) : E)
  refine ⟨∑ j : Fin n, (w j : ℝ) • B j, ?_, fun v ↦ ?_⟩
  · have hfun : (fun t : ℝ ↦ (mfderiv I I (fun y : M ↦
          mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleUnitGenerator) • y) p.1 : E →L[ℝ] E))
        = fun t : ℝ ↦ ∑ j : Fin n,
          (Real.cos ((w j : ℝ) * t) • A j + Real.sin ((w j : ℝ) * t) • B j) := by
      funext t; apply ContinuousLinearMap.ext; intro v
      let vT : TangentSpace I p.1 := v; let vE : E := v
      have hrep : (mfderiv I I (fun y : M ↦ Circle.exp t • y) p.1 : E →L[ℝ] E) v =
          circleTangentRepresentation I p (Circle.exp t) vT := by
        rw [circleTangentRepresentation_apply]; rfl
      have hcalc : circleTangentRepresentation I p (Circle.exp t) vT = ∑ j : Fin n,
          ((Real.cos ((w j : ℝ) * t) * b.repr vT (j, 0) -
              Real.sin ((w j : ℝ) * t) * b.repr vT (j, 1)) • b (j, 0) +
            (Real.sin ((w j : ℝ) * t) * b.repr vT (j, 0) +
              Real.cos ((w j : ℝ) * t) * b.repr vT (j, 1)) • b (j, 1)) := by
        conv_lhs => rw [← b.sum_repr vT]
        rw [Fintype.sum_prod_type, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fin.sum_univ_two, map_add, map_smul, map_smul, hb.map_fst, hb.map_snd,
          circle_exp_zpow, re_coe_circle_exp, im_coe_circle_exp]; module
      have hrhs : (∑ j : Fin n,
          (Real.cos ((w j : ℝ) * t) • A j + Real.sin ((w j : ℝ) * t) • B j)) vE = ∑ j : Fin n,
            ((Real.cos ((w j : ℝ) * t) * b.repr vT (j, 0) -
                Real.sin ((w j : ℝ) * t) * b.repr vT (j, 1)) • (b (j, 0) : E) +
              (Real.sin ((w j : ℝ) * t) * b.repr vT (j, 0) +
                Real.cos ((w j : ℝ) * t) * b.repr vT (j, 1)) • (b (j, 1) : E)) := by
        rw [sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (Real.cos (↑(w j) * t) • ((b.repr vT) (j, 0) • (b (j, 0) : E) +
            (b.repr vT) (j, 1) • (b (j, 1) : E)) + Real.sin (↑(w j) * t) •
            ((b.repr vT) (j, 0) • (b (j, 1) : E) - (b.repr vT) (j, 1) • (b (j, 0) : E))) = _
        module
      rw [mulInvariantExp_circleUnitGenerator_eq]; exact hrep.trans (hcalc.trans hrhs.symm)
    rw [hfun]; refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ (w j : ℝ) * t) (w j : ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (w j : ℝ)
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos ((w j : ℝ) * t)) 0 0 := by simpa using hlin.cos
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin ((w j : ℝ) * t)) (w j : ℝ) 0 := by
      simpa using hlin.sin
    simpa using (hcos.smul_const (A j)).fun_add (hsin.smul_const (B j))
  · let vE : E := v
    change (∑ j : Fin n, (w j : ℝ) • B j) vE = _
    rw [sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma isotropyInfinitesimalEndo_unit_apply_eq_sum
    (hb : IsEquivariantDarbouxWeights hσ p b w) (v : TangentSpace I p.1) :
    isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1 v =
      ∑ j : Fin n, (w j : ℝ) • (b.repr v (j, 0) • b (j, 1) - b.repr v (j, 1) • b (j, 0)) := by
  obtain ⟨L, hderiv, hL⟩ := exists_hasDerivAt_isotropy_exp hb
  let F : ℝ → (E →L[ℝ] E) := fun t ↦ mfderiv I I (fun y : M ↦
    mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleUnitGenerator) • y) p.1
  have hdef : (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1 : E →L[ℝ] E) =
      deriv F 0 := isotropyInfinitesimalEndo_def (𝓡 1) I circleUnitGenerator p.1
  change (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1 : E →L[ℝ] E) v = _
  rw [hdef, hderiv.deriv]; exact hL v

/-- In any equivariant Darboux basis `(b, w)` at $p \in M^{S^1}$, $L_p(\xi_{\mathrm{unit}})$ maps
$q_j = b(j, 0)$ to $w_j p_j$. -/
theorem IsEquivariantDarbouxWeights.isotropyInfinitesimalEndo_unit_fst
    (hb : IsEquivariantDarbouxWeights hσ p b w) (j : Fin n) :
    isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1 (b (j, 0)) =
      (w j : ℝ) • b (j, 1) := by
  rw [isotropyInfinitesimalEndo_unit_apply_eq_sum hb, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [Basis.repr_self, Finsupp.single_eq_of_ne (by intro h; exact hkj (Prod.mk.inj h).1),
      Finsupp.single_eq_of_ne (by simp)]; simp
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- In any equivariant Darboux basis `(b, w)` at $p \in M^{S^1}$, $L_p(\xi_{\mathrm{unit}})$ maps
$p_j = b(j, 1)$ to $-w_j q_j$. -/
theorem IsEquivariantDarbouxWeights.isotropyInfinitesimalEndo_unit_snd
    (hb : IsEquivariantDarbouxWeights hσ p b w) (j : Fin n) :
    isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1 (b (j, 1)) =
      -(w j : ℝ) • b (j, 0) := by
  rw [isotropyInfinitesimalEndo_unit_apply_eq_sum hb, Finset.sum_eq_single j]
  · simp [neg_smul]
  · intro k _ hkj
    rw [Basis.repr_self, Finsupp.single_eq_of_ne (by simp),
      Finsupp.single_eq_of_ne (by intro h; exact hkj (Prod.mk.inj h).1)]; simp
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- In any equivariant Darboux basis `(b, w)` at $p \in M^{S^1}$, $L_p(\xi_{\mathbb{Z}})$ maps
$q_j = b(j, 0)$ to $2\pi w_j p_j$. -/
theorem IsEquivariantDarbouxWeights.isotropyInfinitesimalEndo_integral_fst
    (hb : IsEquivariantDarbouxWeights hσ p b w) (j : Fin n) :
    isotropyInfinitesimalEndo (𝓡 1) I circleIntegralGenerator p.1 (b (j, 0)) =
      (2 * Real.pi * (w j : ℝ)) • b (j, 1) := by
  rw [circleIntegralGenerator_def, isotropyInfinitesimalEndo_smul, smul_apply,
    hb.isotropyInfinitesimalEndo_unit_fst, smul_smul]

/-- In any equivariant Darboux basis `(b, w)` at $p \in M^{S^1}$, $L_p(\xi_{\mathbb{Z}})$ maps
$p_j = b(j, 1)$ to $-2\pi w_j q_j$. -/
theorem IsEquivariantDarbouxWeights.isotropyInfinitesimalEndo_integral_snd
    (hb : IsEquivariantDarbouxWeights hσ p b w) (j : Fin n) :
    isotropyInfinitesimalEndo (𝓡 1) I circleIntegralGenerator p.1 (b (j, 1)) =
      -(2 * Real.pi * (w j : ℝ)) • b (j, 0) := by
  rw [circleIntegralGenerator_def, isotropyInfinitesimalEndo_smul, smul_apply,
    hb.isotropyInfinitesimalEndo_unit_snd, neg_smul, smul_neg, smul_smul, neg_smul]

private lemma circleIsotropyBilinForm_basis_apply
    (hb : IsEquivariantDarbouxWeights hσ p b w) (idx₁ idx₂ : Fin n × Fin 2) :
    circleIsotropyBilinForm hσ p.1 (b idx₁) (b idx₂) =
      if idx₁ = idx₂ then (w idx₁.1 : ℝ) else 0 := by
  rcases idx₁ with ⟨j, a⟩; rcases idx₂ with ⟨k, c⟩
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
  · rw [circleIsotropyBilinForm_apply, hb.isotropyInfinitesimalEndo_unit_fst]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hb.isDarbouxBasis.apply_snd_fst,
      Prod.mk.injEq, and_true]; split_ifs <;> ring
  · rw [circleIsotropyBilinForm_apply, hb.isotropyInfinitesimalEndo_unit_fst]
    simp [hb.isDarbouxBasis.apply_snd_snd]
  · rw [circleIsotropyBilinForm_apply, hb.isotropyInfinitesimalEndo_unit_snd]
    simp [hb.isDarbouxBasis.apply_fst_fst]
  · rw [circleIsotropyBilinForm_apply, hb.isotropyInfinitesimalEndo_unit_snd]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hb.isDarbouxBasis.apply_fst_snd,
      Prod.mk.injEq, and_true]; split_ifs <;> ring

/-- Diagonal expansion of `circleIsotropyBilinForm` in any equivariant Darboux basis `(b, w)`. -/
theorem IsEquivariantDarbouxWeights.circleIsotropyBilinForm_eq_sum
    (hb : IsEquivariantDarbouxWeights hσ p b w) (u v : TangentSpace I p.1) :
    circleIsotropyBilinForm hσ p.1 u v = ∑ j : Fin n, (w j : ℝ) *
      (b.repr u (j, 0) * b.repr v (j, 0) + b.repr u (j, 1) * b.repr v (j, 1)) := by
  conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    circleIsotropyBilinForm_basis_apply hb]
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two, Fintype.sum_eq_single (j, (0 : Fin 2)),
    Fintype.sum_eq_single (j, (1 : Fin 2))]
  · simp; ring
  · intro idx hne; simp [hne]
  · intro idx hne; simp [hne]

/-- Symmetry of `circleIsotropyBilinForm` at a fixed point admitting an equivariant Darboux
basis. -/
theorem IsEquivariantDarbouxWeights.isSymm_circleIsotropyBilinForm
    (hb : IsEquivariantDarbouxWeights hσ p b w) : (circleIsotropyBilinForm hσ p.1).IsSymm :=
  ⟨fun u v ↦ by
    rw [hb.circleIsotropyBilinForm_eq_sum, hb.circleIsotropyBilinForm_eq_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩

/-- Quadratic form evaluation $-\sigma_p(L_p(\xi_{\mathrm{unit}}) v, v) =
\sum_{j=0}^{n-1} w_j(v_{q_j}^2 + v_{p_j}^2)$ in any equivariant Darboux basis. -/
theorem IsEquivariantDarbouxWeights.circleIsotropyBilinForm_self
    (hb : IsEquivariantDarbouxWeights hσ p b w) (v : TangentSpace I p.1) :
    circleIsotropyBilinForm hσ p.1 v v =
      ∑ j : Fin n, (w j : ℝ) * ((b.repr v (j, 0)) ^ 2 + (b.repr v (j, 1)) ^ 2) := by
  rw [hb.circleIsotropyBilinForm_eq_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Period-$1$ quadratic form evaluation $-\sigma_p(L_p(\xi_{\mathbb{Z}}) v, v) =
2\pi \sum_{j=0}^{n-1} w_j(v_{q_j}^2 + v_{p_j}^2)$ in any equivariant Darboux basis. -/
theorem IsEquivariantDarbouxWeights.neg_symplecticFormAt_integral_self
    (hb : IsEquivariantDarbouxWeights hσ p b w) (v : TangentSpace I p.1) :
    -hσ.symplecticFormAt p.1
        (isotropyInfinitesimalEndo (𝓡 1) I circleIntegralGenerator p.1 v) v =
      2 * Real.pi * ∑ j : Fin n, (w j : ℝ) * ((b.repr v (j, 0)) ^ 2 + (b.repr v (j, 1)) ^ 2) := by
  have hsmul : -hσ.symplecticFormAt p.1
      ((2 * Real.pi) • isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1 v) v =
      (2 * Real.pi) * circleIsotropyBilinForm hσ p.1 v v := by
    rw [circleIsotropyBilinForm_apply]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [circleIntegralGenerator_def, isotropyInfinitesimalEndo_smul, smul_apply, hsmul,
    hb.circleIsotropyBilinForm_self]

private lemma repr_isotropyInfinitesimalEndo_unit
    (hb : IsEquivariantDarbouxWeights hσ p b w) (v : TangentSpace I p.1) (j : Fin n) :
    b.repr (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1 v) (j, 0) =
        -(w j : ℝ) * b.repr v (j, 1) ∧
      b.repr (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1 v) (j, 1) =
        (w j : ℝ) * b.repr v (j, 0) := by
  refine ⟨?_, ?_⟩
  · rw [← b.coord_apply (j, 0), isotropyInfinitesimalEndo_unit_apply_eq_sum hb, map_sum,
      Finset.sum_eq_single j]
    · simp only [map_smul, map_sub, Basis.coord_apply, Basis.repr_self, smul_eq_mul]; simp
    · intro k _ hkj
      simp only [map_smul, map_sub, Basis.coord_apply, Basis.repr_self, smul_eq_mul]
      rw [Finsupp.single_eq_of_ne (by simp),
        Finsupp.single_eq_of_ne (by intro h; exact hkj (Prod.mk.inj h).1.symm)]; ring
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  · rw [← b.coord_apply (j, 1), isotropyInfinitesimalEndo_unit_apply_eq_sum hb, map_sum,
      Finset.sum_eq_single j]
    · simp only [map_smul, map_sub, Basis.coord_apply, Basis.repr_self, smul_eq_mul]; simp
    · intro k _ hkj
      simp only [map_smul, map_sub, Basis.coord_apply, Basis.repr_self, smul_eq_mul]
      rw [Finsupp.single_eq_of_ne (by intro h; exact hkj (Prod.mk.inj h).1.symm),
        Finsupp.single_eq_of_ne (by simp)]; ring
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

private lemma mem_ker_isotropyInfinitesimalEndo_iff_repr
    (hb : IsEquivariantDarbouxWeights hσ p b w) (v : TangentSpace I p.1) :
    v ∈ LinearMap.ker (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1).toLinearMap ↔
      ∀ idx : Fin n × Fin 2, w idx.1 ≠ 0 → b.repr v idx = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← b.repr.map_eq_zero_iff, Finsupp.ext_iff]
  refine ⟨fun hv ⟨j, a⟩ hj ↦ ?_, fun hv ⟨j, a⟩ ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := repr_isotropyInfinitesimalEndo_unit hb v j
    rw [hv (j, 0), Finsupp.coe_zero, Pi.zero_apply] at h0
    rw [hv (j, 1), Finsupp.coe_zero, Pi.zero_apply] at h1
    have hjR : (w j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases ha with rfl | rfl
    · exact (mul_eq_zero.mp h1.symm).resolve_left hjR
    · exact (mul_eq_zero.mp h0.symm).resolve_left (neg_ne_zero.mpr hjR)
  · obtain ⟨h0, h1⟩ := repr_isotropyInfinitesimalEndo_unit hb v j
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    by_cases hj : w j = 0
    · rcases ha with rfl | rfl <;> simp [h0, h1, hj]
    · rcases ha with rfl | rfl
      · rw [h0, hv (j, 1) hj, mul_zero]
      · rw [h1, hv (j, 0) hj, mul_zero]

/-- Dimension of $\ker L_p(\xi_{\mathrm{unit}})$ equals twice the multiplicity of weight $0$. -/
theorem IsEquivariantDarbouxWeights.finrank_ker_isotropyInfinitesimalEndo
    (hb : IsEquivariantDarbouxWeights hσ p b w) :
    finrank ℝ (LinearMap.ker
        (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1).toLinearMap) =
      2 * (Finset.univ.filter (fun j : Fin n ↦ w j = 0)).card := by
  let e := coordSubspaceEquiv b (fun j ↦ w j = 0) fun v ↦ by
    simpa only [not_not] using mem_ker_isotropyInfinitesimalEndo_iff_repr hb v
  rw [e.finrank_eq, Module.finrank_pi]
  exact card_subtype_prod_fin_two fun j : Fin n ↦ w j = 0

/-- Multiplicity of weight $0$ equals
$\frac{1}{2} \dim_{\mathbb{R}} \ker L_p(\xi_{\mathrm{unit}})$. -/
theorem IsEquivariantDarbouxWeights.card_eq_zero (hb : IsEquivariantDarbouxWeights hσ p b w) :
    (Finset.univ.filter (fun j : Fin n ↦ w j = 0)).card =
      finrank ℝ (LinearMap.ker
        (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1).toLinearMap) / 2 := by
  rw [hb.finrank_ker_isotropyInfinitesimalEndo, Nat.mul_div_right _ two_pos]

private lemma mem_circleIsotropyGenEigenspace_iff_repr
    (hb : IsEquivariantDarbouxWeights hσ p b w) (m : ℕ) (v : TangentSpace I p.1) :
    v ∈ circleIsotropyGenEigenspace I p.1 m ↔
      ∀ idx : Fin n × Fin 2, ¬ (w idx.1 = (m : ℤ) ∨ w idx.1 = -(m : ℤ)) → b.repr v idx = 0 := by
  rw [mem_circleIsotropyGenEigenspace_iff, ← b.repr.map_eq_zero_iff, Finsupp.ext_iff]
  have hsq (idx : Fin n × Fin 2) :
      b.repr (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1
        (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1 v) + (m : ℝ) ^ 2 • v) idx =
      ((m : ℝ) ^ 2 - (w idx.1 : ℝ) ^ 2) * b.repr v idx := by
    rcases idx with ⟨j, a⟩
    obtain ⟨h0_1, h1_1⟩ := repr_isotropyInfinitesimalEndo_unit hb v j
    obtain ⟨h0_2, h1_2⟩ := repr_isotropyInfinitesimalEndo_unit hb
      (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1 v) j
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases ha with rfl | rfl <;> [rw [h0_2, h1_1]; rw [h1_2, h0_1]] <;> ring
  have hcond (j : Fin n) :
      (m : ℝ) ^ 2 - (w j : ℝ) ^ 2 = 0 ↔ w j = (m : ℤ) ∨ w j = -(m : ℤ) := by
    rw [sub_eq_zero, eq_comm, sq_eq_sq_iff_eq_or_eq_neg]; exact_mod_cast Iff.rfl
  refine ⟨fun hv idx hnot ↦ ?_, fun hv idx ↦ ?_⟩
  · have h := hv idx; rw [hsq, Finsupp.coe_zero, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (mt (hcond idx.1).mp hnot)
  · rw [hsq, Finsupp.coe_zero, Pi.zero_apply]
    by_cases h : w idx.1 = (m : ℤ) ∨ w idx.1 = -(m : ℤ)
    · rw [(hcond idx.1).mpr h, zero_mul]
    · rw [hv idx h, mul_zero]

private lemma isometryEquiv_circleIsotropyGenEigenspace
    (hb : IsEquivariantDarbouxWeights hσ p b w) (m : ℕ) :
    QuadraticMap.Equivalent ((circleIsotropyBilinForm hσ p.1).toQuadraticMap.restrict
        (circleIsotropyGenEigenspace I p.1 m))
      (weightedSumSquares ℝ
        (fun x : {idx : Fin n × Fin 2 // w idx.1 = (m : ℤ) ∨ w idx.1 = -(m : ℤ)} ↦
          (w x.1.1 : ℝ))) := by
  let P : Fin n → Prop := fun j ↦ w j = (m : ℤ) ∨ w j = -(m : ℤ)
  let e := coordSubspaceEquiv b P (mem_circleIsotropyGenEigenspace_iff_repr hb m)
  refine ⟨⟨e, fun v ↦ ?_⟩⟩
  rw [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    hb.circleIsotropyBilinForm_self, weightedSumSquares_apply]
  have hzero : (∑ x : {idx : Fin n × Fin 2 // ¬ P idx.1},
      (w x.1.1 : ℝ) * (b.repr v.1 x.1) ^ 2) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      rw [(mem_circleIsotropyGenEigenspace_iff_repr hb m v.1).mp v.2 x.1 x.2]; ring
  have htot :
      (∑ j : Fin n, (w j : ℝ) * ((b.repr v.1 (j, 0)) ^ 2 + (b.repr v.1 (j, 1)) ^ 2)) =
        ∑ idx : Fin n × Fin 2, (w idx.1 : ℝ) * (b.repr v.1 idx) ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fin.sum_univ_two, mul_add]
  rw [htot, ← Fintype.sum_subtype_add_sum_subtype (fun idx : Fin n × Fin 2 ↦ P idx.1)
    (fun idx : Fin n × Fin 2 ↦ (w idx.1 : ℝ) * (b.repr v.1 idx) ^ 2), hzero, add_zero]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, ← _root_.sq]; rfl

/-- For $m > 0$, the positive inertia index of $-\sigma_p(L_p(\xi_{\mathrm{unit}}) \cdot, \cdot)$
on $\ker(L_p(\xi_{\mathrm{unit}})^2 + m^2 \mathrm{id})$ equals twice the multiplicity of $+m$. -/
theorem IsEquivariantDarbouxWeights.sigPos_circleIsotropyGenEigenspace
    (hb : IsEquivariantDarbouxWeights hσ p b w) {m : ℕ} (hm : 0 < m) :
    sigPos ((circleIsotropyBilinForm hσ p.1).toQuadraticMap.restrict
        (circleIsotropyGenEigenspace I p.1 m)) =
      2 * (Finset.univ.filter (fun j : Fin n ↦ w j = (m : ℤ))).card := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares
    (isometryEquiv_circleIsotropyGenEigenspace hb m), Set.ncard_eq_toFinset_card']
  simpa only [Set.toFinset_ofPred] using card_filter_sub_prod
    (fun j ↦ w j = (m : ℤ) ∨ w j = -(m : ℤ)) (fun j ↦ w j = (m : ℤ)) (fun _ ↦ Or.inl)
    fun x ↦ ⟨fun hx ↦ x.2.resolve_right (fun hneg ↦ by
      have : 0 < w x.1.1 := by exact_mod_cast hx
      omega), fun hx ↦ by rw [hx]; exact_mod_cast hm⟩

/-- For $m > 0$, the negative inertia index of $-\sigma_p(L_p(\xi_{\mathrm{unit}}) \cdot, \cdot)$ on
$\ker(L_p(\xi_{\mathrm{unit}})^2 + m^2 \mathrm{id})$ equals twice the multiplicity of $-m$. -/
theorem IsEquivariantDarbouxWeights.sigNeg_circleIsotropyGenEigenspace
    (hb : IsEquivariantDarbouxWeights hσ p b w) {m : ℕ} (hm : 0 < m) :
    sigNeg ((circleIsotropyBilinForm hσ p.1).toQuadraticMap.restrict
        (circleIsotropyGenEigenspace I p.1 m)) =
      2 * (Finset.univ.filter (fun j : Fin n ↦ w j = -(m : ℤ))).card := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares
    (isometryEquiv_circleIsotropyGenEigenspace hb m), Set.ncard_eq_toFinset_card']
  simpa only [Set.toFinset_ofPred] using card_filter_sub_prod
    (fun j ↦ w j = (m : ℤ) ∨ w j = -(m : ℤ)) (fun j ↦ w j = -(m : ℤ)) (fun _ ↦ Or.inr)
    fun x ↦ ⟨fun hx ↦ x.2.resolve_left (fun hpos ↦ by
      have : w x.1.1 < 0 := by exact_mod_cast hx
      omega), fun hx ↦ by rw [hx]; exact_mod_cast (by omega : -(m : ℤ) < 0)⟩

/-- Multiplicity of $+m$ ($m > 0$) equals half the positive inertia index on
$\ker(L_p(\xi_{\mathrm{unit}})^2 + m^2 \mathrm{id})$. -/
theorem IsEquivariantDarbouxWeights.card_pos_nat
    (hb : IsEquivariantDarbouxWeights hσ p b w) {m : ℕ} (hm : 0 < m) :
    (Finset.univ.filter (fun j : Fin n ↦ w j = (m : ℤ))).card =
      sigPos ((circleIsotropyBilinForm hσ p.1).toQuadraticMap.restrict
        (circleIsotropyGenEigenspace I p.1 m)) / 2 := by
  rw [hb.sigPos_circleIsotropyGenEigenspace hm, Nat.mul_div_right _ two_pos]

/-- Multiplicity of $-m$ ($m > 0$) equals half the negative inertia index on
$\ker(L_p(\xi_{\mathrm{unit}})^2 + m^2 \mathrm{id})$. -/
theorem IsEquivariantDarbouxWeights.card_neg_nat
    (hb : IsEquivariantDarbouxWeights hσ p b w) {m : ℕ} (hm : 0 < m) :
    (Finset.univ.filter (fun j : Fin n ↦ w j = -(m : ℤ))).card =
      sigNeg ((circleIsotropyBilinForm hσ p.1).toQuadraticMap.restrict
        (circleIsotropyGenEigenspace I p.1 m)) / 2 := by
  rw [hb.sigNeg_circleIsotropyGenEigenspace hm, Nat.mul_div_right _ two_pos]

private lemma isometryEquiv_circleIsotropyBilinForm (hb : IsEquivariantDarbouxWeights hσ p b w) :
    QuadraticMap.Equivalent (circleIsotropyBilinForm hσ p.1).toQuadraticMap
      (weightedSumSquares ℝ (fun idx : Fin n × Fin 2 ↦ (w idx.1 : ℝ))) :=
  ⟨⟨b.equivFun, fun v ↦ by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hb.circleIsotropyBilinForm_self,
      weightedSumSquares_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Fin.sum_univ_two]; simp [Basis.equivFun_apply, smul_eq_mul, _root_.sq, mul_add]⟩⟩

/-- Positive inertia index of `circleIsotropyBilinForm` on $T_p M$ equals
$2 \cdot \#\{j \mid w_j > 0\}$. -/
theorem IsEquivariantDarbouxWeights.sigPos_circleIsotropyBilinForm
    (hb : IsEquivariantDarbouxWeights hσ p b w) :
    sigPos (circleIsotropyBilinForm hσ p.1).toQuadraticMap =
      2 * (Finset.univ.filter (fun j : Fin n ↦ 0 < w j)).card := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares
    (isometryEquiv_circleIsotropyBilinForm hb), Set.ncard_eq_toFinset_card']
  have hset : (Set.toFinset {idx : Fin n × Fin 2 | 0 < (w idx.1 : ℝ)}).card =
      Fintype.card {idx : Fin n × Fin 2 // 0 < w idx.1} := by
    rw [Fintype.card_subtype]; congr 1; ext idx; simp
  exact hset.trans (card_subtype_prod_fin_two fun j : Fin n ↦ 0 < w j)

/-- Negative inertia index of `circleIsotropyBilinForm` on $T_p M$ equals
$2 \cdot \#\{j \mid w_j < 0\}$. -/
theorem IsEquivariantDarbouxWeights.sigNeg_circleIsotropyBilinForm
    (hb : IsEquivariantDarbouxWeights hσ p b w) :
    sigNeg (circleIsotropyBilinForm hσ p.1).toQuadraticMap =
      2 * (Finset.univ.filter (fun j : Fin n ↦ w j < 0)).card := by
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares
    (isometryEquiv_circleIsotropyBilinForm hb), Set.ncard_eq_toFinset_card']
  have hset : (Set.toFinset {idx : Fin n × Fin 2 | (w idx.1 : ℝ) < 0}).card =
      Fintype.card {idx : Fin n × Fin 2 // w idx.1 < 0} := by
    rw [Fintype.card_subtype]; congr 1; ext idx; simp
  exact hset.trans (card_subtype_prod_fin_two fun j : Fin n ↦ w j < 0)
end FixedBasis

section Uniqueness
variable {n : ℕ} {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
  {p : MulAction.fixedPoints Circle M}
  {b₁ b₂ : Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)} {w₁ w₂ : Fin n → ℤ}

/-- Any two equivariant Darboux weight tuples at $p \in M^{S^1}$ assign the same multiplicity to
every integer weight $z \in \mathbb{Z}$. -/
theorem card_filter_eq_of_isEquivariantDarbouxWeights
    (hb₁ : IsEquivariantDarbouxWeights hσ p b₁ w₁)
    (hb₂ : IsEquivariantDarbouxWeights hσ p b₂ w₂) (z : ℤ) :
    (Finset.univ.filter (fun j : Fin n ↦ w₁ j = z)).card =
      (Finset.univ.filter (fun j : Fin n ↦ w₂ j = z)).card := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hm : 0 < z.natAbs := Int.natAbs_pos.mpr hz.ne
    rw [show z = -(z.natAbs : ℤ) by omega, hb₁.card_neg_nat hm, hb₂.card_neg_nat hm]
  · rw [hb₁.card_eq_zero, hb₂.card_eq_zero]
  · have hm : 0 < z.natAbs := Int.natAbs_pos.mpr hz.ne'
    rw [← Int.natAbs_of_nonneg hz.le, hb₁.card_pos_nat hm, hb₂.card_pos_nat hm]

/-- **Canonical multiset uniqueness of Darboux isotropy weights** (`Finset.univ.val.map`
formulation). -/
theorem multiset_map_univ_eq_of_isEquivariantDarbouxWeights
    (hb₁ : IsEquivariantDarbouxWeights hσ p b₁ w₁)
    (hb₂ : IsEquivariantDarbouxWeights hσ p b₂ w₂) :
    Finset.univ.val.map w₁ = Finset.univ.val.map w₂ :=
  Multiset.ext.mpr fun z ↦ by
    rw [Multiset.count_map, Multiset.count_map, ← Finset.filter_val, ← Finset.filter_val,
      ← Finset.card_def, ← Finset.card_def]
    simp_rw [eq_comm (a := z)]; exact card_filter_eq_of_isEquivariantDarbouxWeights hb₁ hb₂ z

/-- **Canonical multiset uniqueness of Darboux isotropy weights** (`List.ofFn` formulation). -/
theorem multiset_eq_of_isEquivariantDarbouxWeights
    (hb₁ : IsEquivariantDarbouxWeights hσ p b₁ w₁)
    (hb₂ : IsEquivariantDarbouxWeights hσ p b₂ w₂) :
    Multiset.ofList (List.ofFn w₁) = Multiset.ofList (List.ofFn w₂) := by
  have hmap (w : Fin n → ℤ) : Multiset.ofList (List.ofFn w) = Finset.univ.val.map w := by
    rw [List.ofFn_eq_map, ← Multiset.map_coe]
    exact congrArg (Multiset.map w) (Multiset.ext.mpr fun j ↦ by simp)
  rw [hmap w₁, hmap w₂]; exact multiset_map_univ_eq_of_isEquivariantDarbouxWeights hb₁ hb₂

/-- Any two nondecreasing equivariant Darboux weight tuples at $p \in M^{S^1}$ are equal. -/
theorem eq_of_monotone_of_isEquivariantDarbouxWeights
    (hb₁ : IsEquivariantDarbouxWeights hσ p b₁ w₁)
    (hb₂ : IsEquivariantDarbouxWeights hσ p b₂ w₂)
    (hw₁ : Monotone w₁) (hw₂ : Monotone w₂) : w₁ = w₂ :=
  List.ofFn_injective <|
    (Multiset.coe_eq_coe.mp (multiset_eq_of_isEquivariantDarbouxWeights hb₁ hb₂)).eq_of_pairwise'
      hw₁.sortedLE_ofFn.pairwise hw₂.sortedLE_ofFn.pairwise
end Uniqueness

section SortedUniqueness
variable [FiniteDimensional ℝ E] {n : ℕ} (hdim : finrank ℝ E = 2 * n)
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
  (hσ_inv : ∀ g : Circle, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
  {p : MulAction.fixedPoints Circle M}
  {b : Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)} {w : Fin n → ℤ}

/-- **Canonical sorted uniqueness**: every nondecreasing equivariant Darboux weight tuple at
$p \in M^{S^1}$ equals `circleIsotropyWeights hdim hσ hσ_inv p`. -/
theorem eq_circleIsotropyWeights_of_isEquivariantDarbouxWeights
    (hb : IsEquivariantDarbouxWeights hσ p b w) (hw : Monotone w) :
    w = circleIsotropyWeights hdim hσ hσ_inv p := by
  obtain ⟨_, hb₀⟩ := exists_isEquivariantDarbouxWeights_circleIsotropyWeights hdim hσ hσ_inv p
  exact eq_of_monotone_of_isEquivariantDarbouxWeights hb hb₀ hw
    (monotone_circleIsotropyWeights hdim hσ hσ_inv p)

/-- Sorting any equivariant Darboux weight tuple `w` by `Tuple.sort w` recovers
`circleIsotropyWeights hdim hσ hσ_inv p`. -/
theorem comp_sort_eq_circleIsotropyWeights_of_isEquivariantDarbouxWeights
    (hb : IsEquivariantDarbouxWeights hσ p b w) :
    w ∘ Tuple.sort w = circleIsotropyWeights hdim hσ hσ_inv p :=
  eq_circleIsotropyWeights_of_isEquivariantDarbouxWeights hdim hσ_inv
    (hb.reindex_perm (Tuple.sort w)) (Tuple.monotone_sort w)
end SortedUniqueness
end InfinitesimalAndUniqueness

/-! ### 3. Symplectic Orientation and `HasOrientedRotationWeights` -/

section OrientedRotationWeights
private lemma val_interleaved {n : ℕ} (i : Fin n) (a : Fin 2) :
    ((finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)) (i, a)) : ℕ) = a.1 + 2 * i.1 := rfl

private lemma rotationSkewMatrix_interleaved_apply {R : Type*} [Neg R] [Zero R] :
    ∀ {n : ℕ} (w : Fin n → R) (i j : Fin n) (a c : Fin 2),
      rotationSkewMatrix w
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)) (i, a))
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)) (j, c)) =
      if i = j then
        if (a : ℕ) = 0 ∧ (c : ℕ) = 1 then w i else if (a : ℕ) = 1 ∧ (c : ℕ) = 0 then -w i else 0
      else 0
  | 0, _, i, _, _, _ => i.elim0
  | n + 1, w, i, j, a, c => by
    rw [rotationSkewMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
    set r' := (finCongr (show 2 * (1 + n) = 2 * (n + 1) by omega)).symm
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm (n + 1) 2)) (i, a))
    set s' := (finCongr (show 2 * (1 + n) = 2 * (n + 1) by omega)).symm
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm (n + 1) 2)) (j, c))
    have hri : (r' : ℕ) = a.1 + 2 * i.1 := val_interleaved i a
    have hrj : (s' : ℕ) = c.1 + 2 * j.1 := val_interleaved j c
    rw [Matrix.blockDiagEven_apply]
    cases i using Fin.cases with
    | zero =>
      have ha : (r' : ℕ) < 2 * 1 := by rw [hri]; simp [a.2]
      cases j using Fin.cases with
      | zero => simp [rotationSkewBlock_apply, hri, hrj, a.2, c.2]
      | succ j' =>
        have hc : ¬ ((s' : ℕ) < 2 * 1) := by rw [hrj, Fin.val_succ]; omega
        have hne : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
        simp only [ha, hc, ↓reduceDIte, hne, ↓reduceIte]
    | succ i' =>
      have ha : ¬ ((r' : ℕ) < 2 * 1) := by rw [hri, Fin.val_succ]; omega
      cases j using Fin.cases with
      | zero =>
        have hc : (s' : ℕ) < 2 * 1 := by rw [hrj]; simp [c.2]
        simp only [ha, hc, ↓reduceDIte, Fin.succ_ne_zero, ↓reduceIte]
      | succ j' =>
        have hc : ¬ ((s' : ℕ) < 2 * 1) := by rw [hrj, Fin.val_succ]; omega
        simp only [ha, hc, ↓reduceDIte, Fin.succ_inj]
        have hi_eq : (⟨(r' : ℕ) - 2 * 1, by omega⟩ : Fin (2 * n)) =
            finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)) (i', a) := by
          apply Fin.ext; rw [Fin.val_mk, val_interleaved, hri, Fin.val_succ]; omega
        have hj_eq : (⟨(s' : ℕ) - 2 * 1, by omega⟩ : Fin (2 * n)) =
            finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)) (j', c) := by
          apply Fin.ext; rw [Fin.val_mk, val_interleaved, hrj, Fin.val_succ]; omega
        rw [hi_eq, hj_eq]
        exact rotationSkewMatrix_interleaved_apply (fun k : Fin n ↦ w k.succ) i' j' a c

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]

/-- In the interleaved basis $b' = (q_1, p_1, \dots, q_n, p_n)$ of an equivariant Darboux basis
`(b, w)`, the matrix of $-L_p(\xi_{\mathrm{unit}})$ is `rotationSkewMatrix (fun j ↦ (w j : ℝ))`. -/
theorem IsEquivariantDarbouxWeights.toMatrix_neg_isotropyInfinitesimalEndo_unit {n : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {p : MulAction.fixedPoints Circle M}
    {b : Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)} {w : Fin n → ℤ}
    (hb : IsEquivariantDarbouxWeights hσ p b w) :
    let b' := b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))
    LinearMap.toMatrix b' b'
      (-(isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1).toLinearMap) =
      rotationSkewMatrix (fun j ↦ (w j : ℝ)) := by
  intro b'; let e := finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)); ext r s
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective r; obtain ⟨⟨j, c⟩, rfl⟩ := e.surjective s
  rw [rotationSkewMatrix_interleaved_apply (fun k ↦ (w k : ℝ)) i j a c]
  simp only [b', e, LinearMap.toMatrix_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
    Basis.reindex_apply, Equiv.symm_apply_apply, Basis.repr_reindex_apply, map_neg,
    Finsupp.coe_neg, Pi.neg_apply]
  have hc01 : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  have ha01 : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases hc01 with rfl | rfl
  · rw [hb.isotropyInfinitesimalEndo_unit_fst, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      Basis.repr_self, smul_eq_mul]
    rcases ha01 with rfl | rfl
    · simp
    · by_cases hij : i = j
      · subst hij; simp
      · rw [Finsupp.single_eq_of_ne (by intro h; exact hij (Prod.mk.inj h).1)]; simp [hij]
  · rw [hb.isotropyInfinitesimalEndo_unit_snd, neg_smul, map_neg, map_smul, Finsupp.coe_neg,
      Pi.neg_apply, neg_neg, Finsupp.coe_smul, Pi.smul_apply, Basis.repr_self, smul_eq_mul]
    rcases ha01 with rfl | rfl
    · by_cases hij : i = j
      · subst hij; simp
      · rw [Finsupp.single_eq_of_ne (by intro h; exact hij (Prod.mk.inj h).1)]; simp [hij]
    · simp

variable [FiniteDimensional ℝ E]

/-- Every equivariant Darboux basis `(b, w)` at $p \in M^{S^1}$, listed in interleaved order
$(q_1, p_1, \dots, q_n, p_n)$, induces the symplectic orientation `(hσ.volumeOrientation hdim)`. -/
theorem IsEquivariantDarbouxWeights.orientation_reindex_eq_volumeOrientation {n : ℕ}
    (hdim : finrank ℝ E = 2 * n) {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {p : MulAction.fixedPoints Circle M}
    {b : Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)} {w : Fin n → ℤ}
    (hb : IsEquivariantDarbouxWeights hσ p b w) :
    (b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))).orientation =
      (hσ.volumeOrientation hdim).orientationAt p.1 := by
  rw [hσ.orientation_eq_orientationAt_volumeOrientation_iff hdim,
    hσ.volumeForm_apply_reindex hb.isDarbouxBasis]
  exact one_pos

/-- Any equivariant Darboux weight tuple `(b, w)` at $p \in M^{S^1}$ witnesses
`HasOrientedRotationWeights` for `circleUnitGenerator` and `hσ.volumeOrientation hdim`. -/
theorem hasOrientedRotationWeights_of_isEquivariantDarbouxWeights_unit {n : ℕ}
    (hdim : finrank ℝ E = 2 * n) {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {p : MulAction.fixedPoints Circle M}
    {b : Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)} {w : Fin n → ℤ}
    (hb : IsEquivariantDarbouxWeights hσ p b w) :
    HasOrientedRotationWeights (𝓡 1) I (hσ.volumeOrientation hdim) circleUnitGenerator p.1
      (fun j ↦ (w j : ℝ)) :=
  ⟨fundamentalVectorField_eq_zero_of_forall_smul_eq (I := 𝓡 1) p.2 circleUnitGenerator,
    b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))),
    hb.orientation_reindex_eq_volumeOrientation hdim,
    hb.toMatrix_neg_isotropyInfinitesimalEndo_unit⟩

/-- Any equivariant Darboux weight tuple `(b, w)` at $p \in M^{S^1}$ witnesses
`HasOrientedRotationWeights` for `circleIntegralGenerator` with scaled weights $2\pi w_j$. -/
theorem hasOrientedRotationWeights_of_isEquivariantDarbouxWeights_integral {n : ℕ}
    (hdim : finrank ℝ E = 2 * n) {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
    {p : MulAction.fixedPoints Circle M}
    {b : Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)} {w : Fin n → ℤ}
    (hb : IsEquivariantDarbouxWeights hσ p b w) :
    HasOrientedRotationWeights (𝓡 1) I (hσ.volumeOrientation hdim) circleIntegralGenerator p.1
      (fun j ↦ (2 * Real.pi) * (w j : ℝ)) := by
  rw [circleIntegralGenerator_def]
  exact HasOrientedRotationWeights.smul (𝓡 1) I
    (hasOrientedRotationWeights_of_isEquivariantDarbouxWeights_unit hdim hb) (2 * Real.pi)

/-- At every $p \in M^{S^1}$, `circleIsotropyWeights` furnishes oriented rotation weights for
`circleUnitGenerator` relative to `hσ.volumeOrientation hdim`. -/
theorem hasOrientedRotationWeights_circleIsotropyWeights_unit {n : ℕ}
    (hdim : finrank ℝ E = 2 * n) {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (hσ_inv : ∀ g : Circle, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    (p : MulAction.fixedPoints Circle M) :
    HasOrientedRotationWeights (𝓡 1) I (hσ.volumeOrientation hdim) circleUnitGenerator p.1
      (fun j ↦ (circleIsotropyWeights hdim hσ hσ_inv p j : ℝ)) := by
  obtain ⟨_, hb⟩ := exists_isEquivariantDarbouxWeights_circleIsotropyWeights hdim hσ hσ_inv p
  exact hasOrientedRotationWeights_of_isEquivariantDarbouxWeights_unit hdim hb

/-- At every $p \in M^{S^1}$, `2 * Real.pi * circleIsotropyWeights` furnishes oriented rotation
weights for `circleIntegralGenerator` relative to `hσ.volumeOrientation hdim`. -/
theorem hasOrientedRotationWeights_circleIsotropyWeights_integral {n : ℕ}
    (hdim : finrank ℝ E = 2 * n) {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (hσ_inv : ∀ g : Circle, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    (p : MulAction.fixedPoints Circle M) :
    HasOrientedRotationWeights (𝓡 1) I (hσ.volumeOrientation hdim) circleIntegralGenerator p.1
      (fun j ↦ (2 * Real.pi) * (circleIsotropyWeights hdim hσ hσ_inv p j : ℝ)) := by
  obtain ⟨_, hb⟩ := exists_isEquivariantDarbouxWeights_circleIsotropyWeights hdim hσ hσ_inv p
  exact hasOrientedRotationWeights_of_isEquivariantDarbouxWeights_integral hdim hb
end OrientedRotationWeights

/-! ### 4. Isolated Fixed Points and Nonzero Isotropy Weights via Bochner Linearization -/

section IsolatedFixedPoints
section AlgebraicInvariants
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [MulAction Circle M]
  [ContMDiffSMul (𝓡 1) I ∞ Circle M]

/-- The `MulAction.stabilizer Circle p.1`-invariant subspace of `tangentRepresentation` at a
`Circle`-fixed point coincides with the `Circle`-invariant subspace of
`circleTangentRepresentation`. -/
theorem invariants_tangentRepresentation_eq_invariants_circleTangentRepresentation
    (p : MulAction.fixedPoints Circle M)
    (hd : ∀ g ∈ MulAction.stabilizer Circle p.1, MDifferentiableAt I I (fun y : M ↦ g • y) p.1) :
    (tangentRepresentation hd).toRepresentation.invariants =
      (circleTangentRepresentation I p).toRepresentation.invariants := by
  ext v
  simp only [Representation.mem_invariants, ContRepresentation.toRepresentation_apply,
    tangentRepresentation_apply, circleTangentRepresentation_apply]
  exact ⟨fun h g ↦ h ⟨g, p.2 g⟩, fun h g ↦ h g.1⟩

section SmoothAlgebraic
variable [IsManifold I ∞ M]

/-- In the presence of an equivariant Darboux basis `(b, w)`, the `Circle`-invariant tangent
subspace at $p \in M^{S^1}$ equals $\ker L_p(\xi_{\mathrm{unit}})$. -/
theorem IsEquivariantDarbouxWeights.invariants_eq_ker_isotropyInfinitesimalEndo {n : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {p : MulAction.fixedPoints Circle M}
    {b : Basis (Fin n × Fin 2) ℝ (TangentSpace I p.1)} {w : Fin n → ℤ}
    (hb : IsEquivariantDarbouxWeights hσ p b w) :
    (circleTangentRepresentation I p).toRepresentation.invariants =
      LinearMap.ker (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1).toLinearMap := by
  obtain ⟨L, hderiv, _⟩ := exists_hasDerivAt_isotropy_exp hb
  ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    let vE : E := v
    let F : ℝ → (E →L[ℝ] E) := fun t ↦ mfderiv I I (fun y : M ↦
      mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circleUnitGenerator) • y) p.1
    have hd := (ContinuousLinearMap.apply ℝ E vE).hasFDerivAt.comp_hasDerivAt 0 hderiv
    have hconst : (ContinuousLinearMap.apply ℝ E vE ∘ F) = fun _ : ℝ ↦ vE := funext fun t ↦ by
      rw [Function.comp_apply, ContinuousLinearMap.apply_apply]
      have hrep : F t vE = circleTangentRepresentation I p (Circle.exp t) v := by
        dsimp only [F]
        rw [mulInvariantExp_circleUnitGenerator_eq, circleTangentRepresentation_apply]; rfl
      exact hrep.trans ((Representation.mem_invariants _ v).mp hv (Circle.exp t))
    have hdef : (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1 : E →L[ℝ] E) =
        deriv F 0 := isotropyInfinitesimalEndo_def (𝓡 1) I circleUnitGenerator p.1
    change (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1 : E →L[ℝ] E) vE = 0
    rw [hdef, hderiv.deriv]; rw [hconst] at hd; exact hd.unique (hasDerivAt_const 0 vE)
  · have hrepr := (mem_ker_isotropyInfinitesimalEndo_iff_repr hb v).mp hv
    rw [Representation.mem_invariants]; intro g
    change circleTangentRepresentation I p g v = v
    conv_lhs => rw [← b.sum_repr v]
    conv_rhs => rw [← b.sum_repr v]
    rw [map_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two, map_smul, map_smul]
    by_cases hj : w j = 0
    · rw [hb.map_fst, hb.map_snd, hj]; simp
    · simp [hrepr (j, 0) hj, hrepr (j, 1) hj]

section FiniteDimAlgebraic
variable [FiniteDimensional ℝ E]

/-- At any $p \in M^{S^1}$ on a $2n$-manifold with `Circle`-invariant nondegenerate two-form `σ`,
the `Circle`-fixed tangent subspace equals $\ker L_p(\xi_{\mathrm{unit}})$. -/
theorem invariants_circleTangentRepresentation_eq_ker {n : ℕ} (hdim : finrank ℝ E = 2 * n)
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (hσ_inv : ∀ g : Circle, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    (p : MulAction.fixedPoints Circle M) :
    (circleTangentRepresentation I p).toRepresentation.invariants =
      LinearMap.ker (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1).toLinearMap := by
  obtain ⟨_, hb⟩ := exists_isEquivariantDarbouxWeights_circleIsotropyWeights hdim hσ hσ_inv p
  exact hb.invariants_eq_ker_isotropyInfinitesimalEndo

variable {n : ℕ} (hdim : finrank ℝ E = 2 * n) {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
  (hσ_inv : ∀ g : Circle, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)

/-- $\ker L_p(\xi_{\mathrm{unit}}) = \bot$ if and only if all isotropy weights at `p` are
nonzero. -/
theorem ker_isotropyInfinitesimalEndo_eq_bot_iff_circleIsotropyWeights_ne_zero
    (p : MulAction.fixedPoints Circle M) :
    LinearMap.ker (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1).toLinearMap = ⊥ ↔
      ∀ j : Fin n, circleIsotropyWeights hdim hσ hσ_inv p j ≠ 0 := by
  obtain ⟨_, hb⟩ := exists_isEquivariantDarbouxWeights_circleIsotropyWeights hdim hσ hσ_inv p
  have : FiniteDimensional ℝ (TangentSpace I p.1) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [Submodule.finrank_eq_zero.symm, hb.finrank_ker_isotropyInfinitesimalEndo, mul_eq_zero,
    or_iff_right two_ne_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

/-- The `Circle`-invariant tangent subspace at `p` is trivial if and only if all isotropy weights
at `p` are nonzero. -/
theorem invariants_circleTangentRepresentation_eq_bot_iff_circleIsotropyWeights_ne_zero
    (p : MulAction.fixedPoints Circle M) :
    (circleTangentRepresentation I p).toRepresentation.invariants = ⊥ ↔
      ∀ j : Fin n, circleIsotropyWeights hdim hσ hσ_inv p j ≠ 0 := by
  rw [invariants_circleTangentRepresentation_eq_ker hdim hσ hσ_inv p,
    ker_isotropyInfinitesimalEndo_eq_bot_iff_circleIsotropyWeights_ne_zero]
end FiniteDimAlgebraic
end SmoothAlgebraic
end AlgebraicInvariants

section ClosedAndFinite
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [MulAction Circle M] [T2Space M]

/-- On a Hausdorff smooth `Circle`-manifold, the fixed-point locus $M^{S^1}$ is closed. -/
theorem isClosed_fixedPoints_circle (I : ModelWithCorners ℝ E H)
    [ContMDiffSMul (𝓡 1) I ∞ Circle M] : IsClosed (MulAction.fixedPoints Circle M) := by
  have heq : MulAction.fixedPoints Circle M = ⋂ g : Circle, {x : M | g • x = x} := by
    ext x; simp [MulAction.mem_fixedPoints]
  rw [heq]; exact isClosed_iInter fun g ↦
    isClosed_eq (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (I' := I) (n := ∞) g).continuous
      continuous_id

/-- On a compact Hausdorff smooth `Circle`-manifold, if $M^{S^1}$ carries the discrete topology,
then $M^{S^1}$ is finite. -/
theorem finite_fixedPoints_of_discreteTopology (I : ModelWithCorners ℝ E H)
    [ContMDiffSMul (𝓡 1) I ∞ Circle M] [CompactSpace M]
    (hdisc : DiscreteTopology (MulAction.fixedPoints Circle M)) :
    Finite (MulAction.fixedPoints Circle M) := by
  have : CompactSpace (MulAction.fixedPoints Circle M) :=
    isCompact_iff_compactSpace.mp (isClosed_fixedPoints_circle I).isCompact
  exact finite_of_compact_of_discrete
end ClosedAndFinite

section BochnerIsolation
private lemma mem_expSubgroup_circleUnitGenerator (g : Circle) :
    g ∈ expSubgroup (𝓡 1) circleUnitGenerator := by
  rw [← Circle.exp_arg g, ← mulInvariantExp_circleUnitGenerator_eq]
  exact mem_expSubgroup_exp (𝓡 1) circleUnitGenerator (Complex.arg g)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [MulAction Circle M] [ContMDiffSMul (𝓡 1) I ∞ Circle M]

/-- On a boundaryless Hausdorff smooth `Circle`-manifold, zeros of $X_{\mathrm{unit}}$ coincide
with `Circle`-fixed points. -/
theorem fundamentalVectorField_circleUnitGenerator_eq_zero_iff (x : M) :
    fundamentalVectorField I circleUnitGenerator x = 0 ↔ x ∈ MulAction.fixedPoints Circle M :=
  ⟨fun hx g ↦ expSubgroup_fixes_zero (𝓡 1) circleUnitGenerator hx
    ⟨g, mem_expSubgroup_circleUnitGenerator g⟩,
    fun hx ↦ fundamentalVectorField_eq_zero_of_forall_smul_eq (I := 𝓡 1) hx circleUnitGenerator⟩

/-- On a boundaryless Hausdorff smooth `Circle`-manifold, zeros of $X_{\mathbb{Z}}$ coincide with
`Circle`-fixed points. -/
theorem fundamentalVectorField_circleIntegralGenerator_eq_zero_iff (x : M) :
    fundamentalVectorField I circleIntegralGenerator x = 0 ↔
      x ∈ MulAction.fixedPoints Circle M := by
  rw [circleIntegralGenerator_def, fundamentalVectorField_smul, Pi.smul_apply, smul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero Real.pi_ne_zero),
    fundamentalVectorField_circleUnitGenerator_eq_zero_iff]

section FiniteDimBochner
variable [FiniteDimensional ℝ E]

/-- **Bochner fixed-point isolation criterion (tangent invariants form)**: at $p \in M^{S^1}$, `p`
is an isolated point of $M^{S^1}$ if and only if `circleTangentRepresentation I p` has no nonzero
fixed vectors. -/
theorem isolated_fixedPoint_iff_invariants_eq_bot {n : ℕ} (hdim : finrank ℝ E = 2 * n)
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (hσ_inv : ∀ g : Circle, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    (p : MulAction.fixedPoints Circle M) :
    (∃ U ∈ 𝓝 p.1, U ∩ MulAction.fixedPoints Circle M = {p.1}) ↔
      (circleTangentRepresentation I p).toRepresentation.invariants = ⊥ := by
  cases n with
  | zero =>
    have : Subsingleton E := finrank_zero_iff.mp hdim
    have : Subsingleton (TangentSpace I p.1) := this
    refine ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨(extChartAt I p.1).source,
      extChartAt_source_mem_nhds (I := I) p.1, Set.ext fun y ↦ ⟨fun ⟨hy, _⟩ ↦ ?_, fun hy ↦ ?_⟩⟩⟩
    · exact Set.mem_singleton_iff.mpr <|
        (extChartAt I p.1).injOn hy (mem_extChartAt_source (I := I) p.1) (Subsingleton.elim _ _)
    · rcases Set.mem_singleton_iff.mp hy with rfl
      exact ⟨mem_extChartAt_source (I := I) p.1, p.2⟩
  | succ m' =>
    obtain ⟨b, hb⟩ := exists_isEquivariantDarbouxWeights_circleIsotropyWeights hdim hσ hσ_inv p
    let b' := b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm (m' + 1) 2)))
    have hp0 : fundamentalVectorField I circleUnitGenerator p.1 = 0 :=
      fundamentalVectorField_eq_zero_of_forall_smul_eq (I := 𝓡 1) p.2 circleUnitGenerator
    obtain ⟨_, _, _, _, e, _, _, _, _, _, _, _, hpe, hep, _, _, _, heq, hev, _⟩ :=
      exists_bochner_linearization_chart (𝓡 1) I (hσ.volumeOrientation hdim) circleUnitGenerator
        hp0 b' (hb.orientation_reindex_eq_volumeOrientation hdim)
    refine ⟨?_, fun hinv ↦ ?_⟩
    · rintro ⟨U, hU, hUfix⟩; by_contra hne
      obtain ⟨v, hv_mem, hv0⟩ := (Submodule.ne_bot_iff _).mp hne
      let vE : E := v; have hvE0 : vE ≠ 0 := hv0
      have htgt0 : (0 : E) ∈ e.target := hep ▸ e.map_source hpe
      have htgt_nhds : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (0 : E) := by
        refine Filter.inter_mem (e.open_target.mem_nhds htgt0) ?_
        have hcont : ContinuousAt e.symm 0 :=
          e.continuousOn_symm.continuousAt (e.open_target.mem_nhds htgt0)
        have hsymm0 : e.symm 0 = p.1 := by rw [← hep, e.left_inv hpe]
        exact hcont.preimage_mem_nhds (hsymm0.symm ▸ hU)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp htgt_nhds
      have hvn : 0 < ‖vE‖ := norm_pos_iff.mpr hvE0
      let c : ℝ := (δ / 2) / ‖vE‖; have hc : 0 < c := div_pos (half_pos hδ) hvn
      let u : E := c • vE; have hu0 : u ≠ 0 := smul_ne_zero hc.ne' hvE0
      have hu_mem : u ∈ e.target ∩ e.symm ⁻¹' U := hball <| by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le,
          div_mul_cancel₀ _ hvn.ne']; exact half_lt_self hδ
      let y : M := e.symm u
      have hy_src : y ∈ e.source := e.map_target hu_mem.1
      have hey : e y = u := e.right_inv hu_mem.1
      have hy_fix : y ∈ MulAction.fixedPoints Circle M := fun g ↦ by
        let kg : expSubgroup (𝓡 1) circleUnitGenerator := ⟨g, mem_expSubgroup_circleUnitGenerator g⟩
        have hkg := heq kg y hy_src
        have hrep : expIsotropyRep (𝓡 1) I circleUnitGenerator hp0 kg u = u := by
          have h1 : expIsotropyRep (𝓡 1) I circleUnitGenerator hp0 kg u =
              circleTangentRepresentation I p g (c • v) := by
            rw [expIsotropyRep_apply, circleTangentRepresentation_apply]; rfl
          have h2 : circleTangentRepresentation I p g (c • v) = c • v := by
            rw [map_smul]; exact congrArg (c • ·) ((Representation.mem_invariants _ v).mp hv_mem g)
          exact h1.trans h2
        exact e.injOn hkg.1 hy_src (by rw [hkg.2, hey, hrep])
      have hy_eq : y = p.1 := Set.mem_singleton_iff.mp (hUfix ▸ ⟨hu_mem.2, hy_fix⟩)
      exact hu0 (by rw [← hey, hy_eq, hep])
    · have hker :
          LinearMap.ker (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1).toLinearMap =
            ⊥ := (invariants_circleTangentRepresentation_eq_ker hdim hσ hσ_inv p) ▸ hinv
      refine ⟨e.source, e.open_source.mem_nhds hpe,
        Set.ext fun y ↦ ⟨fun ⟨hy, hyf⟩ ↦ ?_, fun hy ↦ Set.mem_singleton_iff.mp hy ▸ ⟨hpe, p.2⟩⟩⟩
      have hy0 : fundamentalVectorField I circleUnitGenerator y = 0 :=
        fundamentalVectorField_eq_zero_of_forall_smul_eq (I := 𝓡 1) hyf circleUnitGenerator
      let eyT : TangentSpace I p.1 := e y
      have h1 : isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1 eyT =
          (mfderiv I 𝓘(ℝ, E) e y) (fundamentalVectorField I circleUnitGenerator y) :=
        (congrArg (· (e y)) (isotropyInfinitesimalEndo_def (𝓡 1) I circleUnitGenerator p.1)).trans
          (hev y hy).symm
      have h2 : (mfderiv I 𝓘(ℝ, E) e y) (fundamentalVectorField I circleUnitGenerator y) = 0 := by
        rw [hy0, map_zero]
      have hey0 : e y = 0 :=
        (Submodule.eq_bot_iff _).mp hker eyT (LinearMap.mem_ker.mpr (h1.trans h2))
      exact Set.mem_singleton_iff.mpr (e.injOn hy hpe (hey0.trans hep.symm))

/-- **Bochner fixed-point isolation criterion (infinitesimal kernel form)**: at $p \in M^{S^1}$,
`p` is an isolated point of $M^{S^1}$ if and only if $\ker L_p(\xi_{\mathrm{unit}}) = \bot$. -/
theorem isolated_fixedPoint_iff_ker_isotropyInfinitesimalEndo_eq_bot {n : ℕ}
    (hdim : finrank ℝ E = 2 * n) {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (hσ_inv : ∀ g : Circle, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    (p : MulAction.fixedPoints Circle M) :
    (∃ U ∈ 𝓝 p.1, U ∩ MulAction.fixedPoints Circle M = {p.1}) ↔
      LinearMap.ker
        (isotropyInfinitesimalEndo (𝓡 1) I circleUnitGenerator p.1).toLinearMap = ⊥ := by
  rw [isolated_fixedPoint_iff_invariants_eq_bot hdim hσ hσ_inv p,
    invariants_circleTangentRepresentation_eq_ker hdim hσ hσ_inv p]

variable {n : ℕ} (hdim : finrank ℝ E = 2 * n) {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
  (hσ_inv : ∀ g : Circle, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)

/-- **Bochner fixed-point isolation criterion (isotropy weights form)**: at $p \in M^{S^1}$, `p`
is an isolated point of $M^{S^1}$ if and only if every isotropy weight $w_j(p)$ is nonzero. -/
theorem isolated_fixedPoint_iff_circleIsotropyWeights_ne_zero
    (p : MulAction.fixedPoints Circle M) :
    (∃ U ∈ 𝓝 p.1, U ∩ MulAction.fixedPoints Circle M = {p.1}) ↔
      ∀ j : Fin n, circleIsotropyWeights hdim hσ hσ_inv p j ≠ 0 := by
  rw [isolated_fixedPoint_iff_invariants_eq_bot hdim hσ hσ_inv p,
    invariants_circleTangentRepresentation_eq_bot_iff_circleIsotropyWeights_ne_zero]

/-- **Global fixed-locus discreteness criterion**: the fixed-point subspace $M^{S^1}$ carries the
discrete topology if and only if every isotropy weight at every fixed point is nonzero. -/
theorem discreteTopology_fixedPoints_iff_circleIsotropyWeights_ne_zero :
    DiscreteTopology (MulAction.fixedPoints Circle M) ↔
      ∀ (p : MulAction.fixedPoints Circle M) (j : Fin n),
        circleIsotropyWeights hdim hσ hσ_inv p j ≠ 0 := by
  rw [discreteTopology_iff_singleton_mem_nhds]; refine forall_congr' fun p ↦ ?_
  rw [← isolated_fixedPoint_iff_circleIsotropyWeights_ne_zero hdim hσ hσ_inv p,
    nhds_subtype_eq_comap, Filter.mem_comap]
  exact ⟨fun ⟨U, hU, hsub⟩ ↦ ⟨U, hU, Set.ext fun y ↦ ⟨fun ⟨hyU, hyF⟩ ↦
      congrArg Subtype.val (Set.mem_singleton_iff.mp (hsub (a := ⟨y, hyF⟩) hyU)),
      fun hy ↦ hy ▸ ⟨mem_of_mem_nhds hU, p.2⟩⟩⟩,
    fun ⟨U, hU, hUeq⟩ ↦ ⟨U, hU, fun q hqU ↦ Subtype.ext <|
      Set.mem_singleton_iff.mp (hUeq ▸ ⟨hqU, q.2⟩)⟩⟩

/-- On a compact boundaryless Hausdorff $2n$-manifold with a `Circle`-invariant nondegenerate
two-form `σ`, nonvanishing of all isotropy weights implies finiteness of $M^{S^1}$. -/
theorem finite_fixedPoints_of_circleIsotropyWeights_ne_zero [CompactSpace M]
    (hne : ∀ (p : MulAction.fixedPoints Circle M) (j : Fin n),
      circleIsotropyWeights hdim hσ hσ_inv p j ≠ 0) :
    Finite (MulAction.fixedPoints Circle M) :=
  finite_fixedPoints_of_discreteTopology I
    ((discreteTopology_fixedPoints_iff_circleIsotropyWeights_ne_zero hdim hσ hσ_inv).mpr hne)
end FiniteDimBochner
end BochnerIsolation
end IsolatedFixedPoints

end TauCeti
