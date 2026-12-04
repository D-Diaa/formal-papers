module

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.TracialState
public import PaperLib.Analysis.CStarAlgebra.Irreducible
public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.Expectation
import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Analysis.VonNeumannAlgebra.Lattice
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.LocallyConvex.WeakOperatorTopology
import Mathlib.Basic.Real.Basic

/-!
# Von Neumann Algebra of the Tracial GNS Representation of a Quasi-Local Spin Algebra

This module develops the von Neumann algebra theory of the canonical tracial GNS representation
of a quasi-local spin algebra `CStarAlgebra.QuasiLocalSiteAlgebra d` over an arbitrary index set
`Γ` with local spin dimensions `d : Γ → ℕ+`, using only standard Lean axioms.

## Main declarations

- `CStarAlgebra.QuasiLocalGNS`, `CStarAlgebra.quasiLocalGNSHom`, `CStarAlgebra.quasiLocalGNSVec`:
  the GNS Hilbert space, faithful isometric `⋆`-representation, and cyclic/separating tracial
  vector of `CStarAlgebra.tracialState d`.
- `CStarAlgebra.quasiLocalVN`, `CStarAlgebra.localVN`: the global von Neumann algebra generated
  by the GNS representation and its local von Neumann subalgebras `localVN d X` for arbitrary
  regions `X : Set Γ`, with finite-region exactness `CStarAlgebra.localVN_finset`.
- `CStarAlgebra.spinSubsetExpectation`, `CStarAlgebra.spinSubsetExpectation_def`: the canonical
  tracial conditional expectation onto `CStarAlgebra.localSubalgebra d Y` for an arbitrary subset
  `Y : Set Γ`.
- `CStarAlgebra.gnsRightMul`, `CStarAlgebra.isCyclicVector_quasiLocalVN`,
  `CStarAlgebra.isSeparatingVector_quasiLocalVN`: right multiplication in the commutant and
  the cyclic/separating property of the tracial GNS vector.
- `CStarAlgebra.localVN_commutant_inf_quasiLocalVN`: Haag duality inside `quasiLocalVN d`,
  `(localVN d X).commutant ⊓ quasiLocalVN d = localVN d Xᶜ`.
- `CStarAlgebra.mem_localVN_quasiLocalGNSHom_iff`: the intersection property
  `quasiLocalGNSHom d x ∈ localVN d X ↔ x ∈ localSubalgebra d X`.
- `CStarAlgebra.separableSpace_quasiLocalGNS`, `CStarAlgebra.localVN_isAFD`,
  `CStarAlgebra.quasiLocalVN_isAFD`: separability of the GNS Hilbert space and approximate
  finite-dimensionality on countable lattices.
-/

open scoped InnerProductSpace Pointwise

namespace CStarAlgebra

public section

variable {Γ : Type*} (d : Γ → ℕ+)

/-! ### Section 1: GNS Representation of the Canonical Tracial State -/

/-- The GNS Hilbert space of the canonical tracial state `CStarAlgebra.tracialState d`. -/
abbrev QuasiLocalGNS (d : Γ → ℕ+) : Type _ :=
  (tracialState d).GNS

/-- The GNS `⋆`-representation of `QuasiLocalSiteAlgebra d` associated to `tracialState d`. -/
noncomputable abbrev quasiLocalGNSHom (d : Γ → ℕ+) :
    QuasiLocalSiteAlgebra d →⋆ₐ[ℂ] (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d) :=
  (tracialState d).gnsStarAlgHom

/-- The canonical cyclic and separating unit vector of `QuasiLocalGNS d`. -/
noncomputable abbrev quasiLocalGNSVec (d : Γ → ℕ+) : QuasiLocalGNS d :=
  (tracialState d).gnsVector

/-- Inner product of GNS orbit vectors recovers `tracialState d (star x * y)`. -/
theorem inner_quasiLocalGNSHom_gnsVec (x y : QuasiLocalSiteAlgebra d) :
    ⟪quasiLocalGNSHom d x (quasiLocalGNSVec d), quasiLocalGNSHom d y (quasiLocalGNSVec d)⟫_ℂ =
      tracialState d (star x * y) :=
  (tracialState d).inner_gnsStarAlgHom_gnsVector x y

/-- The canonical GNS vector has unit norm. -/
@[simp]
theorem norm_quasiLocalGNSVec : ‖quasiLocalGNSVec d‖ = 1 :=
  (tracialState d).norm_gnsVector (tracialState_isTracialState d).1

/-- The orbit of `quasiLocalGNSVec d` under `quasiLocalGNSHom d` is dense in `QuasiLocalGNS d`. -/
theorem denseRange_quasiLocalGNSHom_gnsVec :
    DenseRange fun x : QuasiLocalSiteAlgebra d ↦ quasiLocalGNSHom d x (quasiLocalGNSVec d) :=
  (tracialState d).denseRange_gnsStarAlgHom_gnsVector

private lemma gnsHom_apply_toGNS (x y : QuasiLocalSiteAlgebra d) :
    quasiLocalGNSHom d x ((tracialState d).toGNS y) = (tracialState d).toGNS (x * y) := by
  simp [PositiveLinearMap.toGNS_apply]

private lemma gnsHom_apply_gnsVec (x : QuasiLocalSiteAlgebra d) :
    quasiLocalGNSHom d x (quasiLocalGNSVec d) = (tracialState d).toGNS x := by
  simp [PositiveLinearMap.toGNS_apply]

private lemma inner_toGNS_eq (x y : QuasiLocalSiteAlgebra d) :
    ⟪(tracialState d).toGNS x, (tracialState d).toGNS y⟫_ℂ = tracialState d (star x * y) := by
  rw [← gnsHom_apply_gnsVec d x, ← gnsHom_apply_gnsVec d y]
  exact inner_quasiLocalGNSHom_gnsVec d x y

private lemma norm_toGNS_sq_eq (x : QuasiLocalSiteAlgebra d) :
    ((‖(tracialState d).toGNS x‖ ^ 2 : ℝ) : ℂ) = tracialState d (star x * x) := by
  rw [← inner_toGNS_eq d x x, inner_self_eq_norm_sq_to_K]
  exact Complex.ofReal_pow _ 2

private lemma norm_toGNS_star (x : QuasiLocalSiteAlgebra d) :
    ‖(tracialState d).toGNS (star x)‖ = ‖(tracialState d).toGNS x‖ := by
  have h1 := congrArg Complex.re (norm_toGNS_sq_eq d (star x))
  have h2 := congrArg Complex.re (norm_toGNS_sq_eq d x)
  rw [Complex.ofReal_re, star_star, (tracialState_isTracialState d).2 x (star x)] at h1
  rw [Complex.ofReal_re] at h2
  nlinarith [norm_nonneg ((tracialState d).toGNS (star x)),
    norm_nonneg ((tracialState d).toGNS x)]

private lemma norm_toGNS_mul_le_left (x y : QuasiLocalSiteAlgebra d) :
    ‖(tracialState d).toGNS (x * y)‖ ≤ ‖x‖ * ‖(tracialState d).toGNS y‖ := by
  rw [← gnsHom_apply_toGNS d x y]
  exact ((quasiLocalGNSHom d x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ x) (norm_nonneg _))

private lemma norm_toGNS_mul_le_right (x y : QuasiLocalSiteAlgebra d) :
    ‖(tracialState d).toGNS (x * y)‖ ≤ ‖y‖ * ‖(tracialState d).toGNS x‖ := by
  calc ‖(tracialState d).toGNS (x * y)‖
      = ‖(tracialState d).toGNS (star (x * y))‖ := (norm_toGNS_star d _).symm
    _ = ‖(tracialState d).toGNS (star y * star x)‖ := by rw [star_mul]
    _ ≤ ‖star y‖ * ‖(tracialState d).toGNS (star x)‖ := norm_toGNS_mul_le_left d (star y) (star x)
    _ = ‖y‖ * ‖(tracialState d).toGNS x‖ := by rw [norm_star, norm_toGNS_star d]

/-- The tracial GNS representation `quasiLocalGNSHom d` is injective. -/
theorem quasiLocalGNSHom_injective : Function.Injective (quasiLocalGNSHom d) := by
  intro x y hxy
  have hsub : quasiLocalGNSHom d (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hv : (tracialState d).toGNS (x - y) = 0 := by
    rw [← gnsHom_apply_gnsVec d (x - y), hsub, zero_apply]
  have hsq : tracialState d (star (x - y) * (x - y)) = 0 := by
    rw [← norm_toGNS_sq_eq d (x - y), hv, norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero]
  exact sub_eq_zero.mp (tracialState_isFaithful d (x - y) hsq)

/-- The tracial GNS representation `quasiLocalGNSHom d` is an isometry. -/
theorem quasiLocalGNSHom_isometry : Isometry (quasiLocalGNSHom d) :=
  NonUnitalStarAlgHom.isometry (quasiLocalGNSHom d) (quasiLocalGNSHom_injective d)

/-- The tracial GNS representation preserves the `C*`-norm. -/
theorem norm_quasiLocalGNSHom (x : QuasiLocalSiteAlgebra d) :
    ‖quasiLocalGNSHom d x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map (quasiLocalGNSHom d) (quasiLocalGNSHom_injective d) x

/-! ### Section 2: Global and Local Von Neumann Algebras -/

/-- The global von Neumann algebra generated by the tracial GNS representation of
`QuasiLocalSiteAlgebra d`. -/
noncomputable def quasiLocalVN (d : Γ → ℕ+) : VonNeumannAlgebra (QuasiLocalGNS d) :=
  (quasiLocalGNSHom d).toNonUnitalStarAlgHom.vonNeumannAlgebra

/-- Unfolding formula for `quasiLocalVN d`. -/
theorem quasiLocalVN_def :
    quasiLocalVN d = VonNeumannAlgebra.adjoin (Set.range (quasiLocalGNSHom d)) :=
  (quasiLocalGNSHom d).toNonUnitalStarAlgHom.vonNeumannAlgebra_def

/-- Every GNS-represented element lies in `quasiLocalVN d`. -/
theorem apply_mem_quasiLocalVN (x : QuasiLocalSiteAlgebra d) :
    quasiLocalGNSHom d x ∈ quasiLocalVN d :=
  (quasiLocalGNSHom d).toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra x

/-- Membership in `quasiLocalVN d` is bicommutant membership relative to the GNS range. -/
theorem mem_quasiLocalVN_iff {T : QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d} :
    T ∈ quasiLocalVN d ↔
      T ∈ (Set.range (quasiLocalGNSHom d)).centralizer.centralizer := by
  have hstar : star (Set.range (quasiLocalGNSHom d)) ⊆ Set.range (quasiLocalGNSHom d) := by
    rintro T ⟨x, hx⟩
    exact ⟨star x, by rw [map_star, hx, star_star]⟩
  change T ∈ (quasiLocalVN d : Set _) ↔ _
  rw [quasiLocalVN_def, VonNeumannAlgebra.coe_adjoin_of_star_subset hstar]

/-- The local von Neumann algebra associated to a region `X : Set Γ` in the tracial GNS
representation. -/
noncomputable def localVN (d : Γ → ℕ+) (X : Set Γ) : VonNeumannAlgebra (QuasiLocalGNS d) :=
  VonNeumannAlgebra.adjoin
    (quasiLocalGNSHom d '' (localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)))

/-- Unfolding formula for `localVN d X`. -/
theorem localVN_def (X : Set Γ) :
    localVN d X = VonNeumannAlgebra.adjoin
      (quasiLocalGNSHom d '' (localSubalgebra d X : Set (QuasiLocalSiteAlgebra d))) :=
  (rfl)

/-- Every GNS-represented element of `localSubalgebra d X` lies in `localVN d X`. -/
theorem apply_mem_localVN {X : Set Γ} {x : QuasiLocalSiteAlgebra d}
    (hx : x ∈ localSubalgebra d X) :
    quasiLocalGNSHom d x ∈ localVN d X :=
  VonNeumannAlgebra.subset_adjoin _ ⟨x, hx, rfl⟩

/-- Monotonicity of local von Neumann algebras in the region `X`. -/
theorem localVN_mono {X Y : Set Γ} (h : X ⊆ Y) : localVN d X ≤ localVN d Y :=
  VonNeumannAlgebra.adjoin_mono (Set.image_mono (localSubalgebra_mono d h))

/-- Every local von Neumann algebra is contained in `quasiLocalVN d`. -/
theorem localVN_le_quasiLocalVN (X : Set Γ) : localVN d X ≤ quasiLocalVN d := by
  rw [localVN_def, quasiLocalVN_def]
  exact VonNeumannAlgebra.adjoin_mono (Set.image_subset_range _ _)

/-- The local von Neumann algebra of the empty region is `⊥`. -/
@[simp]
theorem localVN_empty : localVN d ∅ = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [localVN_def, VonNeumannAlgebra.adjoin_le_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [localSubalgebra_empty] at hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  rw [AlgHomClass.commutes]
  exact VonNeumannAlgebra.mem_bot.mpr ⟨c, rfl⟩

/-- The local von Neumann algebra of the full lattice `Set.univ` is `quasiLocalVN d`. -/
@[simp]
theorem localVN_univ : localVN d Set.univ = quasiLocalVN d := by
  rw [localVN_def, localSubalgebra_univ, quasiLocalVN_def]
  change VonNeumannAlgebra.adjoin (quasiLocalGNSHom d '' Set.univ) = _
  rw [Set.image_univ]

private lemma isClosed_vonNeumannAlgebra (M : VonNeumannAlgebra (QuasiLocalGNS d)) :
    IsClosed (M : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d)) := by
  have hcont : Continuous
      (ContinuousLinearMapWOT.ofCLM :
        (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d) → (QuasiLocalGNS d →WOT[ℂ] QuasiLocalGNS d)) := by
    rw [ContinuousLinearMapWOT.continuous_iff]
    intro ξ η
    exact continuous_const.inner (continuous_id.clm_apply continuous_const)
  have heq : (M : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d)) =
      ContinuousLinearMapWOT.ofCLM ⁻¹'
        (ContinuousLinearMapWOT.ofCLM '' (M : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))) := by
    ext T; simp
  rw [heq]
  exact (VonNeumannAlgebra.isClosed_image_ofCLM M).preimage hcont

/-- `localVN d X` is generated as a von Neumann algebra by the single-site embeddings in `X`. -/
theorem localVN_eq_adjoin_siteEmbed (X : Set Γ) :
    localVN d X = VonNeumannAlgebra.adjoin
      (⋃ i ∈ X, Set.range fun a : LocalSpinMat d i ↦ quasiLocalGNSHom d (siteEmbed d i a)) := by
  refine le_antisymm ?_ ?_
  · let M := VonNeumannAlgebra.adjoin
      (⋃ i ∈ X, Set.range fun a : LocalSpinMat d i ↦ quasiLocalGNSHom d (siteEmbed d i a))
    rw [localVN_def, VonNeumannAlgebra.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    have hclosed : IsClosed
        ((M.toStarSubalgebra.comap (quasiLocalGNSHom d) : StarSubalgebra ℂ _) :
          Set (QuasiLocalSiteAlgebra d)) :=
      (isClosed_vonNeumannAlgebra d M).preimage (quasiLocalGNSHom_isometry d).continuous
    have hgen : (⋃ i ∈ X, Set.range (siteEmbed d i)) ⊆
        (M.toStarSubalgebra.comap (quasiLocalGNSHom d) : Set (QuasiLocalSiteAlgebra d)) := by
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨hi, rfl⟩, a, rfl⟩
      exact VonNeumannAlgebra.subset_adjoin _ (Set.mem_biUnion hi ⟨a, rfl⟩)
    exact (localSubalgebra_def d X ▸ StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le hgen) hclosed) hx
  · rw [VonNeumannAlgebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨hi, rfl⟩, a, rfl⟩
    exact apply_mem_localVN d (siteEmbed_mem_localSubalgebra d hi a)

/-- Local von Neumann algebras send unions of regions to lattice joins. -/
theorem localVN_union (X Y : Set Γ) :
    localVN d (X ∪ Y) = localVN d X ⊔ localVN d Y := by
  rw [localVN_eq_adjoin_siteEmbed, localVN_eq_adjoin_siteEmbed, localVN_eq_adjoin_siteEmbed,
    ← VonNeumannAlgebra.adjoin_union, Set.biUnion_union]

private lemma finiteDimensional_localSubalgebra_finset (J : Finset Γ) :
    FiniteDimensional ℂ (localSubalgebra d (J : Set Γ)) := by
  classical
  rw [localSubalgebra_finset d J]
  let f : Matrix (SpinConfig d J) (SpinConfig d J) ℂ →ₗ[ℂ] QuasiLocalSiteAlgebra d :=
    { toFun := fun M ↦ finsetEmbed d J (CStarMatrix.ofMatrix M)
      map_add' := fun M N ↦ by
        change finsetEmbed d J (CStarMatrix.ofMatrix M + CStarMatrix.ofMatrix N) = _
        rw [map_add]
      map_smul' := fun c M ↦ by
        change finsetEmbed d J (c • CStarMatrix.ofMatrix M) = _
        rw [RingHom.id_apply, map_smul] }
  have _ : FiniteDimensional ℂ f.range := Module.Finite.range f
  let e : f.range ≃ₗ[ℂ] (finsetEmbed d J).range :=
    { toFun := fun x ↦ ⟨x.1, by
        obtain ⟨M, hM⟩ := x.2
        exact ⟨CStarMatrix.ofMatrix M, hM⟩⟩
      invFun := fun x ↦ ⟨x.1, by
        obtain ⟨M, hM⟩ := x.2
        refine ⟨CStarMatrix.ofMatrix.symm M, ?_⟩
        dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Equiv.apply_symm_apply]
        exact hM⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  exact e.finiteDimensional

private lemma finiteDimensional_map_localSubalgebra_finset (J : Finset Γ) :
    FiniteDimensional ℂ ((localSubalgebra d (J : Set Γ)).map (quasiLocalGNSHom d)) := by
  have _ : FiniteDimensional ℂ (localSubalgebra d (J : Set Γ)) :=
    finiteDimensional_localSubalgebra_finset d J
  let g : localSubalgebra d (J : Set Γ) →ₗ[ℂ]
      (localSubalgebra d (J : Set Γ)).map (quasiLocalGNSHom d) :=
    { toFun := fun x ↦ ⟨quasiLocalGNSHom d x.1, x.1, x.2, rfl⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ _ _) }
  exact Module.Finite.of_surjective g fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩

/-- On any finite region `J : Finset Γ`, `localVN d (J : Set Γ)` already coincides with the
finite-dimensional GNS image of `localSubalgebra d (J : Set Γ)`. -/
theorem localVN_finset (J : Finset Γ) :
    (localVN d (J : Set Γ) : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d)) =
      quasiLocalGNSHom d '' (localSubalgebra d (J : Set Γ) : Set (QuasiLocalSiteAlgebra d)) := by
  let S : StarSubalgebra ℂ (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d) :=
    (localSubalgebra d (J : Set Γ)).map (quasiLocalGNSHom d)
  have _ : FiniteDimensional ℂ S := finiteDimensional_map_localSubalgebra_finset d J
  let ofCLMLin : (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d) →ₗ[ℂ]
      (QuasiLocalGNS d →WOT[ℂ] QuasiLocalGNS d) :=
    { toFun := ContinuousLinearMapWOT.ofCLM, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  let W : Submodule ℂ (QuasiLocalGNS d →WOT[ℂ] QuasiLocalGNS d) :=
    S.toSubalgebra.toSubmodule.map ofCLMLin
  let hW : S →ₗ[ℂ] W :=
    { toFun := fun x ↦ ⟨ofCLMLin x.1, x.1, x.2, rfl⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have _ : FiniteDimensional ℂ W :=
    Module.Finite.of_surjective hW fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hclosed : IsClosed (ContinuousLinearMapWOT.ofCLM ''
      (S : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))) :=
    W.isClosed_of_finiteDimensional
  have hbicomm : (S : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d)).centralizer.centralizer = S :=
    (StarSubalgebra.double_commutant_iff_isClosed_image_ofCLM S).mpr hclosed
  have hstar : star (S : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d)) ⊆
      (S : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d)) :=
    fun z hz ↦ star_star z ▸ star_mem (Set.mem_star.mp hz)
  rw [localVN_def]; exact (VonNeumannAlgebra.coe_adjoin_of_star_subset hstar).trans hbicomm

/-! ### Section 3: Subset Conditional Expectation, Right Multiplication, Haag Duality -/

private lemma spinFinsetExpectation_comp_of_subset [DecidableEq Γ] {J₁ J₂ : Finset Γ}
    (h : J₁ ⊆ J₂) (x : QuasiLocalSiteAlgebra d) :
    spinFinsetExpectation d J₁ (spinFinsetExpectation d J₂ x) = spinFinsetExpectation d J₁ x := by
  let a := spinFinsetExpectation d J₁ (spinFinsetExpectation d J₂ x) - spinFinsetExpectation d J₁ x
  have ha₁ : a ∈ localSubalgebra d (J₁ : Set Γ) :=
    sub_mem (spinFinsetExpectation_mem_localSubalgebra d J₁ _)
      (spinFinsetExpectation_mem_localSubalgebra d J₁ _)
  have ha₂ : a ∈ localSubalgebra d (J₂ : Set Γ) :=
    localSubalgebra_mono d (Finset.coe_subset.mpr h) ha₁
  have htr : ∀ {J : Finset Γ} (_ : a ∈ localSubalgebra d (J : Set Γ))
      (y : QuasiLocalSiteAlgebra d),
      tracialState d (star a * spinFinsetExpectation d J y) = tracialState d (star a * y) := by
    intro J ha y
    rw [← tracialState_spinFinsetExpectation d J (star a * y)]
    have hbm := spinFinsetExpectation_mul_mul d J (star_mem ha) y (one_mem _)
    simpa using congrArg (tracialState d) hbm.symm
  have h0 : tracialState d (star a * a) = 0 := by
    change tracialState d (star a * (spinFinsetExpectation d J₁ (spinFinsetExpectation d J₂ x) -
      spinFinsetExpectation d J₁ x)) = 0
    rw [mul_sub, map_sub, htr ha₁, htr ha₂, htr ha₁, sub_self]
  exact sub_eq_zero.mp (tracialState_isFaithful d a h0)

private lemma commute_siteEmbed_spinFinsetExpectation [DecidableEq Γ] {K J : Finset Γ}
    {x : QuasiLocalSiteAlgebra d} (hx : x ∈ localSubalgebra d (K : Set Γ))
    {i : Γ} (hi : i ∉ K ∩ J) (a : LocalSpinMat d i) :
    Commute (siteEmbed d i a) (spinFinsetExpectation d J x) := by
  by_cases hiJ : i ∈ J
  · have hiK : i ∉ K := fun h ↦ hi (Finset.mem_inter.mpr ⟨h, hiJ⟩)
    have hcomm := commute_localSubalgebra_of_disjoint d (Set.disjoint_singleton_left.mpr hiK)
      (siteEmbed_mem_localSubalgebra d (Set.mem_singleton i) a) hx
    have hsi : siteEmbed d i a ∈ localSubalgebra d (J : Set Γ) :=
      siteEmbed_mem_localSubalgebra d hiJ a
    have hL := spinFinsetExpectation_mul_mul d J hsi x (one_mem _)
    have hR := spinFinsetExpectation_mul_mul d J (one_mem _) x hsi
    simp only [mul_one, one_mul] at hL hR
    exact hL.symm.trans ((congrArg (spinFinsetExpectation d J) hcomm.eq).trans hR)
  · exact commute_localSubalgebra_of_disjoint d (Set.disjoint_singleton_left.mpr hiJ)
      (siteEmbed_mem_localSubalgebra d (Set.mem_singleton i) a)
      (spinFinsetExpectation_mem_localSubalgebra d J x)

private lemma spinFinsetExpectation_eq_inter_of_mem [DecidableEq Γ] {K J : Finset Γ}
    {x : QuasiLocalSiteAlgebra d} (hx : x ∈ localSubalgebra d (K : Set Γ)) :
    spinFinsetExpectation d J x = spinFinsetExpectation d (K ∩ J) x := by
  have hcomm_all : ∀ u ∈ localSubalgebra d ((K ∩ J : Finset Γ) : Set Γ)ᶜ,
      Commute u (spinFinsetExpectation d J x) := by
    let y := spinFinsetExpectation d J x
    let C : StarSubalgebra ℂ (QuasiLocalSiteAlgebra d) :=
      { carrier := {u | Commute u y ∧ Commute u (star y)}
        mul_mem' := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ↦ ⟨a1.mul_left b1, a2.mul_left b2⟩
        one_mem' := ⟨Commute.one_left y, Commute.one_left (star y)⟩
        add_mem' := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ↦ ⟨a1.add_left b1, a2.add_left b2⟩
        zero_mem' := ⟨Commute.zero_left y, Commute.zero_left (star y)⟩
        algebraMap_mem' := fun c ↦ ⟨Algebra.commutes c y, Algebra.commutes c (star y)⟩
        star_mem' := fun {u} ⟨h1, h2⟩ ↦
          ⟨by simpa [Commute, SemiconjBy, star_mul] using (congrArg star h2.eq).symm,
           by simpa [Commute, SemiconjBy, star_mul] using (congrArg star h1.eq).symm⟩ }
    have hclosed : IsClosed (C : Set (QuasiLocalSiteAlgebra d)) :=
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)).inter
        (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))
    have hgen : (⋃ i ∈ ((K ∩ J : Finset Γ) : Set Γ)ᶜ, Set.range (siteEmbed d i)) ⊆
        (C : Set (QuasiLocalSiteAlgebra d)) := by
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨hi, rfl⟩, a, rfl⟩
      refine ⟨commute_siteEmbed_spinFinsetExpectation d hx hi a, ?_⟩
      change Commute (siteEmbed d i a) (star (spinFinsetExpectation d J x))
      rw [← spinFinsetExpectation_star]
      exact commute_siteEmbed_spinFinsetExpectation d (star_mem hx) hi a
    intro u hu
    exact ((localSubalgebra_def d _ ▸ StarSubalgebra.topologicalClosure_minimal
      (StarAlgebra.adjoin_le hgen) hclosed) hu).1
  rw [← spinFinsetExpectation_eq_self_of_commute d (K ∩ J) hcomm_all]
  exact spinFinsetExpectation_comp_of_subset d Finset.inter_subset_right x

private lemma exists_finset_mem_localSubalgebra (z : StrictSpinAlgebra d) :
    ∃ K : Finset Γ, strictEmbed d z ∈ localSubalgebra d (K : Set Γ) := by
  classical
  refine strictSpinAlgebra_induction_on d
    (C := fun w ↦ ∃ K : Finset Γ, strictEmbed d w ∈ localSubalgebra d (K : Set Γ)) z
    fun K M ↦ ⟨K, ?_⟩
  rw [localSubalgebra_finset d K]
  exact ⟨M, finsetEmbed_apply d K M⟩

private noncomputable def strictSpinSubsetExpectationFun (Y : Set Γ) (z : StrictSpinAlgebra d) :
    QuasiLocalSiteAlgebra d :=
  let _ := Classical.decEq Γ
  let _ := Classical.decPred (· ∈ Y)
  spinFinsetExpectation d
    ((Classical.choose (exists_finset_mem_localSubalgebra d z)).filter (· ∈ Y))
    (strictEmbed d z)

private lemma spinFinsetExpectation_congr_dec {dec₁ dec₂ : DecidableEq Γ} (J : Finset Γ)
    (x : QuasiLocalSiteAlgebra d) :
    @spinFinsetExpectation Γ d dec₁ J x = @spinFinsetExpectation Γ d dec₂ J x := by
  congr!

private lemma strictSpinSubsetExpectationFun_eq (Y : Set Γ) [DecidableEq Γ] [DecidablePred (· ∈ Y)]
    {K : Finset Γ} {z : StrictSpinAlgebra d}
    (hz : strictEmbed d z ∈ localSubalgebra d (K : Set Γ)) :
    strictSpinSubsetExpectationFun d Y z =
      spinFinsetExpectation d (K.filter (· ∈ Y)) (strictEmbed d z) := by
  dsimp only [strictSpinSubsetExpectationFun]
  set K₀ := Classical.choose (exists_finset_mem_localSubalgebra d z)
  have hK₀ : strictEmbed d z ∈ localSubalgebra d (K₀ : Set Γ) :=
    Classical.choose_spec (exists_finset_mem_localSubalgebra d z)
  have hfilt : @Finset.filter Γ (· ∈ Y) (Classical.decPred (· ∈ Y)) K₀ = K₀.filter (· ∈ Y) := by
    ext i; simp
  rw [hfilt,
    spinFinsetExpectation_congr_dec d (dec₁ := Classical.decEq Γ) (dec₂ := ‹DecidableEq Γ›)]
  have hsub1 : K₀ ∩ (K₀ ∪ K).filter (· ∈ Y) = K₀.filter (· ∈ Y) := by
    ext i; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_union]; tauto
  have hsub2 : K ∩ (K₀ ∪ K).filter (· ∈ Y) = K.filter (· ∈ Y) := by
    ext i; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_union]; tauto
  have h1 := spinFinsetExpectation_eq_inter_of_mem d (J := (K₀ ∪ K).filter (· ∈ Y)) hK₀
  have h2 := spinFinsetExpectation_eq_inter_of_mem d (J := (K₀ ∪ K).filter (· ∈ Y)) hz
  rw [hsub1] at h1; rw [hsub2] at h2
  exact h1.symm.trans h2

private noncomputable def strictSpinSubsetExpectationLinear (Y : Set Γ) :
    StrictSpinAlgebra d →ₗ[ℂ] QuasiLocalSiteAlgebra d where
  toFun := strictSpinSubsetExpectationFun d Y
  map_add' z₁ z₂ := by
    classical
    obtain ⟨K₁, hK₁⟩ := exists_finset_mem_localSubalgebra d z₁
    obtain ⟨K₂, hK₂⟩ := exists_finset_mem_localSubalgebra d z₂
    let K := K₁ ∪ K₂
    have hz₁ : strictEmbed d z₁ ∈ localSubalgebra d (K : Set Γ) :=
      localSubalgebra_mono d (Finset.coe_subset.mpr Finset.subset_union_left) hK₁
    have hz₂ : strictEmbed d z₂ ∈ localSubalgebra d (K : Set Γ) :=
      localSubalgebra_mono d (Finset.coe_subset.mpr Finset.subset_union_right) hK₂
    have hz₁₂ : strictEmbed d (z₁ + z₂) ∈ localSubalgebra d (K : Set Γ) := by
      rw [map_add]; exact add_mem hz₁ hz₂
    rw [strictSpinSubsetExpectationFun_eq d Y hz₁₂, strictSpinSubsetExpectationFun_eq d Y hz₁,
      strictSpinSubsetExpectationFun_eq d Y hz₂, map_add, map_add]
  map_smul' c z := by
    classical
    obtain ⟨K, hK⟩ := exists_finset_mem_localSubalgebra d z
    have hcz : strictEmbed d (c • z) ∈ localSubalgebra d (K : Set Γ) := by
      rw [map_smul]; exact SMulMemClass.smul_mem c hK
    rw [strictSpinSubsetExpectationFun_eq d Y hcz, strictSpinSubsetExpectationFun_eq d Y hK,
      RingHom.id_apply, map_smul, map_smul]

private lemma strictSpinSubsetExpectation_norm_le (Y : Set Γ) (z : StrictSpinAlgebra d) :
    ‖strictSpinSubsetExpectationLinear d Y z‖ ≤ 1 * ‖(strictEmbed d).toAlgHom.toLinearMap z‖ := by
  classical
  obtain ⟨K, hK⟩ := exists_finset_mem_localSubalgebra d z
  change ‖strictSpinSubsetExpectationFun d Y z‖ ≤ 1 * ‖strictEmbed d z‖
  rw [one_mul, strictSpinSubsetExpectationFun_eq d Y hK]
  exact norm_spinFinsetExpectation_apply_le d _ _

/-- Canonical tracial conditional expectation onto `localSubalgebra d Y` for an arbitrary
subset `Y : Set Γ`. -/
noncomputable def spinSubsetExpectation (d : Γ → ℕ+) (Y : Set Γ) :
    QuasiLocalSiteAlgebra d →L[ℂ] QuasiLocalSiteAlgebra d :=
  (strictSpinSubsetExpectationLinear d Y).extendOfNorm (strictEmbed d).toAlgHom.toLinearMap

/-- Action of `spinSubsetExpectation d Y` on any element supported on a finite region `K`. -/
theorem spinSubsetExpectation_of_mem_localSubalgebra_finset (Y : Set Γ) [DecidableEq Γ]
    [DecidablePred (· ∈ Y)] {K : Finset Γ} {x : QuasiLocalSiteAlgebra d}
    (hx : x ∈ localSubalgebra d (K : Set Γ)) :
    spinSubsetExpectation d Y x = spinFinsetExpectation d (K.filter (· ∈ Y)) x := by
  rw [localSubalgebra_finset d K] at hx
  obtain ⟨M, hxM⟩ := hx
  have hx' : x = finsetEmbed d K M := hxM.symm
  subst hx'
  rw [finsetEmbed_apply]
  change (strictSpinSubsetExpectationLinear d Y).extendOfNorm (strictEmbed d).toAlgHom.toLinearMap
    ((strictEmbed d).toAlgHom.toLinearMap (strictOfFinset d K M)) = _
  rw [LinearMap.extendOfNorm_eq (denseRange_strictEmbed d)
    ⟨1, strictSpinSubsetExpectation_norm_le d Y⟩]
  have hmem : strictEmbed d (strictOfFinset d K M) ∈ localSubalgebra d (K : Set Γ) := by
    rw [localSubalgebra_finset d K]
    exact ⟨M, finsetEmbed_apply d K M⟩
  exact strictSpinSubsetExpectationFun_eq d Y hmem

/-- Uniqueness characterization of `spinSubsetExpectation d Y`: any continuous `ℂ`-linear operator
agreeing with `spinFinsetExpectation d (K.filter (· ∈ Y))` on every `localSubalgebra d (K : Set Γ)`
equals `spinSubsetExpectation d Y`. -/
theorem spinSubsetExpectation_def (Y : Set Γ) [DecidableEq Γ] [DecidablePred (· ∈ Y)]
    (f : QuasiLocalSiteAlgebra d →L[ℂ] QuasiLocalSiteAlgebra d)
    (hf : ∀ (K : Finset Γ) {x : QuasiLocalSiteAlgebra d},
      x ∈ localSubalgebra d (K : Set Γ) → f x = spinFinsetExpectation d (K.filter (· ∈ Y)) x) :
    spinSubsetExpectation d Y = f := by
  refine ContinuousLinearMap.ext fun x ↦ congrFun ((denseRange_strictEmbed d).equalizer
    (spinSubsetExpectation d Y).continuous f.continuous (funext fun z ↦ ?_)) x
  obtain ⟨K, hK⟩ := exists_finset_mem_localSubalgebra d z
  exact (spinSubsetExpectation_of_mem_localSubalgebra_finset d Y hK).trans (hf K hK).symm

/-- Action of `spinSubsetExpectation d Y` on a finite-region matrix embedding
`finsetEmbed d K M`. -/
theorem spinSubsetExpectation_finsetEmbed (Y : Set Γ) [DecidableEq Γ] [DecidablePred (· ∈ Y)]
    (K : Finset Γ) (M : CStarMatrix (SpinConfig d K) (SpinConfig d K) ℂ) :
    spinSubsetExpectation d Y (finsetEmbed d K M) =
      finsetEmbed d (K.filter (· ∈ Y)) (matrixPartialTrace d (Finset.filter_subset _ K) M) := by
  have hmem : finsetEmbed d K M ∈ localSubalgebra d (K : Set Γ) := by
    rw [localSubalgebra_finset d K]; exact ⟨M, rfl⟩
  rw [spinSubsetExpectation_of_mem_localSubalgebra_finset d Y hmem,
    spinFinsetExpectation_finsetEmbed_of_subset d (Finset.filter_subset _ K) M]

/-- `spinSubsetExpectation d Y` is contractive on every element. -/
theorem norm_spinSubsetExpectation_apply_le (Y : Set Γ) (x : QuasiLocalSiteAlgebra d) :
    ‖spinSubsetExpectation d Y x‖ ≤ ‖x‖ := by
  simpa [spinSubsetExpectation] using LinearMap.norm_extendOfNorm_apply_le
    (denseRange_strictEmbed d) 1 (strictSpinSubsetExpectation_norm_le d Y) x

/-- Operator norm bound `‖spinSubsetExpectation d Y‖ ≤ 1`. -/
theorem opNorm_spinSubsetExpectation_le (Y : Set Γ) : ‖spinSubsetExpectation d Y‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_strictEmbed d) zero_le_one
    (strictSpinSubsetExpectation_norm_le d Y)

/-- `spinSubsetExpectation d Y` is unital. -/
@[simp]
theorem spinSubsetExpectation_one (Y : Set Γ) : spinSubsetExpectation d Y 1 = 1 := by
  classical
  have h1 : (1 : QuasiLocalSiteAlgebra d) ∈ localSubalgebra d ((∅ : Finset Γ) : Set Γ) :=
    one_mem _
  rw [spinSubsetExpectation_of_mem_localSubalgebra_finset d Y h1, spinFinsetExpectation_one]

/-- `spinSubsetExpectation d Y` maps into `localSubalgebra d Y`. -/
theorem spinSubsetExpectation_mem_localSubalgebra (Y : Set Γ) (x : QuasiLocalSiteAlgebra d) :
    spinSubsetExpectation d Y x ∈ localSubalgebra d Y := by
  classical
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun u ↦ spinSubsetExpectation d Y u ∈ localSubalgebra d Y) x
    ((isClosed_localSubalgebra d Y).preimage (spinSubsetExpectation d Y).continuous) fun z ↦ ?_
  obtain ⟨K, hK⟩ := exists_finset_mem_localSubalgebra d z
  rw [spinSubsetExpectation_of_mem_localSubalgebra_finset d Y hK]
  exact localSubalgebra_mono d (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
    (spinFinsetExpectation_mem_localSubalgebra d _ _)

/-- `spinSubsetExpectation d Y` is `⋆`-preserving. -/
theorem spinSubsetExpectation_star (Y : Set Γ) (x : QuasiLocalSiteAlgebra d) :
    spinSubsetExpectation d Y (star x) = star (spinSubsetExpectation d Y x) := by
  classical
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun u ↦ spinSubsetExpectation d Y (star u) = star (spinSubsetExpectation d Y u)) x
    (isClosed_eq ((spinSubsetExpectation d Y).continuous.comp continuous_star)
      (continuous_star.comp (spinSubsetExpectation d Y).continuous)) fun z ↦ ?_
  obtain ⟨K, hK⟩ := exists_finset_mem_localSubalgebra d z
  rw [spinSubsetExpectation_of_mem_localSubalgebra_finset d Y (star_mem hK),
    spinSubsetExpectation_of_mem_localSubalgebra_finset d Y hK, spinFinsetExpectation_star]

private lemma continuous_tracialState : Continuous (tracialState d) := by
  rw [tracialState_def]
  exact ContinuousLinearMap.continuous _

/-- The canonical tracial state is invariant under `spinSubsetExpectation d Y`. -/
theorem tracialState_spinSubsetExpectation (Y : Set Γ) (x : QuasiLocalSiteAlgebra d) :
    tracialState d (spinSubsetExpectation d Y x) = tracialState d x := by
  classical
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun u ↦ tracialState d (spinSubsetExpectation d Y u) = tracialState d u) x
    (isClosed_eq ((continuous_tracialState d).comp (spinSubsetExpectation d Y).continuous)
      (continuous_tracialState d)) fun z ↦ ?_
  obtain ⟨K, hK⟩ := exists_finset_mem_localSubalgebra d z
  rw [spinSubsetExpectation_of_mem_localSubalgebra_finset d Y hK,
    tracialState_spinFinsetExpectation]

/-- `spinSubsetExpectation d Y` is a `localSubalgebra d Y`-bimodule map. -/
theorem spinSubsetExpectation_mul_mul (Y : Set Γ) {a b : QuasiLocalSiteAlgebra d}
    (ha : a ∈ localSubalgebra d Y) (x : QuasiLocalSiteAlgebra d) (hb : b ∈ localSubalgebra d Y) :
    spinSubsetExpectation d Y (a * x * b) = a * spinSubsetExpectation d Y x * b := by
  classical
  have hex_fin : ∀ u ∈ StarAlgebra.adjoin ℂ (⋃ i ∈ Y, Set.range (siteEmbed d i)),
      ∃ J : Finset Γ, (J : Set Γ) ⊆ Y ∧ u ∈ localSubalgebra d (J : Set Γ) := by
    intro u hu
    refine StarAlgebra.adjoin_induction ?_ ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨hi, rfl⟩, m, rfl⟩
      exact ⟨{i}, by simpa using hi, siteEmbed_mem_localSubalgebra d (by simp) m⟩
    · intro c; exact ⟨∅, by simp, algebraMap_mem _ c⟩
    · rintro _ _ _ _ ⟨J₁, hJ₁, hu₁⟩ ⟨J₂, hJ₂, hu₂⟩
      exact ⟨J₁ ∪ J₂, by simpa [Finset.coe_union] using Set.union_subset hJ₁ hJ₂, add_mem
        (localSubalgebra_mono d (Finset.coe_subset.mpr Finset.subset_union_left) hu₁)
        (localSubalgebra_mono d (Finset.coe_subset.mpr Finset.subset_union_right) hu₂)⟩
    · rintro _ _ _ _ ⟨J₁, hJ₁, hu₁⟩ ⟨J₂, hJ₂, hu₂⟩
      exact ⟨J₁ ∪ J₂, by simpa [Finset.coe_union] using Set.union_subset hJ₁ hJ₂, mul_mem
        (localSubalgebra_mono d (Finset.coe_subset.mpr Finset.subset_union_left) hu₁)
        (localSubalgebra_mono d (Finset.coe_subset.mpr Finset.subset_union_right) hu₂)⟩
    · rintro _ _ ⟨J₁, hJ₁, hu₁⟩; exact ⟨J₁, hJ₁, star_mem hu₁⟩
  have hstep_x : ∀ a₀ ∈ StarAlgebra.adjoin ℂ (⋃ i ∈ Y, Set.range (siteEmbed d i)),
      ∀ b₀ ∈ StarAlgebra.adjoin ℂ (⋃ i ∈ Y, Set.range (siteEmbed d i)),
      spinSubsetExpectation d Y (a₀ * x * b₀) = a₀ * spinSubsetExpectation d Y x * b₀ := by
    intro a₀ ha₀ b₀ hb₀
    refine quasiLocalSiteAlgebra_induction_on d
      (C := fun u ↦ spinSubsetExpectation d Y (a₀ * u * b₀) =
        a₀ * spinSubsetExpectation d Y u * b₀) x
      (isClosed_eq
        ((spinSubsetExpectation d Y).continuous.comp
          ((continuous_const.mul continuous_id).mul continuous_const))
        ((continuous_const.mul (spinSubsetExpectation d Y).continuous).mul continuous_const))
      fun z ↦ ?_
    obtain ⟨Ja, hJaY, haJ⟩ := hex_fin a₀ ha₀
    obtain ⟨Jb, hJbY, hbJ⟩ := hex_fin b₀ hb₀
    obtain ⟨Kz, hKz⟩ := exists_finset_mem_localSubalgebra d z
    let K := Ja ∪ Jb ∪ Kz
    have haK : a₀ ∈ localSubalgebra d (K : Set Γ) := localSubalgebra_mono d
      (Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left)) haJ
    have hbK : b₀ ∈ localSubalgebra d (K : Set Γ) := localSubalgebra_mono d
      (Finset.coe_subset.mpr (Finset.subset_union_right.trans Finset.subset_union_left)) hbJ
    have hzK : strictEmbed d z ∈ localSubalgebra d (K : Set Γ) :=
      localSubalgebra_mono d (Finset.coe_subset.mpr Finset.subset_union_right) hKz
    have haF : a₀ ∈ localSubalgebra d ((K.filter (· ∈ Y) : Finset Γ) : Set Γ) :=
      localSubalgebra_mono d (fun _ hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hi), hJaY hi⟩) haJ
    have hbF : b₀ ∈ localSubalgebra d ((K.filter (· ∈ Y) : Finset Γ) : Set Γ) :=
      localSubalgebra_mono d (fun _ hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hi), hJbY hi⟩) hbJ
    rw [spinSubsetExpectation_of_mem_localSubalgebra_finset d Y (mul_mem (mul_mem haK hzK) hbK),
      spinSubsetExpectation_of_mem_localSubalgebra_finset d Y hzK,
      spinFinsetExpectation_mul_mul d _ haF _ hbF]
  have hstep_b : ∀ a₀ ∈ StarAlgebra.adjoin ℂ (⋃ i ∈ Y, Set.range (siteEmbed d i)),
      spinSubsetExpectation d Y (a₀ * x * b) = a₀ * spinSubsetExpectation d Y x * b := by
    intro a₀ ha₀
    rw [localSubalgebra_def] at hb
    exact closure_minimal (fun b' hb' ↦ hstep_x a₀ ha₀ b' hb')
      (isClosed_eq
        ((spinSubsetExpectation d Y).continuous.comp (continuous_const.mul continuous_id))
        (continuous_const.mul continuous_id)) hb
  rw [localSubalgebra_def] at ha
  exact closure_minimal (fun a' ha' ↦ hstep_b a' ha')
    (isClosed_eq ((spinSubsetExpectation d Y).continuous.comp
        ((continuous_id.mul continuous_const).mul continuous_const))
      ((continuous_id.mul continuous_const).mul continuous_const)) ha

/-- `spinSubsetExpectation d Y` acts as the identity on `localSubalgebra d Y`. -/
theorem spinSubsetExpectation_eq_self (Y : Set Γ) {a : QuasiLocalSiteAlgebra d}
    (ha : a ∈ localSubalgebra d Y) :
    spinSubsetExpectation d Y a = a := by
  simpa [spinSubsetExpectation_one] using spinSubsetExpectation_mul_mul d Y ha 1 (one_mem _)

/-- `spinSubsetExpectation d Y` is idempotent. -/
theorem spinSubsetExpectation_idem (Y : Set Γ) (x : QuasiLocalSiteAlgebra d) :
    spinSubsetExpectation d Y (spinSubsetExpectation d Y x) = spinSubsetExpectation d Y x :=
  spinSubsetExpectation_eq_self d Y (spinSubsetExpectation_mem_localSubalgebra d Y x)

/-- `spinSubsetExpectation d Y` is positive (preserves `0 ≤ x`). -/
theorem spinSubsetExpectation_nonneg (Y : Set Γ) {x : QuasiLocalSiteAlgebra d} (hx : 0 ≤ x) :
    0 ≤ spinSubsetExpectation d Y x := by
  classical
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  refine quasiLocalSiteAlgebra_induction_on d
    (C := fun u ↦ 0 ≤ spinSubsetExpectation d Y (star u * u)) y
    (isClosed_Ici.preimage ((spinSubsetExpectation d Y).continuous.comp
      (continuous_star.mul continuous_id))) fun w ↦ ?_
  obtain ⟨K, hK⟩ := exists_finset_mem_localSubalgebra d w
  rw [spinSubsetExpectation_of_mem_localSubalgebra_finset d Y (mul_mem (star_mem hK) hK)]
  exact spinFinsetExpectation_nonneg d _ (star_mul_self_nonneg _)

/-- `spinSubsetExpectation d Y` is a conditional expectation onto `localSubalgebra d Y`. -/
theorem isConditionalExpectation_localSubalgebra_spinSubsetExpectation (Y : Set Γ) :
    (localSubalgebra d Y).IsConditionalExpectation (spinSubsetExpectation d Y).toLinearMap := by
  rw [StarSubalgebra.isConditionalExpectation_iff]
  exact ⟨spinSubsetExpectation_one d Y, spinSubsetExpectation_mem_localSubalgebra d Y,
    spinSubsetExpectation_star d Y, fun a ha x b hb ↦ spinSubsetExpectation_mul_mul d Y ha x hb⟩

/-- Right multiplication operator on `QuasiLocalGNS d` associated to
`a : QuasiLocalSiteAlgebra d`. -/
noncomputable def gnsRightMul (d : Γ → ℕ+) (a : QuasiLocalSiteAlgebra d) :
    QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d :=
  ((tracialState d).toGNS.toLinearMap.comp (LinearMap.mulRight ℂ a)).extendOfNorm
    (tracialState d).toGNS.toLinearMap

/-- Unfolding formula for `gnsRightMul d a`. -/
theorem gnsRightMul_def (a : QuasiLocalSiteAlgebra d) :
    gnsRightMul d a =
      ((tracialState d).toGNS.toLinearMap.comp (LinearMap.mulRight ℂ a)).extendOfNorm
        (tracialState d).toGNS.toLinearMap :=
  (rfl)

private lemma gnsRightMul_toGNS (a x : QuasiLocalSiteAlgebra d) :
    gnsRightMul d a ((tracialState d).toGNS x) = (tracialState d).toGNS (x * a) := by
  rw [gnsRightMul_def]
  exact LinearMap.extendOfNorm_eq (tracialState d).denseRange_toGNS
    ⟨‖a‖, fun y ↦ norm_toGNS_mul_le_right d y a⟩ x

/-- Action of `gnsRightMul d a` on GNS orbit vectors. -/
theorem gnsRightMul_apply_hom_vec (a x : QuasiLocalSiteAlgebra d) :
    gnsRightMul d a (quasiLocalGNSHom d x (quasiLocalGNSVec d)) =
      quasiLocalGNSHom d (x * a) (quasiLocalGNSVec d) := by
  rw [gnsHom_apply_gnsVec, gnsHom_apply_gnsVec, gnsRightMul_toGNS]

/-- Action of `gnsRightMul d a` on the canonical GNS vector. -/
@[simp]
theorem gnsRightMul_gnsVec (a : QuasiLocalSiteAlgebra d) :
    gnsRightMul d a (quasiLocalGNSVec d) = quasiLocalGNSHom d a (quasiLocalGNSVec d) := by
  have h := gnsRightMul_apply_hom_vec d a 1
  rw [map_one, one_apply_eq_self, one_mul] at h
  exact h

/-- Operator norm bound `‖gnsRightMul d a‖ ≤ ‖a‖`. -/
theorem norm_gnsRightMul_le (a : QuasiLocalSiteAlgebra d) :
    ‖gnsRightMul d a‖ ≤ ‖a‖ :=
  LinearMap.opNorm_extendOfNorm_le (tracialState d).denseRange_toGNS (norm_nonneg a)
    (fun y ↦ norm_toGNS_mul_le_right d y a)

/-- Right multiplication operators lie in the commutant `(quasiLocalVN d).commutant`. -/
theorem gnsRightMul_mem_commutant (a : QuasiLocalSiteAlgebra d) :
    gnsRightMul d a ∈ (quasiLocalVN d).commutant := by
  rw [quasiLocalVN, NonUnitalStarAlgHom.commutant_vonNeumannAlgebra,
    NonUnitalStarAlgHom.mem_commutant_iff]
  intro b
  refine ContinuousLinearMap.ext fun ξ ↦ congrFun ((tracialState d).denseRange_toGNS.equalizer
    (gnsRightMul d a * quasiLocalGNSHom d b).continuous
    (quasiLocalGNSHom d b * gnsRightMul d a).continuous (funext fun x ↦ ?_)) ξ
  change gnsRightMul d a (quasiLocalGNSHom d b ((tracialState d).toGNS x)) =
    quasiLocalGNSHom d b (gnsRightMul d a ((tracialState d).toGNS x))
  rw [gnsHom_apply_toGNS, gnsRightMul_toGNS, gnsRightMul_toGNS, gnsHom_apply_toGNS, mul_assoc]

/-- Adjoint of `gnsRightMul d a` is `gnsRightMul d (star a)`. -/
theorem gnsRightMul_star_right (a : QuasiLocalSiteAlgebra d) :
    star (gnsRightMul d a) = gnsRightMul d (star a) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
  have hdense := (tracialState d).denseRange_toGNS
  have hξ : ∀ y : QuasiLocalSiteAlgebra d,
      ⟪(tracialState d).toGNS y, (star (gnsRightMul d a)) ξ⟫_ℂ =
        ⟪(tracialState d).toGNS y, gnsRightMul d (star a) ξ⟫_ℂ := fun y ↦
    congrFun (hdense.equalizer
      (continuous_const.inner (star (gnsRightMul d a)).continuous)
      (continuous_const.inner (gnsRightMul d (star a)).continuous) (funext fun x ↦ by
        dsimp only [Function.comp_apply]
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          gnsRightMul_toGNS, gnsRightMul_toGNS, inner_toGNS_eq, inner_toGNS_eq,
          star_mul, mul_assoc]
        have htr := (tracialState_isTracialState d).2 (star a) (star y * x)
        rw [← mul_assoc] at htr; rw [← mul_assoc, htr, mul_assoc])) ξ
  exact congrFun (hdense.equalizer
    (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const) (funext hξ)) η

/-- `quasiLocalGNSVec d` is a cyclic vector for `quasiLocalVN d`. -/
theorem isCyclicVector_quasiLocalVN :
    (quasiLocalVN d).IsCyclicVector (quasiLocalGNSVec d) := by
  rw [VonNeumannAlgebra.isCyclicVector_iff, eq_top_iff]
  intro ξ _
  have hsub : Set.range (fun x ↦ quasiLocalGNSHom d x (quasiLocalGNSVec d)) ⊆
      ((quasiLocalVN d).cyclicSubspace (quasiLocalGNSVec d) : Set (QuasiLocalGNS d)) := by
    rintro _ ⟨x, rfl⟩
    exact VonNeumannAlgebra.apply_mem_cyclicSubspace (apply_mem_quasiLocalVN d x) _
  have hcl := closure_minimal hsub ((quasiLocalVN d).isClosed_cyclicSubspace (quasiLocalGNSVec d))
  rw [(denseRange_quasiLocalGNSHom_gnsVec d).closure_eq] at hcl
  exact hcl (Set.mem_univ ξ)

/-- `quasiLocalGNSVec d` is a separating vector for `quasiLocalVN d`. -/
theorem isSeparatingVector_quasiLocalVN :
    (quasiLocalVN d).IsSeparatingVector (quasiLocalGNSVec d) := by
  rw [VonNeumannAlgebra.isSeparatingVector_iff_isCyclicVector_commutant,
    VonNeumannAlgebra.isCyclicVector_iff, eq_top_iff]
  intro ξ _
  have hsub : Set.range (fun x ↦ quasiLocalGNSHom d x (quasiLocalGNSVec d)) ⊆
      ((quasiLocalVN d).commutant.cyclicSubspace (quasiLocalGNSVec d) :
        Set (QuasiLocalGNS d)) := by
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [← gnsRightMul_gnsVec d x]
    exact VonNeumannAlgebra.apply_mem_cyclicSubspace (gnsRightMul_mem_commutant d x) _
  have hcl := closure_minimal hsub
    ((quasiLocalVN d).commutant.isClosed_cyclicSubspace (quasiLocalGNSVec d))
  rw [(denseRange_quasiLocalGNSHom_gnsVec d).closure_eq] at hcl
  exact hcl (Set.mem_univ ξ)

/-- Local von Neumann algebras on disjoint regions commute elementwise. -/
theorem commute_localVN_of_disjoint {X Y : Set Γ} (hXY : Disjoint X Y)
    {a b : QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d}
    (ha : a ∈ localVN d X) (hb : b ∈ localVN d Y) :
    Commute a b := by
  have hYle : localVN d Y ≤ (localVN d X).commutant := by
    rw [localVN_def, VonNeumannAlgebra.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    have hXle : localVN d X ≤ (VonNeumannAlgebra.adjoin {quasiLocalGNSHom d y}).commutant := by
      rw [localVN_def, VonNeumannAlgebra.adjoin_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      rw [VonNeumannAlgebra.coe_commutant_adjoin]
      rintro z (rfl | hz)
      · exact (commute_localSubalgebra_of_disjoint d hXY hx hy).symm.map (quasiLocalGNSHom d)
      · have hz' : z = quasiLocalGNSHom d (star y) := by
          rw [Set.mem_star, Set.mem_singleton_iff] at hz
          rw [map_star, ← hz, star_star]
        rw [hz']
        exact (commute_localSubalgebra_of_disjoint d hXY hx (star_mem hy)).symm.map
          (quasiLocalGNSHom d)
    exact (VonNeumannAlgebra.le_commutant_comm.mp hXle) (VonNeumannAlgebra.subset_adjoin _ rfl)
  exact (VonNeumannAlgebra.mem_commutant_iff.mp (hYle hb) a ha)

private lemma apply_gnsVec_inner_eq_spinSubsetExpectation (Y : Set Γ)
    (x : QuasiLocalSiteAlgebra d) {η : QuasiLocalGNS d}
    (hη : η ∈ (localVN d Y).cyclicSubspace (quasiLocalGNSVec d)) :
    ⟪η, quasiLocalGNSHom d x (quasiLocalGNSVec d)⟫_ℂ =
      ⟪η, quasiLocalGNSHom d (spinSubsetExpectation d Y x) (quasiLocalGNSVec d)⟫_ℂ := by
  let S : StarSubalgebra ℂ (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d) :=
    (localSubalgebra d Y).map (quasiLocalGNSHom d)
  have hstar : star (S : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d)) ⊆
      (S : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d)) :=
    fun z hz ↦ star_star z ▸ star_mem (Set.mem_star.mp hz)
  have hVN : (localVN d Y : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d)) =
      (S : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d)).centralizer.centralizer := by
    rw [localVN_def]; exact VonNeumannAlgebra.coe_adjoin_of_star_subset hstar
  have hsub_K : ((fun T : QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d ↦
      T (quasiLocalGNSVec d)) '' (localVN d Y : Set _)) ⊆
      closure ((fun a : QuasiLocalSiteAlgebra d ↦
        quasiLocalGNSHom d a (quasiLocalGNSVec d)) '' (localSubalgebra d Y : Set _)) := by
    rintro _ ⟨T, hT, rfl⟩
    have hT' : ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ _ T ∈
        closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ _ ''
          (S : Set _)) := by
      rw [StarSubalgebra.closure_image_toPointwiseConvergenceCLM S, ← hVN]
      exact ⟨T, hT, rfl⟩
    have heval : Continuous (fun A : QuasiLocalGNS d →Lₚₜ[ℂ] QuasiLocalGNS d ↦
        A (quasiLocalGNSVec d)) := continuous_eval_const (quasiLocalGNSVec d)
    refine closure_mono ?_ (image_closure_subset_closure_image heval ⟨_, hT', rfl⟩)
    rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  have hclosed : IsClosed {η : QuasiLocalGNS d |
      ⟪η, quasiLocalGNSHom d x (quasiLocalGNSVec d)⟫_ℂ =
        ⟪η, quasiLocalGNSHom d (spinSubsetExpectation d Y x) (quasiLocalGNSVec d)⟫_ℂ} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hgen : ((fun a : QuasiLocalSiteAlgebra d ↦
      quasiLocalGNSHom d a (quasiLocalGNSVec d)) '' (localSubalgebra d Y : Set _)) ⊆
      {η : QuasiLocalGNS d |
        ⟪η, quasiLocalGNSHom d x (quasiLocalGNSVec d)⟫_ℂ =
          ⟪η, quasiLocalGNSHom d (spinSubsetExpectation d Y x) (quasiLocalGNSVec d)⟫_ℂ} := by
    rintro _ ⟨a, ha, rfl⟩
    change ⟪quasiLocalGNSHom d a (quasiLocalGNSVec d),
        quasiLocalGNSHom d x (quasiLocalGNSVec d)⟫_ℂ =
      ⟪quasiLocalGNSHom d a (quasiLocalGNSVec d),
        quasiLocalGNSHom d (spinSubsetExpectation d Y x) (quasiLocalGNSVec d)⟫_ℂ
    rw [inner_quasiLocalGNSHom_gnsVec, inner_quasiLocalGNSHom_gnsVec,
      ← tracialState_spinSubsetExpectation d Y (star a * x)]
    have hbm := spinSubsetExpectation_mul_mul d Y (star_mem ha) x (one_mem _)
    simpa using congrArg (tracialState d) hbm
  have hKsub : (((localVN d Y).cyclicSubspace (quasiLocalGNSVec d) :
      Submodule ℂ (QuasiLocalGNS d)) : Set (QuasiLocalGNS d)) ⊆
      {η : QuasiLocalGNS d |
        ⟪η, quasiLocalGNSHom d x (quasiLocalGNSVec d)⟫_ℂ =
          ⟪η, quasiLocalGNSHom d (spinSubsetExpectation d Y x) (quasiLocalGNSVec d)⟫_ℂ} := by
    rw [VonNeumannAlgebra.coe_cyclicSubspace]
    exact closure_minimal (hsub_K.trans (closure_minimal hgen hclosed)) hclosed
  exact hKsub hη

private lemma inner_starProjection_cyclicSubspace_eq (Y : Set Γ)
    (x : QuasiLocalSiteAlgebra d) (ξ : QuasiLocalGNS d) :
    ⟪((localVN d Y).cyclicSubspace (quasiLocalGNSVec d)).starProjection ξ,
      quasiLocalGNSHom d x (quasiLocalGNSVec d)⟫_ℂ =
      ⟪ξ, quasiLocalGNSHom d (spinSubsetExpectation d Y x) (quasiLocalGNSVec d)⟫_ℂ := by
  let K := (localVN d Y).cyclicSubspace (quasiLocalGNSVec d)
  have hEx_mem : quasiLocalGNSHom d (spinSubsetExpectation d Y x) (quasiLocalGNSVec d) ∈ K :=
    VonNeumannAlgebra.apply_mem_cyclicSubspace
      (apply_mem_localVN d (spinSubsetExpectation_mem_localSubalgebra d Y x)) _
  calc ⟪K.starProjection ξ, quasiLocalGNSHom d x (quasiLocalGNSVec d)⟫_ℂ
      = ⟪K.starProjection ξ,
          quasiLocalGNSHom d (spinSubsetExpectation d Y x) (quasiLocalGNSVec d)⟫_ℂ :=
        apply_gnsVec_inner_eq_spinSubsetExpectation d Y x (K.starProjection_apply_mem ξ)
    _ = ⟪ξ, K.starProjection
          (quasiLocalGNSHom d (spinSubsetExpectation d Y x) (quasiLocalGNSVec d))⟫_ℂ :=
        K.inner_starProjection_left_eq_right ξ _
    _ = ⟪ξ, quasiLocalGNSHom d (spinSubsetExpectation d Y x) (quasiLocalGNSVec d)⟫_ℂ := by
        rw [Submodule.starProjection_eq_self_iff.mpr hEx_mem]

private lemma apply_gnsVec_mem_cyclicSubspace_compl (X : Set Γ)
    {T : QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d}
    (hTc : T ∈ (localVN d X).commutant) (hTq : T ∈ quasiLocalVN d) :
    T (quasiLocalGNSVec d) ∈ (localVN d Xᶜ).cyclicSubspace (quasiLocalGNSVec d) := by
  classical
  let K := (localVN d Xᶜ).cyclicSubspace (quasiLocalGNSVec d)
  change T (quasiLocalGNSVec d) ∈ (K : Set (QuasiLocalGNS d))
  rw [← ((localVN d Xᶜ).isClosed_cyclicSubspace (quasiLocalGNSVec d)).closure_eq,
    Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp
    ((denseRange_quasiLocalGNSHom_gnsVec d).closure_eq ▸ Set.mem_univ (T (quasiLocalGNSVec d)))
    (ε / 2) (half_pos hε)
  obtain ⟨y, hy, hwy⟩ := Metric.mem_closure_iff.mp
    ((dense_iUnion_range_finsetEmbed d).closure_eq ▸ Set.mem_univ w) (ε / 2) (half_pos hε)
  obtain ⟨_, ⟨F, rfl⟩, M, rfl⟩ := hy
  let z := finsetEmbed d F M
  have hTz : dist (T (quasiLocalGNSVec d)) (quasiLocalGNSHom d z (quasiLocalGNSVec d)) < ε := by
    have hzw : dist (quasiLocalGNSHom d w (quasiLocalGNSVec d))
        (quasiLocalGNSHom d z (quasiLocalGNSVec d)) < ε / 2 := by
      rw [dist_eq_norm, ← sub_apply, ← map_sub]
      calc ‖quasiLocalGNSHom d (w - z) (quasiLocalGNSVec d)‖
          ≤ ‖quasiLocalGNSHom d (w - z)‖ * ‖quasiLocalGNSVec d‖ :=
            (quasiLocalGNSHom d (w - z)).le_opNorm _
        _ = dist w z := by rw [norm_quasiLocalGNSHom, norm_quasiLocalGNSVec, mul_one, dist_eq_norm]
        _ < ε / 2 := hwy
    calc dist (T (quasiLocalGNSVec d)) (quasiLocalGNSHom d z (quasiLocalGNSVec d))
        ≤ dist (T (quasiLocalGNSVec d)) (quasiLocalGNSHom d w (quasiLocalGNSVec d)) +
          dist (quasiLocalGNSHom d w (quasiLocalGNSVec d))
            (quasiLocalGNSHom d z (quasiLocalGNSVec d)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hw hzw
      _ = ε := add_halves ε
  let J := F.filter (· ∈ Xᶜ)
  obtain ⟨n, hn, u, hu_mem, hu_avg⟩ :=
    exists_unitary_spinFinsetExpectation_eq_average d (Finset.filter_subset (· ∈ Xᶜ) F)
  have hu_X : ∀ p : Fin n, (u p : QuasiLocalSiteAlgebra d) ∈ localSubalgebra d X := fun p ↦
    localSubalgebra_mono d (fun _ hi ↦ by
      have hi' := Finset.mem_sdiff.mp hi
      by_contra hiX; exact hi'.2 (Finset.mem_filter.mpr ⟨hi'.1, hiX⟩)) (hu_mem p)
  let Av : QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d :=
    ((n : ℂ)⁻¹) • ∑ p : Fin n,
      quasiLocalGNSHom d (u p : QuasiLocalSiteAlgebra d) *
        gnsRightMul d (star (u p : QuasiLocalSiteAlgebra d))
  have hAv_T : Av (T (quasiLocalGNSVec d)) = T (quasiLocalGNSVec d) := by
    have hterm : ∀ p : Fin n,
        (quasiLocalGNSHom d (u p : QuasiLocalSiteAlgebra d) *
          gnsRightMul d (star (u p : QuasiLocalSiteAlgebra d))) (T (quasiLocalGNSVec d)) =
          T (quasiLocalGNSVec d) := fun p ↦ by
      have hc1 := VonNeumannAlgebra.mem_commutant_iff.mp hTc _ (apply_mem_localVN d (hu_X p))
      have hc2 := VonNeumannAlgebra.mem_commutant_iff.mp
        (gnsRightMul_mem_commutant d (star (u p : QuasiLocalSiteAlgebra d))) T hTq
      change quasiLocalGNSHom d (u p : QuasiLocalSiteAlgebra d)
        (gnsRightMul d (star (u p : QuasiLocalSiteAlgebra d)) (T (quasiLocalGNSVec d))) = _
      have h1 : gnsRightMul d (star (u p : QuasiLocalSiteAlgebra d)) (T (quasiLocalGNSVec d)) =
          T (gnsRightMul d (star (u p : QuasiLocalSiteAlgebra d)) (quasiLocalGNSVec d)) :=
        (congrArg (fun f : QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d ↦ f (quasiLocalGNSVec d)) hc2).symm
      have h2 : quasiLocalGNSHom d (u p : QuasiLocalSiteAlgebra d)
          (T (gnsRightMul d (star (u p : QuasiLocalSiteAlgebra d)) (quasiLocalGNSVec d))) =
          T (quasiLocalGNSHom d (u p : QuasiLocalSiteAlgebra d)
            (gnsRightMul d (star (u p : QuasiLocalSiteAlgebra d)) (quasiLocalGNSVec d))) :=
        congrArg (fun f : QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d ↦
          f (gnsRightMul d (star (u p : QuasiLocalSiteAlgebra d)) (quasiLocalGNSVec d))) hc1
      rw [h1, h2, gnsRightMul_gnsVec]
      have hmul : quasiLocalGNSHom d (u p : QuasiLocalSiteAlgebra d)
          (quasiLocalGNSHom d (star (u p : QuasiLocalSiteAlgebra d)) (quasiLocalGNSVec d)) =
          quasiLocalGNSVec d := by
        change (quasiLocalGNSHom d (u p : QuasiLocalSiteAlgebra d) *
          quasiLocalGNSHom d (star (u p : QuasiLocalSiteAlgebra d))) (quasiLocalGNSVec d) = _
        rw [← map_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self (u p),
          map_one, one_apply_eq_self]
      rw [hmul]
    simp only [Av, smul_apply, sum_apply, hterm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul]
  have hz_mem : z ∈ localSubalgebra d (F : Set Γ) := by
    rw [localSubalgebra_finset d F]; exact ⟨M, rfl⟩
  have hAv_z : Av (quasiLocalGNSHom d z (quasiLocalGNSVec d)) =
      quasiLocalGNSHom d (spinFinsetExpectation d J z) (quasiLocalGNSVec d) := by
    rw [hu_avg z hz_mem, map_smul, map_sum, smul_apply, sum_apply]
    simp only [smul_apply, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change quasiLocalGNSHom d (u p : QuasiLocalSiteAlgebra d)
      (gnsRightMul d (star (u p : QuasiLocalSiteAlgebra d))
        (quasiLocalGNSHom d z (quasiLocalGNSVec d))) = _
    rw [gnsRightMul_apply_hom_vec]
    change (quasiLocalGNSHom d (u p : QuasiLocalSiteAlgebra d) *
      quasiLocalGNSHom d (z * star (u p : QuasiLocalSiteAlgebra d))) (quasiLocalGNSVec d) = _
    rw [← map_mul, mul_assoc]
  have hAv_norm : ‖Av‖ ≤ 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hterm_norm : ∀ p : Fin n,
        ‖quasiLocalGNSHom d (u p : QuasiLocalSiteAlgebra d) *
          gnsRightMul d (star (u p : QuasiLocalSiteAlgebra d))‖ ≤ 1 := fun p ↦ by
      have hu1 : ‖(u p : QuasiLocalSiteAlgebra d)‖ = 1 := CStarRing.norm_coe_unitary (u p)
      calc ‖quasiLocalGNSHom d (u p : QuasiLocalSiteAlgebra d) *
              gnsRightMul d (star (u p : QuasiLocalSiteAlgebra d))‖
          ≤ ‖quasiLocalGNSHom d (u p : QuasiLocalSiteAlgebra d)‖ *
              ‖gnsRightMul d (star (u p : QuasiLocalSiteAlgebra d))‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := by
            rw [norm_quasiLocalGNSHom, hu1, one_mul, one_mul]
            exact (norm_gnsRightMul_le d _).trans (by rw [norm_star, hu1])
        _ = 1 := one_mul 1
    calc ‖Av‖ = (n : ℝ)⁻¹ * ‖∑ p : Fin n,
            quasiLocalGNSHom d (u p : QuasiLocalSiteAlgebra d) *
              gnsRightMul d (star (u p : QuasiLocalSiteAlgebra d))‖ := by
          rw [norm_smul, norm_inv, Complex.norm_natCast]
      _ ≤ (n : ℝ)⁻¹ * ∑ p : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun p _ ↦ hterm_norm p)) (inv_nonneg.mpr hn_pos.le)
      _ = 1 := by simp [inv_mul_cancel₀ hn_pos.ne']
  refine ⟨quasiLocalGNSHom d (spinFinsetExpectation d J z) (quasiLocalGNSVec d),
    VonNeumannAlgebra.apply_mem_cyclicSubspace (apply_mem_localVN d
      (localSubalgebra_mono d (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
        (spinFinsetExpectation_mem_localSubalgebra d J z))) _, ?_⟩
  rw [← hAv_T, ← hAv_z, dist_eq_norm, ← map_sub]
  exact ((Av.le_opNorm _).trans (mul_le_mul_of_nonneg_right hAv_norm (norm_nonneg _))).trans_lt
    (by simpa [dist_eq_norm] using hTz)

/-- Haag duality in the tracial GNS representation:
`(localVN d X).commutant ⊓ quasiLocalVN d = localVN d Xᶜ`. -/
theorem localVN_commutant_inf_quasiLocalVN (X : Set Γ) :
    (localVN d X).commutant ⊓ quasiLocalVN d = localVN d Xᶜ := by
  refine le_antisymm ?_ ?_
  · intro T hT
    obtain ⟨hTc, hTq⟩ := VonNeumannAlgebra.mem_inf.mp hT
    by_cases hT0 : T = 0
    · subst hT0; exact zero_mem _
    have hr : 0 < ‖T‖ := norm_pos_iff.mpr hT0
    let T₁ : QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d := ((‖T‖ : ℂ)⁻¹) • T
    have hT₁_norm : ‖T₁‖ ≤ 1 := by simp [T₁, norm_smul, hr.ne']
    let R : StarSubalgebra ℂ (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d) := (quasiLocalGNSHom d).range
    have hR_bicomm : (R : Set _).centralizer.centralizer = (quasiLocalVN d : Set _) :=
      Set.ext fun T' ↦ (mem_quasiLocalVN_iff d (T := T')).symm
    let Sball : Set (QuasiLocalSiteAlgebra d) := Metric.closedBall 0 1
    let f : QuasiLocalSiteAlgebra d → (QuasiLocalGNS d →WOT[ℂ] QuasiLocalGNS d) :=
      fun x ↦ ContinuousLinearMapWOT.ofCLM (quasiLocalGNSHom d x)
    have hkap : ContinuousLinearMapWOT.ofCLM T₁ ∈ closure (f '' Sball) := by
      have himg : f '' Sball =
          ContinuousLinearMapWOT.ofCLM '' ((R : Set _) ∩ Metric.closedBall 0 1) := by
        ext A; simp only [Set.mem_image, Sball, f, Metric.mem_closedBall, dist_zero_right,
          Set.mem_inter_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨quasiLocalGNSHom d x, ⟨Set.mem_range_self x, ?_⟩, rfl⟩
          rw [norm_quasiLocalGNSHom]; exact hx
        · rintro ⟨_, ⟨⟨x, rfl⟩, hx⟩, rfl⟩
          refine ⟨x, ?_, rfl⟩
          rw [← norm_quasiLocalGNSHom d x]; exact hx
      rw [himg, StarSubalgebra.closure_image_ofCLM_inter_closedBall R, hR_bicomm]
      exact ⟨T₁, ⟨SMulMemClass.smul_mem _ hTq,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hT₁_norm⟩, rfl⟩
    have hne : Filter.NeBot ((Filter.comap f (nhds (ContinuousLinearMapWOT.ofCLM T₁))) ⊓
        Filter.principal Sball) := by
      rw [mem_closure_iff_clusterPt, ClusterPt, ← Filter.map_principal, inf_comm,
        ← Filter.push_pull] at hkap
      have hne' := hkap.of_map
      rwa [inf_comm] at hne'
    let u : Ultrafilter (QuasiLocalSiteAlgebra d) :=
      Ultrafilter.of ((Filter.comap f (nhds (ContinuousLinearMapWOT.ofCLM T₁))) ⊓
        Filter.principal Sball)
    have hu_le := Ultrafilter.of_le ((Filter.comap f (nhds (ContinuousLinearMapWOT.ofCLM T₁))) ⊓
      Filter.principal Sball)
    have hu_f : Filter.Tendsto f u (nhds (ContinuousLinearMapWOT.ofCLM T₁)) :=
      Filter.tendsto_iff_comap.mpr (hu_le.trans inf_le_left)
    have hu_ball : Sball ∈ (u : Filter (QuasiLocalSiteAlgebra d)) :=
      (hu_le.trans inf_le_right) (Filter.mem_principal_self Sball)
    let g : QuasiLocalSiteAlgebra d → (QuasiLocalGNS d →WOT[ℂ] QuasiLocalGNS d) :=
      fun x ↦ ContinuousLinearMapWOT.ofCLM (quasiLocalGNSHom d (spinSubsetExpectation d Xᶜ x))
    have hu_K : (ContinuousLinearMapWOT.ofCLM ''
        ((localVN d Xᶜ : Set _) ∩ Metric.closedBall 0 1)) ∈
        (u.map g : Filter (QuasiLocalGNS d →WOT[ℂ] QuasiLocalGNS d)) :=
      Filter.mem_map.mpr (Filter.mem_of_superset hu_ball fun x hx ↦
        ⟨quasiLocalGNSHom d (spinSubsetExpectation d Xᶜ x),
          ⟨apply_mem_localVN d (spinSubsetExpectation_mem_localSubalgebra d Xᶜ x), by
            rw [Metric.mem_closedBall, dist_zero_right, norm_quasiLocalGNSHom]
            exact (norm_spinSubsetExpectation_apply_le d Xᶜ x).trans
              (by simpa [Sball, Metric.mem_closedBall, dist_zero_right] using hx)⟩, rfl⟩)
    obtain ⟨_, ⟨S₁, ⟨hS₁_mem, _⟩, rfl⟩, hu_g⟩ :=
      ((localVN d Xᶜ).isCompact_image_ofCLM_inter_closedBall 0 1).ultrafilter_le_nhds (u.map g)
        (Filter.le_principal_iff.mpr hu_K)
    let K := (localVN d Xᶜ).cyclicSubspace (quasiLocalGNSVec d)
    let P := K.starProjection
    have hPT₁ : P (T₁ (quasiLocalGNSVec d)) = T₁ (quasiLocalGNSVec d) := by
      have hPT : P (T (quasiLocalGNSVec d)) = T (quasiLocalGNSVec d) :=
        Submodule.starProjection_eq_self_iff.mpr
          (apply_gnsVec_mem_cyclicSubspace_compl d X hTc hTq)
      simp [T₁, map_smul, hPT]
    have hS₁_vec : S₁ (quasiLocalGNSVec d) = T₁ (quasiLocalGNSVec d) := by
      refine ext_inner_left ℂ fun ξ ↦ ?_
      have hlim1 := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hu_f)
        (quasiLocalGNSVec d) (P ξ)
      have hlim2 := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hu_g)
        (quasiLocalGNSVec d) ξ
      dsimp only [f, g, ContinuousLinearMapWOT.ofCLM_apply] at hlim1 hlim2
      have heq : (fun x ↦ ⟪P ξ, quasiLocalGNSHom d x (quasiLocalGNSVec d)⟫_ℂ) =
          (fun x ↦ ⟪ξ, quasiLocalGNSHom d (spinSubsetExpectation d Xᶜ x) (quasiLocalGNSVec d)⟫_ℂ) :=
        funext fun x ↦ inner_starProjection_cyclicSubspace_eq d Xᶜ x ξ
      rw [heq] at hlim1
      calc ⟪ξ, S₁ (quasiLocalGNSVec d)⟫_ℂ
          = ⟪P ξ, T₁ (quasiLocalGNSVec d)⟫_ℂ := tendsto_nhds_unique hlim2 hlim1
        _ = ⟪ξ, P (T₁ (quasiLocalGNSVec d))⟫_ℂ := K.inner_starProjection_left_eq_right ξ _
        _ = ⟪ξ, T₁ (quasiLocalGNSVec d)⟫_ℂ := by rw [hPT₁]
    let S := (‖T‖ : ℂ) • S₁
    have hS_mem : S ∈ localVN d Xᶜ := SMulMemClass.smul_mem _ hS₁_mem
    have hTS_zero : (T - S) (quasiLocalGNSVec d) = 0 := by
      simp only [sub_apply, S, smul_apply, hS₁_vec, T₁,
        smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_smul, sub_self]
    have hTS : T = S := sub_eq_zero.mp ((VonNeumannAlgebra.isSeparatingVector_iff.mp
      (isSeparatingVector_quasiLocalVN d))
      (sub_mem hTq (localVN_le_quasiLocalVN d Xᶜ hS_mem)) hTS_zero)
    exact hTS ▸ hS_mem
  · refine le_inf (fun T hT ↦ VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha ↦
      (commute_localVN_of_disjoint d disjoint_compl_right ha hT).eq) (localVN_le_quasiLocalVN d Xᶜ)

/-- Intersection property: an element of `QuasiLocalSiteAlgebra d` lies in `localVN d X` if and
only if it already lies in `localSubalgebra d X`. -/
theorem mem_localVN_quasiLocalGNSHom_iff (X : Set Γ) (x : QuasiLocalSiteAlgebra d) :
    quasiLocalGNSHom d x ∈ localVN d X ↔ x ∈ localSubalgebra d X := by
  classical
  refine ⟨fun hx ↦ ?_, apply_mem_localVN d⟩
  have hcomm : ∀ u ∈ localSubalgebra d Xᶜ, Commute u x := fun u hu ↦
    quasiLocalGNSHom_injective d (by
      simpa [map_mul] using
        (commute_localVN_of_disjoint d disjoint_compl_left (apply_mem_localVN d hu) hx).eq)
  change x ∈ (localSubalgebra d X : Set (QuasiLocalSiteAlgebra d))
  rw [← (isClosed_localSubalgebra d X).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp
    ((dense_iUnion_range_finsetEmbed d).closure_eq ▸ Set.mem_univ x) ε hε
  obtain ⟨_, ⟨K, rfl⟩, M, rfl⟩ := hy
  let x₁ := finsetEmbed d K M
  have hx₁ : x₁ ∈ localSubalgebra d (K : Set Γ) := by
    rw [localSubalgebra_finset d K]; exact ⟨M, rfl⟩
  let J := K.filter (· ∈ X)
  obtain ⟨n, hn, u, hu_mem, hu_avg⟩ :=
    exists_unitary_spinFinsetExpectation_eq_average d (Finset.filter_subset (· ∈ X) K)
  have hu_Xc : ∀ p : Fin n, (u p : QuasiLocalSiteAlgebra d) ∈ localSubalgebra d Xᶜ := fun p ↦
    localSubalgebra_mono d (fun _ hi ↦ Set.mem_compl fun hiX ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hiX⟩))
      (hu_mem p)
  have hx_avg : x = (n : ℂ)⁻¹ • ∑ p : Fin n,
      (u p : QuasiLocalSiteAlgebra d) * x * star (u p : QuasiLocalSiteAlgebra d) := by
    have hterm : ∀ p : Fin n,
        (u p : QuasiLocalSiteAlgebra d) * x * star (u p : QuasiLocalSiteAlgebra d) = x := fun p ↦ by
      have hc := (hcomm _ (hu_Xc p)).eq
      rw [hc, mul_assoc, ← Unitary.coe_star, Unitary.coe_mul_star_self (u p), mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), one_smul]
  refine ⟨spinFinsetExpectation d J x₁,
    localSubalgebra_mono d (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
      (spinFinsetExpectation_mem_localSubalgebra d J x₁), ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [dist_eq_norm, hx_avg, hu_avg x₁ hx₁, ← smul_sub, ← Finset.sum_sub_distrib]
  have hdiff : ∀ p : Fin n,
      (u p : QuasiLocalSiteAlgebra d) * x * star (u p : QuasiLocalSiteAlgebra d) -
        (u p : QuasiLocalSiteAlgebra d) * x₁ * star (u p : QuasiLocalSiteAlgebra d) =
        (u p : QuasiLocalSiteAlgebra d) * (x - x₁) * star (u p : QuasiLocalSiteAlgebra d) := by
    intro p; noncomm_ring
  simp_rw [hdiff]
  calc ‖(n : ℂ)⁻¹ • ∑ p : Fin n,
          (u p : QuasiLocalSiteAlgebra d) * (x - x₁) * star (u p : QuasiLocalSiteAlgebra d)‖
      = (n : ℝ)⁻¹ * ‖∑ p : Fin n,
          (u p : QuasiLocalSiteAlgebra d) * (x - x₁) * star (u p : QuasiLocalSiteAlgebra d)‖ := by
        rw [norm_smul, norm_inv, Complex.norm_natCast]
    _ ≤ (n : ℝ)⁻¹ * ∑ _p : Fin n, ‖x - x₁‖ := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_))
          (inv_nonneg.mpr hn_pos.le)
        have hu1 : ‖(u p : QuasiLocalSiteAlgebra d)‖ = 1 := CStarRing.norm_coe_unitary (u p)
        calc ‖(u p : QuasiLocalSiteAlgebra d) * (x - x₁) *
                star (u p : QuasiLocalSiteAlgebra d)‖
            ≤ ‖(u p : QuasiLocalSiteAlgebra d) * (x - x₁)‖ *
                ‖star (u p : QuasiLocalSiteAlgebra d)‖ := norm_mul_le _ _
          _ ≤ ‖x - x₁‖ * 1 := by
              rw [CStarRing.norm_coe_unitary_mul, norm_star, hu1]
          _ = ‖x - x₁‖ := mul_one _
    _ = dist x x₁ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, dist_eq_norm]
    _ < ε := hxy

/-! ### Section 4: Separability and AFD Property for Countable Lattices -/

/-- For a countable lattice `Γ`, the tracial GNS Hilbert space `QuasiLocalGNS d` is separable. -/
theorem separableSpace_quasiLocalGNS [Countable Γ] :
    TopologicalSpace.SeparableSpace (QuasiLocalGNS d) := by
  classical
  have hsep_mat : ∀ J : Finset Γ,
      TopologicalSpace.IsSeparable
        (Set.range fun M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ ↦
          quasiLocalGNSHom d (finsetEmbed d J M) (quasiLocalGNSVec d)) := by
    intro J
    let f : Matrix (SpinConfig d J) (SpinConfig d J) ℂ →ₗ[ℂ] QuasiLocalGNS d :=
      { toFun := fun M ↦ quasiLocalGNSHom d (finsetEmbed d J (CStarMatrix.ofMatrix M))
          (quasiLocalGNSVec d)
        map_add' := fun M N ↦ by
          change quasiLocalGNSHom d
            (finsetEmbed d J (CStarMatrix.ofMatrix M + CStarMatrix.ofMatrix N))
            (quasiLocalGNSVec d) = _
          rw [map_add, map_add, add_apply]
        map_smul' := fun c M ↦ by
          change quasiLocalGNSHom d (finsetEmbed d J (c • CStarMatrix.ofMatrix M))
            (quasiLocalGNSVec d) = _
          rw [RingHom.id_apply, map_smul, map_smul, smul_apply] }
    let b := Module.finBasis ℂ (Matrix (SpinConfig d J) (SpinConfig d J) ℂ)
    let g := f.comp b.equivFun.symm.toLinearMap
    have himg : Set.range (fun M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ ↦
        quasiLocalGNSHom d (finsetEmbed d J M) (quasiLocalGNSVec d)) = g '' Set.univ := by
      ext v; simp only [Set.mem_range, Set.mem_image, Set.mem_univ, true_and, g,
        LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      refine ⟨fun ⟨M, hM⟩ ↦ ⟨b.equivFun (CStarMatrix.ofMatrix.symm M), ?_⟩,
        fun ⟨w, hw⟩ ↦ ⟨CStarMatrix.ofMatrix (b.equivFun.symm w), hw⟩⟩
      rw [LinearEquiv.symm_apply_apply]
      simpa [f] using hM
    rw [himg]
    exact (TopologicalSpace.isSeparable_univ_iff.mpr inferInstance).image
      g.continuous_of_finiteDimensional
  have hsep_union := TopologicalSpace.IsSeparable.iUnion hsep_mat
  have hdense : Dense (⋃ J : Finset Γ,
      Set.range fun M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ ↦
        quasiLocalGNSHom d (finsetEmbed d J M) (quasiLocalGNSVec d)) := by
    have hcont_gns : Continuous fun x : QuasiLocalSiteAlgebra d ↦
        quasiLocalGNSHom d x (quasiLocalGNSVec d) :=
      (ContinuousLinearMap.apply ℂ (QuasiLocalGNS d) (quasiLocalGNSVec d)).continuous.comp
        (quasiLocalGNSHom_isometry d).continuous
    have himg : (⋃ J : Finset Γ,
        Set.range fun M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ ↦
          quasiLocalGNSHom d (finsetEmbed d J M) (quasiLocalGNSVec d)) =
        (fun x ↦ quasiLocalGNSHom d x (quasiLocalGNSVec d)) ''
          (⋃ J : Finset Γ, ((finsetEmbed d J).range : Set (QuasiLocalSiteAlgebra d))) := by
      ext v; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image]
      exact ⟨fun ⟨J, M, h⟩ ↦ ⟨finsetEmbed d J M, ⟨J, M, rfl⟩, h⟩,
        fun ⟨_, ⟨J, M, rfl⟩, h⟩ ↦ ⟨J, M, h⟩⟩
    rw [himg, Dense]
    intro v
    have hcl1 : Set.range (fun x ↦ quasiLocalGNSHom d x (quasiLocalGNSVec d)) ⊆
        closure ((fun x ↦ quasiLocalGNSHom d x (quasiLocalGNSVec d)) ''
          (⋃ J : Finset Γ, ((finsetEmbed d J).range : Set (QuasiLocalSiteAlgebra d)))) := by
      rintro _ ⟨x, rfl⟩
      exact image_closure_subset_closure_image hcont_gns
        ⟨x, (dense_iUnion_range_finsetEmbed d).closure_eq ▸ Set.mem_univ x, rfl⟩
    have hcl2 := closure_minimal hcl1 isClosed_closure
    rw [(denseRange_quasiLocalGNSHom_gnsVec d).closure_eq] at hcl2
    exact hcl2 (Set.mem_univ v)
  obtain ⟨s, hs_count, hs_sub⟩ := hsep_union
  refine ⟨⟨s, hs_count, fun v ↦ ?_⟩⟩
  have hcl := closure_minimal hs_sub isClosed_closure
  rw [hdense.closure_eq] at hcl
  exact hcl (Set.mem_univ v)

/-- On a countable lattice `Γ`, every local von Neumann algebra `localVN d X` is approximately
finite-dimensional (AFD). -/
theorem localVN_isAFD [Countable Γ] (X : Set Γ) : (localVN d X).IsAFD := by
  classical
  by_cases hX : X.Nonempty
  · have : Nonempty X := hX.to_subtype
    obtain ⟨e, he⟩ := exists_surjective_nat X
    let J : ℕ → Finset Γ := fun n ↦ (Finset.range (n + 1)).image fun k ↦ (e k : Γ)
    let F : ℕ → StarSubalgebra ℂ (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d) :=
      fun n ↦ (localSubalgebra d (J n : Set Γ)).map (quasiLocalGNSHom d)
    rw [VonNeumannAlgebra.isAFD_iff]
    refine ⟨F, fun m n hmn ↦ StarSubalgebra.map_mono (localSubalgebra_mono d
      (Finset.coe_subset.mpr (Finset.image_subset_image
        (Finset.range_mono (Nat.add_le_add_right hmn 1))))), fun n ↦ ?_, ?_⟩
    · have _ : FiniteDimensional ℂ (localSubalgebra d (J n : Set Γ)) :=
        finiteDimensional_localSubalgebra_finset d (J n)
      let g : localSubalgebra d (J n : Set Γ) →ₗ[ℂ] F n :=
        { toFun := fun x ↦ ⟨quasiLocalGNSHom d x.1, x.1, x.2, rfl⟩
          map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun c x ↦ Subtype.ext (map_smul _ _ _) }
      exact Module.Finite.of_surjective g fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
    · refine le_antisymm ?_ ?_
      · rw [VonNeumannAlgebra.adjoin_le_iff]
        rintro _ ⟨_, ⟨n, rfl⟩, x, hx, rfl⟩
        exact apply_mem_localVN d (localSubalgebra_mono d (fun _ hi ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi; exact (e k).2) hx)
      · rw [localVN_eq_adjoin_siteEmbed, VonNeumannAlgebra.adjoin_le_iff]
        rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨hi, rfl⟩, a, rfl⟩
        obtain ⟨n, hn⟩ := he ⟨i, hi⟩
        have hiJ : i ∈ J n := Finset.mem_image.mpr
          ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), congrArg Subtype.val hn⟩
        exact VonNeumannAlgebra.subset_adjoin _
          (Set.mem_iUnion.mpr ⟨n, siteEmbed d i a, siteEmbed_mem_localSubalgebra d hiJ a, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hX, localVN_empty]
    exact VonNeumannAlgebra.isAFD_bot

/-- On a countable lattice `Γ`, the global von Neumann algebra `quasiLocalVN d` is AFD. -/
theorem quasiLocalVN_isAFD [Countable Γ] : (quasiLocalVN d).IsAFD := by
  rw [← localVN_univ d]
  exact localVN_isAFD d Set.univ

end

end CStarAlgebra
