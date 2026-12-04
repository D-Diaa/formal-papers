/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Diffeomorphism.Isotopy
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.WeakWhitney
public import TauCeti.Geometry.Symplectic.Manifold.Sphere

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Symplectic Mapping Class Groups, Exact-Sequence Descent, and Infinite Generation

For a compact smooth manifold $M$ modelled on a locally compact real normed space $E$ and a smooth
two-form $\sigma \in \Omega^2(M)$, this module develops the symplectic mapping class group
$\pi_0\,\mathrm{Symp}(M, \sigma)$, its smoothly trivial kernel $K(M, \sigma)$, functorial
conjugation across symplectomorphisms, exact-sequence quotient descent, normal-generation
triviality, and a Noetherian infinite-generation criterion via coordinate products. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Symplectic.diffeomorphStabilizerCongr`: conjugation isomorphism
  $\mathrm{Symp}(M_1, \sigma_1) \simeq^* \mathrm{Symp}(M_2, \sigma_2)$.
- `PaperLib.Symplectic.sympJoinedOneSubgroup`, `PaperLib.Symplectic.SymplecticMappingClassGroup`,
  `PaperLib.Symplectic.symplecticMappingClassMk`,
  `PaperLib.Symplectic.symplecticMappingClassGroupEquivZerothHomotopy`: the path-component subgroup
  $\mathrm{Symp}_0(M, \sigma) \trianglelefteq \mathrm{Symp}(M, \sigma)$, the quotient
  $\pi_0\,\mathrm{Symp}(M, \sigma)$, its quotient projection, and its identification with
  `ZerothHomotopy`.
- `PaperLib.Symplectic.symplecticToDiffPathMCGHom`,
  `PaperLib.Symplectic.symplecticMappingClassKernel`,
  `PaperLib.Symplectic.symplecticMappingClassGroupCongr`,
  `PaperLib.Symplectic.symplecticMappingClassKernelCongr`: comparison to the smooth path mapping
  class group, the smoothly trivial kernel $K(M, \sigma)$, and conjugation functoriality.
- `PaperLib.MonoidHom.descendToRange`, `PaperLib.MonoidHom.descendToRangeOfExact`: unique
  quotient descent of group homomorphisms to the image of a morphism or exact sequence.
- `PaperLib.Symplectic.sphereRotationZLinear`, `PaperLib.Symplectic.sphereRotationZ`,
  `PaperLib.Symplectic.sphereHalfTurn`: axial rotation symplectomorphisms of
  $(S^2, \omega_{\mathrm{area}})$.

## Main results

- `PaperLib.Symplectic.continuousMul_diffeomorphStabilizer`,
  `PaperLib.Symplectic.instNormalSympJoinedOneSubgroup`: joint continuity of multiplication on
  $\mathrm{Symp}(M, \sigma)$ in the weak Whitney topology and normality of
  $\mathrm{Symp}_0(M, \sigma)$.
- `PaperLib.MonoidHom.eq_one_of_normalClosure_eq_top`: normal-generation triviality criterion.
- `PaperLib.Symplectic.not_fg_of_single_mem_range`,
  `PaperLib.Symplectic.not_fg_of_finsupp_le_range`,
  `PaperLib.Symplectic.not_fg_of_zmod_two_single_mem_range`,
  `PaperLib.Symplectic.not_fg_of_int_single_mem_range`,
  `PaperLib.Symplectic.not_fg_range_of_exact_single_mem_range`: Noetherian infinite-generation
  criteria via coordinate products.
- `PaperLib.Symplectic.fg_multiplicative_fin_two_zmod_two`,
  `PaperLib.Symplectic.not_fg_multiplicative_finsupp_nat_zmod_two`,
  `PaperLib.Symplectic.sphereRotationZ_mem_diffeomorphStabilizer`,
  `PaperLib.Symplectic.sphereHalfTurn_mem_sympJoinedOneSubgroup`,
  `PaperLib.Symplectic.nontrivial_diffeomorphStabilizer_sphereAreaForm`,
  `PaperLib.Symplectic.nontrivial_sympJoinedOneSubgroup_sphereAreaForm`: finite-index sharpness,
  infinite direct-sum witness, and nontriviality of $\mathrm{Symp}_0(S^2, \omega_{\mathrm{area}})$.

## References

- A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Comment. Math. Helv. **53** (1978), 174–227, doi:10.1007/bf02566074.
- P. Seidel, *Lagrangian two-spheres can be symplectically knotted*, J. Differential Geom. **52**
  (1999), 145–171, doi:10.4310/jdg/1214425219.
- P. Seidel, *Lectures on Four-Dimensional Dehn Twists*, in *Symplectic 4-Manifolds and Algebraic
  Surfaces*, Lecture Notes in Math. 1938, Springer, 2008, 231–267,
  doi:10.1007/978-3-540-78279-7_4.
- P. Seidel, *Fukaya Categories and Picard-Lefschetz Theory*, European Mathematical Society, 2008,
  doi:10.4171/063.
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, doi:10.1093/oso/9780198794899.001.0001.
-/

public section

noncomputable section

open Function Matrix Metric Module Set TauCeti Topology
open scoped ContDiff EuclideanSpace Manifold

namespace PaperLib.Symplectic

/-! ### Conjugation of form-stabilizer subgroups -/

section StabilizerCongr

variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- Conjugating by $e \colon M_1 \simeq_m M_2$ with $e^* \sigma_2 = \sigma_1$ preserves stabilizer
membership. -/
theorem diffCongr_mem_diffeomorphStabilizer_iff (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂}
    (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁) (φ : M₁ ≃ₘ⟮I₁, I₁⟯ M₁) :
    Diffeomorph.diffCongr e φ ∈ SmoothForm.diffeomorphStabilizer σ₂ ↔
      φ ∈ SmoothForm.diffeomorphStabilizer σ₁ := by
  rw [SmoothForm.mem_diffeomorphStabilizer, SmoothForm.mem_diffeomorphStabilizer,
    Diffeomorph.diffCongr_apply, SmoothForm.mpullback_trans, SmoothForm.mpullback_trans, he]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ← he, SmoothForm.mpullback_symm_mpullback]⟩
  simpa only [SmoothForm.mpullback_mpullback_symm, he] using
    congrArg (SmoothForm.mpullback e e.contMDiff) h

/-- Group isomorphism $\mathrm{Symp}(M_1, \sigma_1) \simeq^* \mathrm{Symp}(M_2, \sigma_2)$
induced by conjugation along $e \colon M_1 \simeq_m M_2$ with $e^* \sigma_2 = \sigma_1$. -/
@[expose] def diffeomorphStabilizerCongr (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) {σ₁ : SmoothTwoForm I₁ M₁}
    {σ₂ : SmoothTwoForm I₂ M₂} (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁) :
    SmoothForm.diffeomorphStabilizer σ₁ ≃* SmoothForm.diffeomorphStabilizer σ₂ where
  toFun φ := ⟨Diffeomorph.diffCongr e φ.1,
    (diffCongr_mem_diffeomorphStabilizer_iff e he φ.1).mpr φ.2⟩
  invFun ψ := ⟨Diffeomorph.diffCongr e.symm ψ.1,
    (diffCongr_mem_diffeomorphStabilizer_iff e.symm
      (SmoothForm.mpullback_symm_eq_of_mpullback_eq he) ψ.1).mpr ψ.2⟩
  left_inv φ := Subtype.ext <| by
    change Diffeomorph.diffCongr e.symm (Diffeomorph.diffCongr e φ.1) = φ.1
    rw [← Diffeomorph.diffCongr_symm, MulEquiv.symm_apply_apply]
  right_inv ψ := Subtype.ext <| by
    change Diffeomorph.diffCongr e (Diffeomorph.diffCongr e.symm ψ.1) = ψ.1
    rw [← Diffeomorph.diffCongr_symm, MulEquiv.apply_symm_apply]
  map_mul' φ₁ φ₂ := Subtype.ext <| map_mul (Diffeomorph.diffCongr e) φ₁.1 φ₂.1

/-- Definitional formula for `PaperLib.Symplectic.diffeomorphStabilizerCongr`. -/
theorem diffeomorphStabilizerCongr_def (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) {σ₁ : SmoothTwoForm I₁ M₁}
    {σ₂ : SmoothTwoForm I₂ M₂} (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁)
    (φ : SmoothForm.diffeomorphStabilizer σ₁) :
    diffeomorphStabilizerCongr e he φ =
      ⟨Diffeomorph.diffCongr e φ.1,
        (diffCongr_mem_diffeomorphStabilizer_iff e he φ.1).mpr φ.2⟩ := rfl

/-- Underlying diffeomorphism of `PaperLib.Symplectic.diffeomorphStabilizerCongr`. -/
@[simp, grind =]
theorem coe_diffeomorphStabilizerCongr (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) {σ₁ : SmoothTwoForm I₁ M₁}
    {σ₂ : SmoothTwoForm I₂ M₂} (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁)
    (φ : SmoothForm.diffeomorphStabilizer σ₁) :
    (diffeomorphStabilizerCongr e he φ : M₂ ≃ₘ⟮I₂, I₂⟯ M₂) = Diffeomorph.diffCongr e φ.1 := rfl

/-- Underlying diffeomorphism of the inverse of `PaperLib.Symplectic.diffeomorphStabilizerCongr`. -/
@[simp, grind =]
theorem coe_diffeomorphStabilizerCongr_symm (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) {σ₁ : SmoothTwoForm I₁ M₁}
    {σ₂ : SmoothTwoForm I₂ M₂} (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁)
    (ψ : SmoothForm.diffeomorphStabilizer σ₂) :
    ((diffeomorphStabilizerCongr e he).symm ψ : M₁ ≃ₘ⟮I₁, I₁⟯ M₁) =
      Diffeomorph.diffCongr e.symm ψ.1 := rfl

end StabilizerCongr

/-! ### Symplectomorphism path-component subgroup and $\pi_0\,\mathrm{Symp}(M, \sigma)$ -/

section SymplecticMappingClassGroup

open scoped TauCeti.DiffeomorphWeakWhitney

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]

/-- Multiplication on the stabilizer subgroup of a smooth two-form is jointly continuous for the
weak Whitney subspace topology. -/
theorem continuousMul_diffeomorphStabilizer (σ : SmoothTwoForm I M) :
    ContinuousMul (SmoothForm.diffeomorphStabilizer σ) :=
  Topology.IsInducing.subtypeVal.continuousMul (SmoothForm.diffeomorphStabilizer σ).subtype

attribute [scoped instance] continuousMul_diffeomorphStabilizer

/-- The **symplectic path-component subgroup** $\mathrm{Symp}_0(M, \sigma) \le
\mathrm{Symp}(M, \sigma)$ of symplectomorphisms joined by a continuous path to $1$ in the weak
Whitney $C^\infty$ subspace topology. -/
@[expose] def sympJoinedOneSubgroup (σ : SmoothTwoForm I M) :
    Subgroup (SmoothForm.diffeomorphStabilizer σ) where
  toSubmonoid := Submonoid.pathComponentOne (SmoothForm.diffeomorphStabilizer σ)
  inv_mem' {f} := fun ⟨γ⟩ ↦
    ⟨(γ.symm.map (continuous_const_mul f⁻¹)).cast (inv_mul_cancel f).symm (mul_one f⁻¹).symm⟩

/-- Underlying submonoid of `PaperLib.Symplectic.sympJoinedOneSubgroup` as
`Submonoid.pathComponentOne`. -/
theorem sympJoinedOneSubgroup_def (σ : SmoothTwoForm I M) :
    (sympJoinedOneSubgroup σ).toSubmonoid =
      Submonoid.pathComponentOne (SmoothForm.diffeomorphStabilizer σ) := rfl

/-- Underlying set of `PaperLib.Symplectic.sympJoinedOneSubgroup` as the path component of `1`. -/
@[simp]
theorem coe_sympJoinedOneSubgroup (σ : SmoothTwoForm I M) :
    (sympJoinedOneSubgroup σ : Set (SmoothForm.diffeomorphStabilizer σ)) =
      pathComponent (1 : SmoothForm.diffeomorphStabilizer σ) := rfl

/-- Membership in `PaperLib.Symplectic.sympJoinedOneSubgroup` means being joined by a continuous
path to `1`. -/
@[simp, grind =]
theorem mem_sympJoinedOneSubgroup_iff {σ : SmoothTwoForm I M}
    {f : SmoothForm.diffeomorphStabilizer σ} :
    f ∈ sympJoinedOneSubgroup σ ↔ Joined 1 f := Iff.rfl

/-- On a compact smooth manifold with locally compact model space, $\mathrm{Symp}_0(M, \sigma)$ is
normal in $\mathrm{Symp}(M, \sigma)$. -/
instance instNormalSympJoinedOneSubgroup (σ : SmoothTwoForm I M) :
    (sympJoinedOneSubgroup σ).Normal where
  conj_mem _ := fun ⟨γ⟩ g ↦
    ⟨(γ.map ((continuous_const_mul g).mul continuous_const)).cast (by simp) rfl⟩

/-- Two elements of $\mathrm{Symp}(M, \sigma)$ are path-joined iff
$f^{-1} g \in \mathrm{Symp}_0(M, \sigma)$. -/
theorem joined_iff_inv_mul_mem_sympJoinedOneSubgroup {σ : SmoothTwoForm I M}
    {f g : SmoothForm.diffeomorphStabilizer σ} :
    Joined f g ↔ f⁻¹ * g ∈ sympJoinedOneSubgroup σ := by
  rw [mem_sympJoinedOneSubgroup_iff]
  exact ⟨fun ⟨γ⟩ ↦ ⟨(γ.map (continuous_const_mul f⁻¹)).cast (inv_mul_cancel f).symm rfl⟩,
    fun ⟨γ⟩ ↦ ⟨(γ.map (continuous_const_mul f)).cast (mul_one f).symm
      (mul_inv_cancel_left f g).symm⟩⟩

/-- The **symplectic mapping class group**
$\pi_0\,\mathrm{Symp}(M, \sigma) = \mathrm{Symp}(M, \sigma) / \mathrm{Symp}_0(M, \sigma)$. -/
abbrev SymplecticMappingClassGroup (σ : SmoothTwoForm I M) : Type _ :=
  (SmoothForm.diffeomorphStabilizer σ) ⧸ sympJoinedOneSubgroup σ

/-- Canonical quotient homomorphism
$[\cdot] \colon \mathrm{Symp}(M, \sigma) \twoheadrightarrow \pi_0\,\mathrm{Symp}(M, \sigma)$. -/
@[expose] def symplecticMappingClassMk (σ : SmoothTwoForm I M) :
    SmoothForm.diffeomorphStabilizer σ →* SymplecticMappingClassGroup σ :=
  QuotientGroup.mk' (sympJoinedOneSubgroup σ)

/-- Explicit definition of `PaperLib.Symplectic.symplecticMappingClassMk` as `QuotientGroup.mk'`. -/
theorem symplecticMappingClassMk_def (σ : SmoothTwoForm I M) :
    symplecticMappingClassMk σ = QuotientGroup.mk' (sympJoinedOneSubgroup σ) := rfl

/-- Evaluating `PaperLib.Symplectic.symplecticMappingClassMk` on `f` gives its coset. -/
theorem coe_symplecticMappingClassMk (σ : SmoothTwoForm I M)
    (f : SmoothForm.diffeomorphStabilizer σ) :
    symplecticMappingClassMk σ f = (f : SymplecticMappingClassGroup σ) := rfl

/-- The projection $\mathrm{Symp}(M, \sigma) \to \pi_0\,\mathrm{Symp}(M, \sigma)$ is surjective. -/
theorem symplecticMappingClassMk_surjective (σ : SmoothTwoForm I M) :
    Surjective (symplecticMappingClassMk σ) :=
  QuotientGroup.mk'_surjective (sympJoinedOneSubgroup σ)

/-- The kernel of `PaperLib.Symplectic.symplecticMappingClassMk` is
`PaperLib.Symplectic.sympJoinedOneSubgroup`. -/
@[simp]
theorem ker_symplecticMappingClassMk (σ : SmoothTwoForm I M) :
    (symplecticMappingClassMk σ).ker = sympJoinedOneSubgroup σ :=
  QuotientGroup.ker_mk' (sympJoinedOneSubgroup σ)

/-- A symplectic mapping class `[f]` is `1` iff `f ∈ sympJoinedOneSubgroup σ`. -/
@[simp, grind =]
theorem symplecticMappingClassMk_eq_one_iff {σ : SmoothTwoForm I M}
    {f : SmoothForm.diffeomorphStabilizer σ} :
    symplecticMappingClassMk σ f = 1 ↔ f ∈ sympJoinedOneSubgroup σ :=
  QuotientGroup.eq_one_iff f

/-- Two symplectomorphisms have equal mapping class iff `f⁻¹ * g ∈ sympJoinedOneSubgroup σ`. -/
theorem symplecticMappingClassMk_eq_iff {σ : SmoothTwoForm I M}
    {f g : SmoothForm.diffeomorphStabilizer σ} :
    symplecticMappingClassMk σ f = symplecticMappingClassMk σ g ↔
      f⁻¹ * g ∈ sympJoinedOneSubgroup σ :=
  QuotientGroup.eq

/-- Two symplectomorphisms have equal mapping class iff they are path-joined in
$\mathrm{Symp}(M, \sigma)$. -/
theorem symplecticMappingClassMk_eq_iff_joined {σ : SmoothTwoForm I M}
    {f g : SmoothForm.diffeomorphStabilizer σ} :
    symplecticMappingClassMk σ f = symplecticMappingClassMk σ g ↔ Joined f g :=
  symplecticMappingClassMk_eq_iff.trans joined_iff_inv_mul_mem_sympJoinedOneSubgroup.symm

/-- Canonical bijection identifying `PaperLib.Symplectic.SymplecticMappingClassGroup σ` with
`ZerothHomotopy (SmoothForm.diffeomorphStabilizer σ)`. -/
@[expose] def symplecticMappingClassGroupEquivZerothHomotopy (σ : SmoothTwoForm I M) :
    SymplecticMappingClassGroup σ ≃ ZerothHomotopy (SmoothForm.diffeomorphStabilizer σ) where
  toFun := Quotient.lift ZerothHomotopy.mk fun _ _ h ↦
    Quotient.sound (joined_iff_inv_mul_mem_sympJoinedOneSubgroup.mpr
      (QuotientGroup.leftRel_apply.mp h))
  invFun := ZerothHomotopy.lift (symplecticMappingClassMk σ) fun _ _ p ↦
    symplecticMappingClassMk_eq_iff_joined.mpr ⟨p⟩
  left_inv q := by induction q using QuotientGroup.induction_on with | H _ => rfl
  right_inv c := by induction c with | mk _ => rfl

/-- Forward evaluation of `symplecticMappingClassGroupEquivZerothHomotopy` on cosets. -/
@[simp, grind =]
theorem symplecticMappingClassGroupEquivZerothHomotopy_mk (σ : SmoothTwoForm I M)
    (f : SmoothForm.diffeomorphStabilizer σ) :
    symplecticMappingClassGroupEquivZerothHomotopy σ (symplecticMappingClassMk σ f) =
      ZerothHomotopy.mk f := rfl

/-- Inverse evaluation of `symplecticMappingClassGroupEquivZerothHomotopy` on path components. -/
@[simp, grind =]
theorem symplecticMappingClassGroupEquivZerothHomotopy_symm_mk (σ : SmoothTwoForm I M)
    (f : SmoothForm.diffeomorphStabilizer σ) :
    (symplecticMappingClassGroupEquivZerothHomotopy σ).symm (ZerothHomotopy.mk f) =
      symplecticMappingClassMk σ f := rfl

/-- Every continuous path to $1$ in $\mathrm{Symp}(M, \sigma)$ maps to a continuous path to $1$ in
$\mathrm{Diff}^\infty(M)$. -/
theorem sympJoinedOneSubgroup_map_le_joinedOneSubgroup (σ : SmoothTwoForm I M) :
    (sympJoinedOneSubgroup σ).map (SmoothForm.diffeomorphStabilizer σ).subtype ≤
      Diffeomorph.joinedOneSubgroup I M ∞ := by
  rintro _ ⟨_, ⟨γ⟩, rfl⟩; exact ⟨γ.map continuous_subtype_val⟩

/-- Canonical comparison homomorphism $\pi_0\,\mathrm{Symp}(M, \sigma) \to
\mathrm{Diff}^\infty(M) / \mathrm{Diff}_{\mathrm{path}}^\infty(M)$. -/
@[expose] def symplecticToDiffPathMCGHom (σ : SmoothTwoForm I M) :
    SymplecticMappingClassGroup σ →*
      (M ≃ₘ^∞⟮I, I⟯ M) ⧸ Diffeomorph.joinedOneSubgroup I M ∞ :=
  QuotientGroup.map (sympJoinedOneSubgroup σ) (Diffeomorph.joinedOneSubgroup I M ∞)
    (SmoothForm.diffeomorphStabilizer σ).subtype
    (Subgroup.map_le_iff_le_comap.mp (sympJoinedOneSubgroup_map_le_joinedOneSubgroup σ))

/-- Explicit definition of `PaperLib.Symplectic.symplecticToDiffPathMCGHom` via
`QuotientGroup.map`. -/
theorem symplecticToDiffPathMCGHom_def (σ : SmoothTwoForm I M) :
    symplecticToDiffPathMCGHom σ =
      QuotientGroup.map (sympJoinedOneSubgroup σ) (Diffeomorph.joinedOneSubgroup I M ∞)
        (SmoothForm.diffeomorphStabilizer σ).subtype
        (Subgroup.map_le_iff_le_comap.mp (sympJoinedOneSubgroup_map_le_joinedOneSubgroup σ)) :=
  rfl

/-- Evaluation of `PaperLib.Symplectic.symplecticToDiffPathMCGHom` on a mapping class `[f]`. -/
@[simp, grind =]
theorem symplecticToDiffPathMCGHom_mk (σ : SmoothTwoForm I M)
    (f : SmoothForm.diffeomorphStabilizer σ) :
    symplecticToDiffPathMCGHom σ (symplecticMappingClassMk σ f) =
      (f.1 : (M ≃ₘ^∞⟮I, I⟯ M) ⧸ Diffeomorph.joinedOneSubgroup I M ∞) := rfl

/-- The **smoothly trivial symplectic mapping class group**
$K(M, \sigma) = \ker\bigl[\pi_0\,\mathrm{Symp}(M, \sigma) \to \pi_0\,\mathrm{Diff}(M)\bigr]$. -/
@[expose] def symplecticMappingClassKernel (σ : SmoothTwoForm I M) :
    Subgroup (SymplecticMappingClassGroup σ) :=
  (symplecticToDiffPathMCGHom σ).ker

/-- Explicit definition of `PaperLib.Symplectic.symplecticMappingClassKernel` as a kernel. -/
theorem symplecticMappingClassKernel_def (σ : SmoothTwoForm I M) :
    symplecticMappingClassKernel σ = (symplecticToDiffPathMCGHom σ).ker := rfl

/-- Membership in `PaperLib.Symplectic.symplecticMappingClassKernel` means lying in the kernel of
`symplecticToDiffPathMCGHom`. -/
@[simp, grind =]
theorem mem_symplecticMappingClassKernel_iff {σ : SmoothTwoForm I M}
    {q : SymplecticMappingClassGroup σ} :
    q ∈ symplecticMappingClassKernel σ ↔ symplecticToDiffPathMCGHom σ q = 1 := Iff.rfl

/-- A class $[f]$ lies in $K(M, \sigma)$ iff $f$ is joined by a continuous path to $1$ in
$\mathrm{Diff}^\infty(M)$. -/
theorem mem_symplecticMappingClassKernel_mk_iff {σ : SmoothTwoForm I M}
    {f : SmoothForm.diffeomorphStabilizer σ} :
    symplecticMappingClassMk σ f ∈ symplecticMappingClassKernel σ ↔
      Joined (1 : M ≃ₘ^∞⟮I, I⟯ M) f.1 := by
  rw [mem_symplecticMappingClassKernel_iff, symplecticToDiffPathMCGHom_mk,
    QuotientGroup.eq_one_iff, Diffeomorph.mem_joinedOneSubgroup_iff]

end SymplecticMappingClassGroup

/-! ### Functorial conjugation on $\pi_0\,\mathrm{Symp}(M, \sigma)$ and $K(M, \sigma)$ -/

section Functoriality

open scoped TauCeti.DiffeomorphWeakWhitney

variable {E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [LocallyCompactSpace E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [CompactSpace M₁] [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [LocallyCompactSpace E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [CompactSpace M₂] [IsManifold I₂ ∞ M₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [LocallyCompactSpace E₃] [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  [CompactSpace M₃] [IsManifold I₃ ∞ M₃]

/-- Conjugation on form stabilizers is continuous for the weak Whitney subspace topologies. -/
@[fun_prop]
theorem continuous_diffeomorphStabilizerCongr (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂}
    (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁) :
    Continuous (diffeomorphStabilizerCongr e he) :=
  ((Diffeomorph.continuous_diffCongr e).comp continuous_subtype_val).subtype_mk _

/-- Conjugation by a symplectomorphism $e$ maps $\mathrm{Symp}_0(M_1, \sigma_1)$ onto
$\mathrm{Symp}_0(M_2, \sigma_2)$. -/
theorem map_sympJoinedOneSubgroup_diffeomorphStabilizerCongr (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂}
    (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁) :
    (sympJoinedOneSubgroup σ₁).map (diffeomorphStabilizerCongr e he).toMonoidHom =
      sympJoinedOneSubgroup σ₂ := by
  ext ψ
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_sympJoinedOneSubgroup_iff]
  constructor
  · rintro ⟨_, ⟨γ⟩, rfl⟩
    exact ⟨(γ.map (continuous_diffeomorphStabilizerCongr e he)).cast
      (map_one (diffeomorphStabilizerCongr e he)).symm rfl⟩
  · rintro ⟨γ⟩
    have hcont : Continuous (diffeomorphStabilizerCongr e he).symm :=
      (continuous_diffeomorphStabilizerCongr e.symm
        (SmoothForm.mpullback_symm_eq_of_mpullback_eq he)).congr fun _ ↦ Subtype.ext rfl
    exact ⟨(diffeomorphStabilizerCongr e he).symm ψ,
      ⟨(γ.map hcont).cast (map_one (diffeomorphStabilizerCongr e he).symm).symm rfl⟩,
      (diffeomorphStabilizerCongr e he).apply_symm_apply ψ⟩

/-- Group isomorphism $\pi_0\,\mathrm{Symp}(M_1, \sigma_1) \simeq^*
\pi_0\,\mathrm{Symp}(M_2, \sigma_2)$ induced by conjugation along $e \colon M_1 \simeq_m M_2$ with
$e^* \sigma_2 = \sigma_1$. -/
@[expose] def symplecticMappingClassGroupCongr (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) {σ₁ : SmoothTwoForm I₁ M₁}
    {σ₂ : SmoothTwoForm I₂ M₂} (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁) :
    SymplecticMappingClassGroup σ₁ ≃* SymplecticMappingClassGroup σ₂ :=
  QuotientGroup.congr (sympJoinedOneSubgroup σ₁) (sympJoinedOneSubgroup σ₂)
    (diffeomorphStabilizerCongr e he)
    (map_sympJoinedOneSubgroup_diffeomorphStabilizerCongr e he)

/-- Explicit definition of `PaperLib.Symplectic.symplecticMappingClassGroupCongr`. -/
theorem symplecticMappingClassGroupCongr_def (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) {σ₁ : SmoothTwoForm I₁ M₁}
    {σ₂ : SmoothTwoForm I₂ M₂} (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁) :
    symplecticMappingClassGroupCongr e he =
      QuotientGroup.congr (sympJoinedOneSubgroup σ₁) (sympJoinedOneSubgroup σ₂)
        (diffeomorphStabilizerCongr e he)
        (map_sympJoinedOneSubgroup_diffeomorphStabilizerCongr e he) := rfl

/-- Evaluating `PaperLib.Symplectic.symplecticMappingClassGroupCongr` on a mapping class `[φ]`. -/
@[simp, grind =]
theorem symplecticMappingClassGroupCongr_mk (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) {σ₁ : SmoothTwoForm I₁ M₁}
    {σ₂ : SmoothTwoForm I₂ M₂} (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁)
    (φ : SmoothForm.diffeomorphStabilizer σ₁) :
    symplecticMappingClassGroupCongr e he (symplecticMappingClassMk σ₁ φ) =
      symplecticMappingClassMk σ₂ (diffeomorphStabilizerCongr e he φ) := rfl

/-- Conjugation by the identity diffeomorphism induces the identity on
`SymplecticMappingClassGroup`. -/
@[simp]
theorem symplecticMappingClassGroupCongr_refl (σ₁ : SmoothTwoForm I₁ M₁) :
    symplecticMappingClassGroupCongr (Diffeomorph.refl I₁ M₁ ∞) (by simp [Diffeomorph.coe_refl]) =
      MulEquiv.refl (SymplecticMappingClassGroup σ₁) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H φ =>
    rw [← coe_symplecticMappingClassMk, symplecticMappingClassGroupCongr_mk, MulEquiv.refl_apply]
    refine congrArg (symplecticMappingClassMk σ₁) (Subtype.ext ?_)
    rw [coe_diffeomorphStabilizerCongr, Diffeomorph.diffCongr_refl, MulEquiv.refl_apply]

/-- Functoriality of `PaperLib.Symplectic.symplecticMappingClassGroupCongr` under composition. -/
theorem symplecticMappingClassGroupCongr_trans (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) (e' : M₂ ≃ₘ⟮I₂, I₃⟯ M₃)
    {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂} {σ₃ : SmoothTwoForm I₃ M₃}
    (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁)
    (he' : SmoothForm.mpullback e' e'.contMDiff σ₃ = σ₂) :
    symplecticMappingClassGroupCongr (e.trans e') (by rw [SmoothForm.mpullback_trans, he', he]) =
      (symplecticMappingClassGroupCongr e he).trans (symplecticMappingClassGroupCongr e' he') := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H φ =>
    rw [← coe_symplecticMappingClassMk, symplecticMappingClassGroupCongr_mk, MulEquiv.trans_apply,
      symplecticMappingClassGroupCongr_mk, symplecticMappingClassGroupCongr_mk]
    refine congrArg (symplecticMappingClassMk σ₃) (Subtype.ext ?_)
    rw [coe_diffeomorphStabilizerCongr, coe_diffeomorphStabilizerCongr,
      coe_diffeomorphStabilizerCongr, Diffeomorph.diffCongr_trans, MulEquiv.trans_apply]

/-- The inverse of `PaperLib.Symplectic.symplecticMappingClassGroupCongr e he` is conjugation by
`e.symm`. -/
@[simp, grind =]
theorem symplecticMappingClassGroupCongr_symm (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂}
    (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁) :
    (symplecticMappingClassGroupCongr e he).symm =
      symplecticMappingClassGroupCongr e.symm
        (SmoothForm.mpullback_symm_eq_of_mpullback_eq he) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H ψ =>
    refine (symplecticMappingClassGroupCongr e he).injective ?_
    rw [MulEquiv.apply_symm_apply, ← coe_symplecticMappingClassMk,
      symplecticMappingClassGroupCongr_mk, symplecticMappingClassGroupCongr_mk]
    refine congrArg (symplecticMappingClassMk σ₂) (Subtype.ext ?_)
    rw [coe_diffeomorphStabilizerCongr, coe_diffeomorphStabilizerCongr,
      ← Diffeomorph.diffCongr_symm, MulEquiv.apply_symm_apply]

/-- Conjugation by a symplectomorphism $e$ carries $K(M_1, \sigma_1)$ onto $K(M_2, \sigma_2)$. -/
theorem map_symplecticMappingClassKernel_congr (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂}
    (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁) :
    (symplecticMappingClassKernel σ₁).map
        (symplecticMappingClassGroupCongr e he).toMonoidHom =
      symplecticMappingClassKernel σ₂ := by
  have hjoined (φ : M₁ ≃ₘ⟮I₁, I₁⟯ M₁) :
      Joined (1 : M₂ ≃ₘ^∞⟮I₂, I₂⟯ M₂) (Diffeomorph.diffCongr e φ) ↔
        Joined (1 : M₁ ≃ₘ^∞⟮I₁, I₁⟯ M₁) φ :=
    ⟨fun ⟨γ⟩ ↦ ⟨(γ.map (Diffeomorph.continuous_diffCongr e.symm)).cast
        (map_one (Diffeomorph.diffCongr e.symm)).symm
        (by rw [← Diffeomorph.diffCongr_symm, MulEquiv.symm_apply_apply])⟩,
      fun ⟨γ⟩ ↦ ⟨(γ.map (Diffeomorph.continuous_diffCongr e)).cast
        (map_one (Diffeomorph.diffCongr e)).symm rfl⟩⟩
  ext q
  induction q using QuotientGroup.induction_on with
  | H ψ =>
    rw [← coe_symplecticMappingClassMk, mem_symplecticMappingClassKernel_mk_iff]
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨p, hp, hpeq⟩
      induction p using QuotientGroup.induction_on with
      | H φ =>
        rw [← coe_symplecticMappingClassMk, mem_symplecticMappingClassKernel_mk_iff] at hp
        rw [← coe_symplecticMappingClassMk, symplecticMappingClassGroupCongr_mk,
          symplecticMappingClassMk_eq_iff_joined] at hpeq
        obtain ⟨γ⟩ := hpeq
        exact ((hjoined φ.1).mpr hp).trans ⟨γ.map continuous_subtype_val⟩
    · intro hψ
      refine ⟨symplecticMappingClassMk σ₁ ((diffeomorphStabilizerCongr e he).symm ψ), ?_,
        by rw [symplecticMappingClassGroupCongr_mk, MulEquiv.apply_symm_apply]⟩
      rw [mem_symplecticMappingClassKernel_mk_iff, coe_diffeomorphStabilizerCongr_symm,
        ← hjoined (Diffeomorph.diffCongr e.symm ψ.1), ← Diffeomorph.diffCongr_symm,
        MulEquiv.apply_symm_apply]
      exact hψ

/-- Group isomorphism $K(M_1, \sigma_1) \simeq^* K(M_2, \sigma_2)$ induced by conjugation along
$e \colon M_1 \simeq_m M_2$ with $e^* \sigma_2 = \sigma_1$. -/
@[expose] def symplecticMappingClassKernelCongr (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) {σ₁ : SmoothTwoForm I₁ M₁}
    {σ₂ : SmoothTwoForm I₂ M₂} (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁) :
    symplecticMappingClassKernel σ₁ ≃* symplecticMappingClassKernel σ₂ :=
  ((symplecticMappingClassGroupCongr e he).subgroupMap (symplecticMappingClassKernel σ₁)).trans
    (MulEquiv.subgroupCongr (map_symplecticMappingClassKernel_congr e he))

/-- Explicit definition of `PaperLib.Symplectic.symplecticMappingClassKernelCongr`. -/
theorem symplecticMappingClassKernelCongr_def (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂}
    (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁) :
    symplecticMappingClassKernelCongr e he =
      ((symplecticMappingClassGroupCongr e he).subgroupMap
          (symplecticMappingClassKernel σ₁)).trans
        (MulEquiv.subgroupCongr (map_symplecticMappingClassKernel_congr e he)) := rfl

/-- Underlying mapping class of `PaperLib.Symplectic.symplecticMappingClassKernelCongr`. -/
@[simp, grind =]
theorem coe_symplecticMappingClassKernelCongr (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂}
    (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁)
    (q : symplecticMappingClassKernel σ₁) :
    (symplecticMappingClassKernelCongr e he q : SymplecticMappingClassGroup σ₂) =
      symplecticMappingClassGroupCongr e he q.1 := rfl

/-- Underlying mapping class of the inverse of
`PaperLib.Symplectic.symplecticMappingClassKernelCongr`. -/
@[simp, grind =]
theorem coe_symplecticMappingClassKernelCongr_symm (e : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂}
    (he : SmoothForm.mpullback e e.contMDiff σ₂ = σ₁)
    (q : symplecticMappingClassKernel σ₂) :
    ((symplecticMappingClassKernelCongr e he).symm q : SymplecticMappingClassGroup σ₁) =
      (symplecticMappingClassGroupCongr e he).symm q.1 := by
  refine (symplecticMappingClassGroupCongr e he).injective ?_
  rw [MulEquiv.apply_symm_apply, ← coe_symplecticMappingClassKernelCongr e he,
    MulEquiv.apply_symm_apply]

end Functoriality

end PaperLib.Symplectic

/-! ### Exact-sequence quotient descent and normal-generation criterion -/

namespace PaperLib.MonoidHom

section DescentAndNormalGeneration

variable {D P G H : Type*} [Group D] [Group P] [Group G] [Group H]

/-- Given homomorphisms $d \colon P \to G$ and $q \colon P \to H$ with $\ker(d) \le \ker(q)$, the
unique descended homomorphism $\overline{q} \colon \mathrm{im}(d) \to H$ with
$\overline{q}(d x) = q(x)$. -/
@[expose] def descendToRange (d : P →* G) (q : P →* H) (hker : d.ker ≤ q.ker) :
    d.range →* H :=
  (QuotientGroup.lift d.ker q hker).comp (QuotientGroup.quotientKerEquivRange d).symm.toMonoidHom

/-- Explicit definition of `PaperLib.MonoidHom.descendToRange`. -/
theorem descendToRange_def (d : P →* G) (q : P →* H) (hker : d.ker ≤ q.ker) :
    descendToRange d q hker =
      (QuotientGroup.lift d.ker q hker).comp
        (QuotientGroup.quotientKerEquivRange d).symm.toMonoidHom := rfl

/-- Evaluating `PaperLib.MonoidHom.descendToRange` at `d x` yields `q x`. -/
@[simp, grind =]
theorem descendToRange_apply (d : P →* G) (q : P →* H) (hker : d.ker ≤ q.ker) (x : P) :
    descendToRange d q hker ⟨d x, ⟨x, rfl⟩⟩ = q x := by
  rw [descendToRange_def, _root_.MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have h : (QuotientGroup.quotientKerEquivRange d) (x : P ⧸ d.ker) = ⟨d x, ⟨x, rfl⟩⟩ := rfl
  rw [← h, MulEquiv.symm_apply_apply]; rfl

/-- Composing `PaperLib.MonoidHom.descendToRange` with `d.rangeRestrict` recovers `q`. -/
@[simp]
theorem descendToRange_comp_rangeRestrict (d : P →* G) (q : P →* H) (hker : d.ker ≤ q.ker) :
    (descendToRange d q hker).comp d.rangeRestrict = q := by
  ext x; exact descendToRange_apply d q hker x

/-- Uniqueness of `PaperLib.MonoidHom.descendToRange d q hker`. -/
theorem descendToRange_unique (d : P →* G) (q : P →* H) (hker : d.ker ≤ q.ker)
    (f : d.range →* H) (hf : ∀ x : P, f ⟨d x, ⟨x, rfl⟩⟩ = q x) :
    f = descendToRange d q hker := by
  ext ⟨_, x, rfl⟩; rw [hf x, descendToRange_apply d q hker x]

/-- The range of `PaperLib.MonoidHom.descendToRange d q hker` equals `q.range`. -/
@[simp]
theorem range_descendToRange (d : P →* G) (q : P →* H) (hker : d.ker ≤ q.ker) :
    (descendToRange d q hker).range = q.range := by
  ext y
  simp only [_root_.MonoidHom.mem_range]
  exact ⟨fun ⟨⟨_, x, rfl⟩, h⟩ ↦ ⟨x, (descendToRange_apply d q hker x).symm.trans h⟩,
    fun ⟨x, h⟩ ↦ ⟨⟨d x, ⟨x, rfl⟩⟩, (descendToRange_apply d q hker x).trans h⟩⟩

/-- Exact-sequence quotient descent: given $D \xrightarrow{\iota} P \xrightarrow{d} G$ with
$\mathrm{im}(\iota) = \ker(d)$ and $q \colon P \to H$ with $q \circ \iota = 1$, $q$ descends
uniquely to $\overline{q} \colon \mathrm{im}(d) \to H$. -/
@[expose] def descendToRangeOfExact (ι : D →* P) (d : P →* G) (q : P →* H)
    (hexact : ι.range = d.ker) (hcomp : q.comp ι = 1) :
    d.range →* H :=
  descendToRange d q fun x hx ↦ by
    rw [← hexact] at hx; obtain ⟨u, rfl⟩ := hx; exact DFunLike.congr_fun hcomp u

/-- Explicit definition of `PaperLib.MonoidHom.descendToRangeOfExact`. -/
theorem descendToRangeOfExact_def (ι : D →* P) (d : P →* G) (q : P →* H)
    (hexact : ι.range = d.ker) (hcomp : q.comp ι = 1) :
    descendToRangeOfExact ι d q hexact hcomp =
      descendToRange d q (fun x hx ↦ by
        rw [← hexact] at hx
        obtain ⟨u, rfl⟩ := hx
        exact DFunLike.congr_fun hcomp u) := rfl

/-- Evaluating `PaperLib.MonoidHom.descendToRangeOfExact` at `d x` yields `q x`. -/
@[simp, grind =]
theorem descendToRangeOfExact_apply (ι : D →* P) (d : P →* G) (q : P →* H)
    (hexact : ι.range = d.ker) (hcomp : q.comp ι = 1) (x : P) :
    descendToRangeOfExact ι d q hexact hcomp ⟨d x, ⟨x, rfl⟩⟩ = q x :=
  descendToRange_apply d q _ x

/-- The range of `PaperLib.MonoidHom.descendToRangeOfExact` equals `q.range`. -/
@[simp]
theorem range_descendToRangeOfExact (ι : D →* P) (d : P →* G) (q : P →* H)
    (hexact : ι.range = d.ker) (hcomp : q.comp ι = 1) :
    (descendToRangeOfExact ι d q hexact hcomp).range = q.range :=
  range_descendToRange d q _

/-- **Normal-generation triviality criterion**: a homomorphism $f \colon G \to H$ vanishing on a
normally generating subset $S \subseteq G$ ($\langle\!\langle S \rangle\!\rangle = G$) is $1$. -/
theorem eq_one_of_normalClosure_eq_top {S : Set G}
    (hS : Subgroup.normalClosure S = ⊤) (f : G →* H) (hf : ∀ s ∈ S, f s = 1) :
    f = 1 := by
  have hle : Subgroup.normalClosure S ≤ f.ker :=
    Subgroup.normalClosure_le_normal fun s hs ↦ hf s hs
  rw [hS, top_le_iff] at hle
  ext g
  exact _root_.MonoidHom.mem_ker.mp (hle.symm ▸ Subgroup.mem_top g)

end DescentAndNormalGeneration

end PaperLib.MonoidHom

/-! ### Infinite-generation criterion via coordinate products -/

namespace PaperLib.Symplectic

section InfiniteGeneration

/-- **Infinite-generation criterion**: if a group $G$ admits a homomorphism
$q \colon G \to \mathrm{Multiplicative}(I \to A)$ ($I$ infinite, $A$ abelian) whose image contains
a nonzero singleton $\mathrm{single}_i(a_i)$ ($a_i \ne 0$) in every coordinate $i \in I$, then $G$
is not finitely generated. -/
theorem not_fg_of_single_mem_range {G I A : Type*} [Group G] [Infinite I] [DecidableEq I]
    [AddCommGroup A] (q : G →* Multiplicative (I → A))
    (hsingle : ∀ i : I, ∃ a : A, a ≠ 0 ∧ Multiplicative.ofAdd (Pi.single i a) ∈ q.range) :
    ¬ Group.FG G := by
  -- Step 1: assume `G` is finitely generated, so `Additive q.range` is a Noetherian `ℤ`-module.
  intro hG
  have hfgRange : Group.FG q.range := Group.fg_of_surjective q.rangeRestrict_surjective
  have hModFin : Module.Finite ℤ (Additive q.range) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp hfgRange)
  have hNoeth : IsNoetherian ℤ (Additive q.range) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ (Additive q.range)
  -- Step 2: finitely generate the span of coordinate singletons `e i` by `T` with finite support
  -- `F`, and pick an uncovered coordinate `j ∉ F`.
  choose a ha hmem using hsingle
  let e : I → Additive q.range := fun i ↦
    Additive.ofMul ⟨Multiplicative.ofAdd (Pi.single i (a i)), hmem i⟩
  let S : Submodule ℤ (Additive q.range) := Submodule.span ℤ (Set.range e)
  obtain ⟨T, hT⟩ := hNoeth.noetherian S
  have hTmem : ∀ t ∈ T, ∃ c : I →₀ ℤ, Finsupp.linearCombination ℤ e c = t := fun t ht ↦ by
    have htS : t ∈ S := hT ▸ Submodule.subset_span ht
    exact Finsupp.mem_span_range_iff_exists_finsupp.mp htS
  choose c hc using hTmem
  let F : Finset I := T.attach.biUnion fun t ↦ (c t.1 t.2).support
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset F
  -- Step 3: coordinate evaluation at `j` vanishes on `T` and hence on `e j`, contradicting
  -- `a j ≠ 0`.
  let evalAdd : Additive q.range →+ A :=
    { toFun := fun x ↦ Multiplicative.toAdd (Additive.toMul x).1 j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let evalLin : Additive q.range →ₗ[ℤ] A := evalAdd.toIntLinearMap
  have hSle : S ≤ LinearMap.ker evalLin := by
    rw [← hT, Submodule.span_le]
    intro t ht
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← hc t ht, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [map_smul]
    have hji : j ≠ i := fun h ↦
      hj (h ▸ Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_attach T ⟨t, ht⟩, hi⟩)
    have hev : evalLin (e i) = 0 := by
      change Pi.single (M := fun _ ↦ A) i (a i) j = 0
      exact Pi.single_eq_of_ne (M := fun _ ↦ A) hji (a i)
    rw [hev, smul_zero]
  have hej : evalLin (e j) = 0 :=
    LinearMap.mem_ker.mp (hSle (Submodule.subset_span ⟨j, rfl⟩))
  have hej' : evalLin (e j) = a j := by
    change Pi.single (M := fun _ ↦ A) j (a j) j = a j
    exact Pi.single_eq_same (M := fun _ ↦ A) j (a j)
  exact ha j (hej'.symm.trans hej)

/-- If $q \colon G \to \mathrm{Multiplicative}(I \to A)$ hits every finitely supported function
$I \to_0 A$ ($I$ infinite, $A$ nontrivial abelian), then $G$ is not finitely generated. -/
theorem not_fg_of_finsupp_le_range {G I A : Type*} [Group G] [Infinite I]
    [AddCommGroup A] [Nontrivial A] (q : G →* Multiplicative (I → A))
    (hfinsupp : ∀ f : I →₀ A, Multiplicative.ofAdd (⇑f) ∈ q.range) :
    ¬ Group.FG G := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  refine not_fg_of_single_mem_range q fun i ↦ ⟨a, ha, ?_⟩
  have hcoe : (⇑(Finsupp.single i a) : I → A) = Pi.single i a := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · rw [Finsupp.single_eq_of_ne hji, Pi.single_eq_of_ne hji]
  simpa only [hcoe] using hfinsupp (Finsupp.single i a)

/-- Specialization of `PaperLib.Symplectic.not_fg_of_single_mem_range` to
$\mathbb{Z}/2\mathbb{Z}$. -/
theorem not_fg_of_zmod_two_single_mem_range {G I : Type*} [Group G] [Infinite I] [DecidableEq I]
    (q : G →* Multiplicative (I → ZMod 2))
    (hsingle : ∀ i : I, Multiplicative.ofAdd (Pi.single i (1 : ZMod 2)) ∈ q.range) :
    ¬ Group.FG G :=
  not_fg_of_single_mem_range q fun i ↦ ⟨1, one_ne_zero, hsingle i⟩

/-- Specialization of `PaperLib.Symplectic.not_fg_of_single_mem_range` to $\mathbb{Z}$. -/
theorem not_fg_of_int_single_mem_range {G I : Type*} [Group G] [Infinite I] [DecidableEq I]
    (q : G →* Multiplicative (I → ℤ))
    (hsingle : ∀ i : I, Multiplicative.ofAdd (Pi.single i (1 : ℤ)) ∈ q.range) :
    ¬ Group.FG G :=
  not_fg_of_single_mem_range q fun i ↦ ⟨1, one_ne_zero, hsingle i⟩

/-- Exact-sequence infinite-generation criterion: given $D \xrightarrow{\iota} P \xrightarrow{d} G$
with $\mathrm{im}(\iota) = \ker(d)$ and $q \colon P \to \mathrm{Multiplicative}(I \to A)$ ($I$
infinite) vanishing on $\mathrm{im}(\iota)$ and hitting a nonzero singleton in every coordinate,
$\mathrm{im}(d)$ is not finitely generated. -/
theorem not_fg_range_of_exact_single_mem_range {D P G I A : Type*} [Group D] [Group P] [Group G]
    [Infinite I] [DecidableEq I] [AddCommGroup A]
    (ι : D →* P) (d : P →* G) (q : P →* Multiplicative (I → A))
    (hexact : ι.range = d.ker) (hcomp : q.comp ι = 1)
    (hsingle : ∀ i : I, ∃ a : A, a ≠ 0 ∧ Multiplicative.ofAdd (Pi.single i a) ∈ q.range) :
    ¬ Group.FG d.range := by
  refine not_fg_of_single_mem_range
    (PaperLib.MonoidHom.descendToRangeOfExact ι d q hexact hcomp) ?_
  simpa only [PaperLib.MonoidHom.range_descendToRangeOfExact] using hsingle

end InfiniteGeneration

/-! ### Concrete `[Nontrivial]` witnesses and sharpness -/

section Witnesses

/-- **Finite-index sharpness**: replacing the infinite index set $I$ by `Fin 2` yields a finitely
generated group $\mathrm{Multiplicative}(\mathrm{Fin}\,2 \to \mathbb{Z}/2\mathbb{Z})$. -/
theorem fg_multiplicative_fin_two_zmod_two : Group.FG (Multiplicative (Fin 2 → ZMod 2)) :=
  inferInstance

/-- **Infinite direct-sum witness**: $\mathrm{Multiplicative}(\mathbb{N} \to_0
\mathbb{Z}/2\mathbb{Z})$ is not finitely generated. -/
theorem not_fg_multiplicative_finsupp_nat_zmod_two :
    ¬ Group.FG (Multiplicative (ℕ →₀ ZMod 2)) := by
  let q : Multiplicative (ℕ →₀ ZMod 2) →* Multiplicative (ℕ → ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ⇑(Multiplicative.toAdd x)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  exact not_fg_of_finsupp_le_range q fun f ↦ ⟨Multiplicative.ofAdd f, rfl⟩

section SphereWitness

open scoped TauCeti.DiffeomorphWeakWhitney

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- Rotation about the third coordinate axis in $\mathbb{R}^3$ by angle $\theta$. -/
@[expose] def sphereRotationZLinear (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![Real.cos θ * x 0 - Real.sin θ * x 1,
    Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
  invFun x := WithLp.toLp 2 ![Real.cos θ * x 0 + Real.sin θ * x 1,
    -Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i; fin_cases i <;> simp
    · linear_combination x.ofLp 0 * Real.cos_sq_add_sin_sq θ
    · linear_combination x.ofLp 1 * Real.cos_sq_add_sin_sq θ
  right_inv x := by
    ext i; fin_cases i <;> simp
    · linear_combination x.ofLp 0 * Real.cos_sq_add_sin_sq θ
    · linear_combination x.ofLp 1 * Real.cos_sq_add_sin_sq θ
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Smooth self-diffeomorphism of $S^2 \subset \mathbb{R}^3$ induced by rotation by angle $\theta$
about the third coordinate axis. -/
@[expose] def sphereRotationZ (θ : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toEquiv := (sphereRotationZLinear θ).unitSphereEquiv
  contMDiff_toFun := by
    have h : ⇑(sphereRotationZLinear θ).unitSphereEquiv =
        (sphereRotationZLinear θ).toLinearIsometry.unitSphereMap :=
      funext fun _ ↦ Subtype.ext (by simp)
    rw [h]
    exact (sphereRotationZLinear θ).toLinearIsometry.isSmoothEmbedding_unitSphereMap.contMDiff
  contMDiff_invFun := by
    have h : ⇑(sphereRotationZLinear θ).unitSphereEquiv.symm =
        (sphereRotationZLinear θ).symm.toLinearIsometry.unitSphereMap :=
      funext fun _ ↦ Subtype.ext (by simp)
    rw [h]
    exact (sphereRotationZLinear θ).symm.toLinearIsometry.isSmoothEmbedding_unitSphereMap.contMDiff

/-- Ambient coordinate formula for `PaperLib.Symplectic.sphereRotationZ θ`. -/
@[simp]
theorem coe_sphereRotationZ_apply (θ : ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (sphereRotationZ θ x : EuclideanSpace ℝ (Fin 3)) = sphereRotationZLinear θ x :=
  LinearIsometryEquiv.coe_unitSphereEquiv_apply (sphereRotationZLinear θ) x

/-- Every rotation `PaperLib.Symplectic.sphereRotationZ θ` preserves `TauCeti.sphereAreaForm`. -/
theorem sphereRotationZ_mem_diffeomorphStabilizer (θ : ℝ) :
    sphereRotationZ θ ∈ SmoothForm.diffeomorphStabilizer sphereAreaForm := by
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := (↑)
  rw [SmoothForm.mem_diffeomorphStabilizer]
  refine SmoothBundleForm.ext fun x u ↦ ?_
  have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  rw [hu, ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
    SmoothForm.eval₂_mpullback, eval₂_sphereAreaForm, eval₂_sphereAreaForm]
  have hι (y) : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ι y :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hd (v : TangentSpace (𝓡 2) x) :
      mvfderiv (𝓡 2) ι (sphereRotationZ θ x) (mfderiv (𝓡 2) (𝓡 2) (sphereRotationZ θ) x v) =
        sphereRotationZLinear θ (mvfderiv (𝓡 2) ι x v) := by
    rw [← mvfderiv_comp_apply x (hι _)
      ((sphereRotationZ θ).contMDiff.mdifferentiable (by simp) x)]
    have hcomp : ι ∘ sphereRotationZ θ =
        ((sphereRotationZLinear θ).toContinuousLinearMap :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ ι :=
      funext fun y ↦ coe_sphereRotationZ_apply θ y
    rw [hcomp]
    exact (sphereRotationZLinear θ).toContinuousLinearMap.mvfderiv_comp_apply (hι x) v
  rw [hd (u 0), hd (u 1), coe_sphereRotationZ_apply]
  generalize mvfderiv (𝓡 2) ι x (u 0) = v; generalize mvfderiv (𝓡 2) ι x (u 1) = w
  simp only [dotProduct, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply,
    sphereRotationZLinear, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination
    (x.1.ofLp 0 * (v.ofLp 1 * w.ofLp 2 - v.ofLp 2 * w.ofLp 1) +
      x.1.ofLp 1 * (v.ofLp 2 * w.ofLp 0 - v.ofLp 0 * w.ofLp 2) +
      x.1.ofLp 2 * (v.ofLp 0 * w.ofLp 1 - v.ofLp 1 * w.ofLp 0)) * Real.cos_sq_add_sin_sq θ

/-- The **half-turn rotation** $(x_0, x_1, x_2) \mapsto (-x_0, -x_1, x_2)$ on $S^2 \subset
\mathbb{R}^3$. -/
@[expose] def sphereHalfTurn :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  sphereRotationZ Real.pi

/-- Definitional formula for `PaperLib.Symplectic.sphereHalfTurn`. -/
theorem sphereHalfTurn_def : sphereHalfTurn = sphereRotationZ Real.pi := rfl

/-- The half-turn `PaperLib.Symplectic.sphereHalfTurn` preserves `TauCeti.sphereAreaForm`. -/
theorem sphereHalfTurn_mem_diffeomorphStabilizer :
    sphereHalfTurn ∈ SmoothForm.diffeomorphStabilizer sphereAreaForm :=
  sphereRotationZ_mem_diffeomorphStabilizer Real.pi

/-- The half-turn `PaperLib.Symplectic.sphereHalfTurn` is a nontrivial self-diffeomorphism of
$S^2$. -/
theorem sphereHalfTurn_ne_one : sphereHalfTurn ≠ 1 := by
  intro h
  let p0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  have hp0 : p0 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [p0, Fin.sum_univ_three]
  have heq := congrArg (fun f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ⟮𝓡 2, 𝓡 2⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (f ⟨p0, hp0⟩ : EuclideanSpace ℝ (Fin 3)) 0) h
  rw [sphereHalfTurn_def, coe_sphereRotationZ_apply] at heq
  simp only [sphereRotationZLinear, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.cos_pi, Real.sin_pi, neg_mul, one_mul, zero_mul, sub_zero,
    Diffeomorph.coe_one, id_eq, p0] at heq
  norm_num at heq

/-- The half-turn `PaperLib.Symplectic.sphereHalfTurn` lies in
$\mathrm{Symp}_0(S^2, \omega_{\mathrm{area}})$ via the continuous family of rotations
`PaperLib.Symplectic.sphereRotationZ`. -/
theorem sphereHalfTurn_mem_sympJoinedOneSubgroup :
    (⟨sphereHalfTurn, sphereHalfTurn_mem_diffeomorphStabilizer⟩ :
        SmoothForm.diffeomorphStabilizer sphereAreaForm) ∈
      sympJoinedOneSubgroup sphereAreaForm := by
  -- Step 1: verify joint smoothness of `(t, x) ↦ sphereRotationZ (π * t) x` on `ℝ × S²`.
  have hjoint : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun z : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        sphereRotationZ (Real.pi * z.1) z.2) := by
    refine contMDiff_unitSphereEquiv_apply (R := fun t ↦ sphereRotationZLinear (Real.pi * t))
      ?_ contMDiff_fst contMDiff_snd
    rw [contDiff_euclidean]
    intro i; fin_cases i
    · exact ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd)).sub
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd))
    · exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd)).add
        ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd))
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
  -- Step 2: deduce continuity into the weak Whitney stabilizer subgroup and restrict to `[0, 1]`.
  have hcontSymp : Continuous fun t : ℝ ↦
      (⟨sphereRotationZ (Real.pi * t),
        sphereRotationZ_mem_diffeomorphStabilizer (Real.pi * t)⟩ :
          SmoothForm.diffeomorphStabilizer sphereAreaForm) :=
    (ContMDiff.continuous_diffeomorphWeakWhitney hjoint).subtype_mk _
  refine ⟨⟨⟨fun t ↦ ⟨sphereRotationZ (Real.pi * (t : ℝ)),
      sphereRotationZ_mem_diffeomorphStabilizer (Real.pi * (t : ℝ))⟩,
    hcontSymp.comp continuous_subtype_val⟩, ?_, ?_⟩⟩
  · apply Subtype.ext; apply Diffeomorph.ext; intro x; apply Subtype.ext
    rw [coe_sphereRotationZ_apply]; ext i; fin_cases i <;> simp [sphereRotationZLinear]
  · apply Subtype.ext; simp [sphereHalfTurn_def]

/-- The symplectomorphism group $\mathrm{Symp}(S^2, \omega_{\mathrm{area}})$ is nontrivial. -/
theorem nontrivial_diffeomorphStabilizer_sphereAreaForm :
    Nontrivial (SmoothForm.diffeomorphStabilizer sphereAreaForm) :=
  ⟨⟨1, ⟨sphereHalfTurn, sphereHalfTurn_mem_diffeomorphStabilizer⟩,
    fun h ↦ sphereHalfTurn_ne_one (congrArg Subtype.val h).symm⟩⟩

/-- The identity path component $\mathrm{Symp}_0(S^2, \omega_{\mathrm{area}})$ is nontrivial,
witnessing well-definedness of $K(S^2, \omega_{\mathrm{area}})$. -/
theorem nontrivial_sympJoinedOneSubgroup_sphereAreaForm :
    Nontrivial (sympJoinedOneSubgroup sphereAreaForm) :=
  ⟨⟨1, ⟨⟨sphereHalfTurn, sphereHalfTurn_mem_diffeomorphStabilizer⟩,
      sphereHalfTurn_mem_sympJoinedOneSubgroup⟩,
    fun h ↦ sphereHalfTurn_ne_one
      (congrArg (fun x : sympJoinedOneSubgroup sphereAreaForm ↦ x.1.1) h).symm⟩⟩

end SphereWitness

end Witnesses

end PaperLib.Symplectic
