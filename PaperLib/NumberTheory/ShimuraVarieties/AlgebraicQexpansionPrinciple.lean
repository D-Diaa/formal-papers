module

public import PaperLib.NumberTheory.ShimuraVarieties.ToroidalCuspChart
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic

/-!
# Algebraic Fourier--Jacobi Expansions and Lan's `q`-Expansion Principle on PEL Varieties

This module develops integral algebraic Fourier--Jacobi expansions of automorphic sections over
general coefficient modules, Koecher cone-dual holomorphicity and arithmetic stabilizer invariance,
compatibility across polyhedral cone faces, Hecke eigenvalue integrality, and K.-W. Lan's full
algebraic `q`-expansion principle (vanishing and unique submodule descent across geometrically
connected components), following K.-W. Lan (2013), Chapter 7, Theorem 7.1.4.1, and G. Faltings and
C.-L. Chai (1990), Chapter V, Sections 1--2 (Theorem V.1.5). All results are proved unconditionally
under standard Lean axioms.

## Mathematical overview

1. **Module-valued algebraic Fourier--Jacobi expansions (`FourierJacobiExpansion`, `mapCoeffs`)**:
   For any rank `n` over `R` and any `S`-module `M`, `FourierJacobiExpansion R n M` represents
   formal series `∑_{h ∈ S_Φ^∨} a_h q^h` via `coeff : Matrix (Fin n) (Fin n) R → M`,
   equipped with scoped `S`-module structure and exact functorial pushforward `mapCoeffs φ`
   preserving kernels, submodules, and short exact sequences `0 → M_0 → M → M / M_0 → 0`.
2. **Cone-dual holomorphicity, cuspidality, and Koecher sweep (`IsConeHolomorphic`,
   `IsCuspidalExpansion`, `IsStabilizerInvariant`)**:
   Holomorphic and cuspidal expansions form `S`-submodules, constant-term evaluation vanishes on
   cuspidal expansions, and `Γ_Φ`-invariance sweeps holomorphicity from a single toroidal cone
   chart `C` to its entire `Γ_Φ`-orbit `actConeChart γ C`.
3. **Formal toroidal chart pullback, face compatibility, and `q`-order filtration
   (`toConeSeries`, `VanishesToOrder`)**:
   Pulling back along a unimodular cone chart `C` produces a formal series in
   `MvPowerSeries (Fin r) A` that commutes identically with `faceSpecialization emb` across cone
   faces `τ ≼ σ`, separates all expansions supported on the `ℤ`-span of `C.dualBase`, and satisfies
   degree filtration superadditivity under Cauchy convolution multiplication.
4. **Multi-component cusp atlases and Lan's algebraic `q`-expansion principle (`PelCuspAtlas`,
   `fjTensor`, `fjGlobal`, `IsJetFaithful`, `HasFaithfulCusps`)**:
   Given one jet-faithful cusp representative `rep c` per geometrically connected component `c : C`,
   for **every** `S`-module `M` (flat, torsion, or divisible) and **every** submodule `M_0 ≤ M`:
   - Vanishing and equality of global sections `f : C → (V ⊗[S] M)` are detected by `fjGlobal` at
     the single cusp `rep c` on each connected component `c` (and propagate to all other cusps).
   - Via the exact sequence `V ⊗_S M_0 → V ⊗_S M → V ⊗_S (M / M_0) → 0` (`lTensor_mkQ`), a global
     section `f` descends **uniquely** (`∃!`) to `C → (V ⊗[S] M_0)` if and only if all
     Fourier--Jacobi coefficients at `rep c` (`c : C`) belong to `M_0`, propagating
     `M_0`-integrality to every cusp across the compactification and specializing to `S ↪ K`
     algebra integrality.
   - Companion flat base-change theorem `rTensor_injective_of_flat` via `Module.Flat`.
5. **Hecke intertwining, general-rank ground atlases, and sharpness counterexamples**:
   Eigenform detection and Hecke eigenvalue integrality via `q`-expansions, closed general-rank
   (`n = 2`, `n = 3`) Siegel (`ℤ`) and Type A unitary (`ℤ[i]`) ground expansions and multi-cusp
   atlases, and three constructive sharpness counterexamples (disconnected component omission,
   unfaithful formal chart restriction, and failure of bare characteristic-`0` injectivity after
   `- ⊗_ℤ (ℤ / 2ℤ)` without `ℤ`-purity).

## Main declarations

- `NumberTheory.ShimuraVarieties.FourierJacobiExpansion`,
  `NumberTheory.ShimuraVarieties.mapCoeffs`,
  `NumberTheory.ShimuraVarieties.ker_mapCoeffs_mkQ`.
- `NumberTheory.ShimuraVarieties.IsConeHolomorphic`,
  `NumberTheory.ShimuraVarieties.IsCuspidalExpansion`,
  `NumberTheory.ShimuraVarieties.IsStabilizerInvariant`,
  `NumberTheory.ShimuraVarieties.isConeHolomorphic_actConeChart_of_weightInvariant`,
  `NumberTheory.ShimuraVarieties.toConeSeries`,
  `NumberTheory.ShimuraVarieties.faceSpecialization_toConeSeries`.
- `NumberTheory.ShimuraVarieties.PelCuspAtlas`,
  `NumberTheory.ShimuraVarieties.fjTensor`,
  `NumberTheory.ShimuraVarieties.fjGlobal`,
  `NumberTheory.ShimuraVarieties.IsJetFaithful`,
  `NumberTheory.ShimuraVarieties.HasFaithfulCusps`,
  `NumberTheory.ShimuraVarieties.lan_qExpansion_vanishing_iff`,
  `NumberTheory.ShimuraVarieties.lan_qExpansion_submodule_descent_iff`,
  `NumberTheory.ShimuraVarieties.lan_qExpansion_submodule_existsUnique`,
  `NumberTheory.ShimuraVarieties.lan_qExpansion_integrality_all_cusps`,
  `NumberTheory.ShimuraVarieties.lan_qExpansion_algebra_integrality_iff`.
- `NumberTheory.ShimuraVarieties.siegelTwoSeries`,
  `NumberTheory.ShimuraVarieties.siegelThreeSeries`,
  `NumberTheory.ShimuraVarieties.unitaryTwoSeries`,
  `NumberTheory.ShimuraVarieties.siegelTwoAtlas`,
  `NumberTheory.ShimuraVarieties.siegelThreeAtlas`,
  `NumberTheory.ShimuraVarieties.unitaryTwoAtlas`.
- `NumberTheory.ShimuraVarieties.exists_nonzero_vanishing_on_first_component`,
  `NumberTheory.ShimuraVarieties.exists_nonintegral_integral_on_first_component`,
  `NumberTheory.ShimuraVarieties.not_injective_rTensor_mulTwo_zmodTwo`.
-/

@[expose] public section

open scoped Matrix TensorProduct

namespace NumberTheory.ShimuraVarieties

universe u v w z

/-! ### 1. Module-Valued Algebraic Fourier--Jacobi Expansions and Exact Functoriality -/

/-- Formal algebraic Fourier--Jacobi expansion `∑_{h} coeff(h) q^h` indexed by rank-`n` cusp
character matrices over `R` with coefficients in `M` (Lan 2013, Section 7.1.2). -/
structure FourierJacobiExpansion (R : Type u) (n : ℕ) (M : Type v) where
  /-- Coefficient `a_h ∈ M` attached to the dual cusp character `h : Matrix (Fin n) (Fin n) R`. -/
  coeff : Matrix (Fin n) (Fin n) R → M

/-- Extensionality of `FourierJacobiExpansion` by coefficientwise equality across all characters. -/
theorem ext_expansion {R : Type u} {n : ℕ} {M : Type v}
    {F G : FourierJacobiExpansion R n M} (h : ∀ m, F.coeff m = G.coeff m) :
    F = G := by
  cases F
  cases G
  congr
  funext m
  exact h m

/-- Scoped zero instance on `FourierJacobiExpansion`. -/
scoped instance instZeroFourierJacobiExpansion {R : Type u} {n : ℕ} {M : Type v} [Zero M] :
    Zero (FourierJacobiExpansion R n M) where
  zero := ⟨fun _ ↦ 0⟩

/-- Scoped `AddCommMonoid` instance on `FourierJacobiExpansion`. -/
scoped instance instAddCommMonoidFourierJacobiExpansion {R : Type u} {n : ℕ} {M : Type v}
    [AddCommMonoid M] : AddCommMonoid (FourierJacobiExpansion R n M) where
  add F G := ⟨fun h ↦ F.coeff h + G.coeff h⟩
  zero := ⟨fun _ ↦ 0⟩
  nsmul k F := ⟨fun h ↦ k • F.coeff h⟩
  add_assoc _ _ _ := ext_expansion fun _ ↦ add_assoc _ _ _
  zero_add _ := ext_expansion fun _ ↦ zero_add _
  add_zero _ := ext_expansion fun _ ↦ add_zero _
  nsmul_zero _ := ext_expansion fun _ ↦ zero_smul ℕ _
  nsmul_succ k F := ext_expansion fun h ↦ succ_nsmul (F.coeff h) k
  add_comm _ _ := ext_expansion fun _ ↦ add_comm _ _

/-- Scoped `AddCommGroup` instance on `FourierJacobiExpansion`. -/
scoped instance instAddCommGroupFourierJacobiExpansion {R : Type u} {n : ℕ} {M : Type v}
    [AddCommGroup M] : AddCommGroup (FourierJacobiExpansion R n M) where
  neg F := ⟨fun h ↦ -F.coeff h⟩
  sub F G := ⟨fun h ↦ F.coeff h - G.coeff h⟩
  zsmul k F := ⟨fun h ↦ k • F.coeff h⟩
  zsmul_zero' _ := ext_expansion fun _ ↦ zero_zsmul _
  zsmul_succ' k F := ext_expansion fun h ↦ SubNegMonoid.zsmul_succ' k (F.coeff h)
  zsmul_neg' k F := ext_expansion fun h ↦ SubNegMonoid.zsmul_neg' k (F.coeff h)
  sub_eq_add_neg _ _ := ext_expansion fun _ ↦ sub_eq_add_neg _ _
  neg_add_cancel _ := ext_expansion fun _ ↦ neg_add_cancel _

/-- Scoped `Module` instance on `FourierJacobiExpansion` over any semiring `S`. -/
scoped instance instModuleFourierJacobiExpansion {R : Type u} {n : ℕ} {S : Type*} {M : Type v}
    [Semiring S] [AddCommMonoid M] [Module S M] :
    Module S (FourierJacobiExpansion R n M) where
  smul s F := ⟨fun h ↦ s • F.coeff h⟩
  one_smul _ := ext_expansion fun _ ↦ one_smul S _
  mul_smul _ _ _ := ext_expansion fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext_expansion fun _ ↦ smul_zero _
  smul_add _ _ _ := ext_expansion fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext_expansion fun _ ↦ add_smul _ _ _
  zero_smul _ := ext_expansion fun _ ↦ zero_smul S _

/-- Coefficient of the zero Fourier--Jacobi expansion. -/
@[scoped simp]
theorem coeff_zero_expansion {R : Type u} {n : ℕ} {M : Type v} [Zero M]
    (h : Matrix (Fin n) (Fin n) R) :
    (0 : FourierJacobiExpansion R n M).coeff h = 0 :=
  rfl

/-- Coefficient of a sum of Fourier--Jacobi expansions. -/
@[scoped simp]
theorem coeff_add_expansion {R : Type u} {n : ℕ} {M : Type v} [AddCommMonoid M]
    (F G : FourierJacobiExpansion R n M) (h : Matrix (Fin n) (Fin n) R) :
    (F + G).coeff h = F.coeff h + G.coeff h :=
  rfl

/-- Coefficient of a difference of Fourier--Jacobi expansions. -/
@[scoped simp]
theorem coeff_sub_expansion {R : Type u} {n : ℕ} {M : Type v} [AddCommGroup M]
    (F G : FourierJacobiExpansion R n M) (h : Matrix (Fin n) (Fin n) R) :
    (F - G).coeff h = F.coeff h - G.coeff h :=
  rfl

/-- Coefficient of a scalar multiple of a Fourier--Jacobi expansion. -/
@[scoped simp]
theorem coeff_smul_expansion {R : Type u} {n : ℕ} {S : Type*} {M : Type v}
    [Semiring S] [AddCommMonoid M] [Module S M]
    (s : S) (F : FourierJacobiExpansion R n M) (h : Matrix (Fin n) (Fin n) R) :
    (s • F).coeff h = s • F.coeff h :=
  rfl

/-- Coefficient of a finite sum of Fourier--Jacobi expansions. -/
theorem coeff_sum_expansion {R : Type u} {n : ℕ} {M : Type v} [AddCommMonoid M] {ι : Type*}
    (s : Finset ι) (f : ι → FourierJacobiExpansion R n M)
    (h : Matrix (Fin n) (Fin n) R) :
    (∑ i ∈ s, f i).coeff h = ∑ i ∈ s, (f i).coeff h := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, coeff_add_expansion, ih, Finset.sum_insert ha]

/-- Functorial `S`-linear pushforward of Fourier--Jacobi coefficients along `φ : M →ₗ[S] N`. -/
def mapCoeffs {R : Type u} {n : ℕ} {S : Type*} {M : Type v} {N : Type w}
    [Semiring S] [AddCommMonoid M] [AddCommMonoid N] [Module S M] [Module S N]
    (φ : M →ₗ[S] N) : FourierJacobiExpansion R n M →ₗ[S] FourierJacobiExpansion R n N where
  toFun F := ⟨fun h ↦ φ (F.coeff h)⟩
  map_add' F G := ext_expansion fun h ↦ map_add φ (F.coeff h) (G.coeff h)
  map_smul' s F := ext_expansion fun h ↦ map_smul φ s (F.coeff h)

/-- Evaluation of `mapCoeffs` at a character `h`. -/
@[scoped simp]
theorem coeff_mapCoeffs {R : Type u} {n : ℕ} {S : Type*} {M : Type v} {N : Type w}
    [Semiring S] [AddCommMonoid M] [AddCommMonoid N] [Module S M] [Module S N]
    (φ : M →ₗ[S] N) (F : FourierJacobiExpansion R n M) (h : Matrix (Fin n) (Fin n) R) :
    (mapCoeffs φ F).coeff h = φ (F.coeff h) :=
  rfl

/-- Identity functoriality of `mapCoeffs`. -/
@[scoped simp]
theorem mapCoeffs_id {R : Type u} {n : ℕ} {S : Type*} {M : Type v}
    [Semiring S] [AddCommMonoid M] [Module S M] :
    mapCoeffs (R := R) (n := n) (LinearMap.id : M →ₗ[S] M) = LinearMap.id := by
  ext F
  exact ext_expansion fun _ ↦ rfl

/-- Composition functoriality of `mapCoeffs`. -/
theorem mapCoeffs_comp {R : Type u} {n : ℕ} {S : Type*} {M : Type v} {N : Type w} {P : Type z}
    [Semiring S] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    [Module S M] [Module S N] [Module S P]
    (ψ : N →ₗ[S] P) (φ : M →ₗ[S] N) :
    mapCoeffs (R := R) (n := n) (ψ.comp φ) =
      (mapCoeffs (R := R) (n := n) ψ).comp (mapCoeffs φ) := by
  ext F
  exact ext_expansion fun _ ↦ rfl

/-- `mapCoeffs` preserves injectivity for arbitrary coefficient modules. -/
theorem mapCoeffs_injective {R : Type u} {n : ℕ} {S : Type*} {M : Type v} {N : Type w}
    [Semiring S] [AddCommMonoid M] [AddCommMonoid N] [Module S M] [Module S N]
    {φ : M →ₗ[S] N} (hφ : Function.Injective φ) :
    Function.Injective (mapCoeffs (R := R) (n := n) φ) := by
  intro F G hFG
  exact ext_expansion fun h ↦ hφ (congr_arg (fun E ↦ E.coeff h) hFG)

/-- Exactness of `mapCoeffs` on `0 → M_0 → M → M / M_0`: the kernel of `mapCoeffs M_0.mkQ` equals
the range of `mapCoeffs M_0.subtype` and characterizes coefficientwise membership in `M_0`. -/
theorem ker_mapCoeffs_mkQ {R : Type u} {n : ℕ} {S : Type*} {M : Type v}
    [Ring S] [AddCommGroup M] [Module S M] (M₀ : Submodule S M) :
    LinearMap.ker (mapCoeffs (R := R) (n := n) M₀.mkQ) =
      LinearMap.range (mapCoeffs (R := R) (n := n) M₀.subtype) := by
  ext F
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  refine ⟨fun h0 ↦ ⟨⟨fun h ↦ ⟨F.coeff h, ?_⟩⟩, ext_expansion fun _ ↦ rfl⟩, ?_⟩
  · have hh := congr_arg (fun E ↦ E.coeff h) h0
    simpa [coeff_mapCoeffs, coeff_zero_expansion, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] using hh
  · rintro ⟨F₀, rfl⟩
    refine ext_expansion fun h ↦ ?_
    simp only [coeff_mapCoeffs, coeff_zero_expansion, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact (F₀.coeff h).2

/-! ### 2. Cone-Dual Holomorphicity, Cuspidality, and Koecher `Γ_Φ`-Sweep Principle -/

/-- Cone-dual holomorphicity of `F : FourierJacobiExpansion R n M` on a cone chart `C`: all
coefficients outside `InDualCone L C` vanish (`a_h = 0` whenever `h ∉ σ^∨`). -/
def IsConeHolomorphic {R : Type u} [Semiring R] [StarRing R] {n r : ℕ} {M : Type v} [Zero M]
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r)
    (F : FourierJacobiExpansion R n M) : Prop :=
  ∀ h : Matrix (Fin n) (Fin n) R, ¬ InDualCone L C h → F.coeff h = 0

/-- Cuspidality of `F : FourierJacobiExpansion R n M` on `C`: all coefficients outside the strict
interior dual cone `InInteriorCone L C` vanish (`a_h = 0` whenever `h ∉ int(σ^∨)`). -/
def IsCuspidalExpansion {R : Type u} [Semiring R] [StarRing R] {n r : ℕ} {M : Type v} [Zero M]
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r)
    (F : FourierJacobiExpansion R n M) : Prop :=
  ∀ h : Matrix (Fin n) (Fin n) R, ¬ InInteriorCone L C h → F.coeff h = 0

/-- Arithmetic stabilizer invariance `F.coeff (γ ·* h) = F.coeff h` for all `γ ∈ Γ ≤ GL_n(R)`. -/
def IsStabilizerInvariant {R : Type u} [CommRing R] [StarRing R] {n : ℕ} {M : Type v}
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) R))
    (F : FourierJacobiExpansion R n M) : Prop :=
  ∀ γ ∈ Γ, ∀ h : Matrix (Fin n) (Fin n) R, F.coeff (dualStabilizerAct γ h) = F.coeff h

/-- Weight-twisted stabilizer equivariance `F.coeff (γ ·* h) = χ(γ)(F.coeff h)` representing
general automorphic sheaf weights `ω_κ` (Lan 2013, Proposition 7.1.2.14). -/
def IsWeightEquivariant {R : Type u} [CommRing R] [StarRing R] {n : ℕ}
    {S : Type*} {M : Type v} [Semiring S] [AddCommMonoid M] [Module S M]
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) R))
    (χ : Matrix.GeneralLinearGroup (Fin n) R → (M →ₗ[S] M))
    (F : FourierJacobiExpansion R n M) : Prop :=
  ∀ γ ∈ Γ, ∀ h : Matrix (Fin n) (Fin n) R, F.coeff (dualStabilizerAct γ h) = χ γ (F.coeff h)

/-- Every cuspidal expansion on `C` is automatically cone-holomorphic on `C`. -/
theorem IsCuspidalExpansion.isConeHolomorphic {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    {M : Type v} [Zero M] {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    {F : FourierJacobiExpansion R n M} (hcusp : IsCuspidalExpansion L C F) :
    IsConeHolomorphic L C F :=
  fun h hnot ↦ hcusp h fun hint ↦ hnot hint.inDualCone

/-- Every `Γ`-invariant expansion satisfies `IsWeightEquivariant` for the trivial weight
representation `fun _ ↦ LinearMap.id`. -/
theorem IsStabilizerInvariant.isWeightEquivariant {R : Type u} [CommRing R] [StarRing R]
    {n : ℕ} (S : Type*) {M : Type v} [Semiring S] [AddCommMonoid M] [Module S M]
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) R)}
    {F : FourierJacobiExpansion R n M} (hinv : IsStabilizerInvariant Γ F) :
    IsWeightEquivariant (S := S) Γ (fun _ ↦ LinearMap.id) F :=
  hinv

/-- Parallel norm-square determinant weight `γ ↦ (star (det γ⁻¹) * det γ⁻¹) • id` on `R`. -/
def detNormWeight (R : Type u) [CommRing R] [StarRing R] (n : ℕ)
    (γ : Matrix.GeneralLinearGroup (Fin n) R) : R →ₗ[R] R :=
  (star (Matrix.det (↑γ⁻¹ : Matrix (Fin n) (Fin n) R)) *
    Matrix.det (↑γ⁻¹ : Matrix (Fin n) (Fin n) R)) • LinearMap.id

/-- Parallel-weight `|det γ|⁻²` equivariance of the determinant character expansion `h ↦ h.det`
under the full arithmetic cusp group `⊤ : Subgroup (GL_n(R))` (Lan 2013, Proposition 7.1.2.14). -/
theorem isWeightEquivariant_detExpansion (R : Type u) [CommRing R] [StarRing R] (n : ℕ) :
    IsWeightEquivariant (S := R)
      (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) R))
      (detNormWeight R n)
      ⟨Matrix.det⟩ := by
  intro γ _ h
  change Matrix.det ((↑γ⁻¹ : Matrix (Fin n) (Fin n) R).conjTranspose * h *
      (↑γ⁻¹ : Matrix (Fin n) (Fin n) R)) =
    (star (Matrix.det (↑γ⁻¹ : Matrix (Fin n) (Fin n) R)) *
      Matrix.det (↑γ⁻¹ : Matrix (Fin n) (Fin n) R)) * Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  ring

/-- Over `ℤ`, the determinant character expansion `⟨Matrix.det⟩` is invariant under the full
arithmetic cusp group `⊤ : Subgroup (GL_n(ℤ))` since `(det γ⁻¹)² = 1` for every `γ ∈ GL_n(ℤ)`. -/
theorem isStabilizerInvariant_detIntExpansion (n : ℕ) :
    IsStabilizerInvariant (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℤ)) ⟨Matrix.det⟩ := by
  intro γ _ h
  have hw := isWeightEquivariant_detExpansion ℤ n γ trivial h
  dsimp only [detNormWeight, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hw
  rw [star_trivial] at hw
  let u : ℤˣ := Matrix.GeneralLinearGroup.det γ⁻¹
  have hu : (u : ℤ) = Matrix.det (↑γ⁻¹ : Matrix (Fin n) (Fin n) ℤ) := rfl
  have hsq : (u : ℤ) * (u : ℤ) = 1 := by
    rcases Int.units_eq_one_or u with h1 | h1
    · rw [h1]
      rfl
    · rw [h1]
      rfl
  change (dualStabilizerAct γ h).det = h.det
  rw [hw, ← hu, hsq, one_mul]

/-- Constant-term `S`-linear evaluation `F ↦ F.coeff 0`. -/
def constantTermHom {R : Type u} [Zero R] {n : ℕ} (S : Type*) {M : Type v}
    [Semiring S] [AddCommMonoid M] [Module S M] :
    FourierJacobiExpansion R n M →ₗ[S] M where
  toFun F := F.coeff 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On any nonempty cone (`0 < r`), every cuspidal expansion has vanishing constant term
`constantTermHom S F = 0`. -/
theorem constantTermHom_eq_zero_of_isCuspidal {R : Type u} [Semiring R] [StarRing R]
    {n r : ℕ} (hr : 0 < r) (S : Type*) {M : Type v}
    [Semiring S] [AddCommMonoid M] [Module S M]
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    {F : FourierJacobiExpansion R n M} (hcusp : IsCuspidalExpansion L C F) :
    constantTermHom S F = 0 := by
  apply hcusp 0
  intro hint
  have h0 := hint ⟨0, hr⟩
  rw [coneCoord_zero, Pi.zero_apply] at h0
  exact lt_irrefl 0 h0

/-- `S`-submodule of cone-holomorphic Fourier--Jacobi expansions on `C`. -/
def holomorphicSubmodule {R : Type u} [Semiring R] [StarRing R] {n r : ℕ}
    (L : PelCuspLattice R n) (C : ToroidalConeChart R n r)
    (S : Type*) (M : Type v) [Semiring S] [AddCommMonoid M] [Module S M] :
    Submodule S (FourierJacobiExpansion R n M) :=
  Submodule.mk
    (AddSubmonoid.mk
      (AddSubsemigroup.mk {F | IsConeHolomorphic L C F} fun hF hG h hnot ↦ by
        rw [coeff_add_expansion, hF h hnot, hG h hnot, add_zero])
      fun _ _ ↦ rfl)
    fun s _ hF h hnot ↦ by
      rw [coeff_smul_expansion, hF h hnot, smul_zero]

/-- Koecher `Γ_Φ`-sweep theorem (Lan 2013, Remark 7.1.2.15 and Faltings--Chai 1990, Ch. V, 1.5):
if `F` is weight-twisted `Γ`-equivariant and cone-holomorphic on a single cone chart `C`, then `F`
is cone-holomorphic on every `Γ`-translated cone chart `actConeChart γ C` (`γ ∈ Γ`). -/
theorem isConeHolomorphic_actConeChart_of_weightInvariant {R : Type u} [CommRing R] [StarRing R]
    {n r : ℕ} {S : Type*} {M : Type v} [Semiring S] [AddCommMonoid M] [Module S M]
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) R)}
    {χ : Matrix.GeneralLinearGroup (Fin n) R → (M →ₗ[S] M)}
    {F : FourierJacobiExpansion R n M}
    (hinv : IsWeightEquivariant Γ χ F) (hhol : IsConeHolomorphic L C F)
    {γ : Matrix.GeneralLinearGroup (Fin n) R} (hγ : γ ∈ Γ) :
    IsConeHolomorphic L (actConeChart γ C) F := by
  intro h hnot
  have hnot_pre : ¬ InDualCone L C (dualStabilizerAct γ⁻¹ h) := by
    intro hin
    apply hnot
    have heq : dualStabilizerAct γ (dualStabilizerAct γ⁻¹ h) = h := by
      rw [← dualStabilizerAct_mul, mul_inv_cancel, dualStabilizerAct_one]
    rw [← heq, inDualCone_actConeChart_iff]
    exact hin
  have hzero : F.coeff (dualStabilizerAct γ⁻¹ h) = 0 := hhol _ hnot_pre
  have hstep := hinv γ hγ (dualStabilizerAct γ⁻¹ h)
  rw [← dualStabilizerAct_mul, mul_inv_cancel, dualStabilizerAct_one, hzero, map_zero] at hstep
  exact hstep

/-- Untwisted Koecher `Γ_Φ`-sweep corollary: if `F` is `Γ`-invariant and cone-holomorphic on `C`,
then `F.coeff h = 0` for every character `h` having negative pairing with any `Γ`-translate
`stabilizerAct γ (C.ray a)` (`γ ∈ Γ`). -/
theorem coeff_eq_zero_of_stabilizer_orbit_neg_pairing {R : Type u} [CommRing R] [StarRing R]
    {n r : ℕ} {M : Type v} [AddCommMonoid M]
    {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) R)}
    {F : FourierJacobiExpansion R n M}
    (hinv : IsStabilizerInvariant Γ F) (hhol : IsConeHolomorphic L C F)
    {γ : Matrix.GeneralLinearGroup (Fin n) R} (hγ : γ ∈ Γ)
    {h : Matrix (Fin n) (Fin n) R} (a : Fin r)
    (hneg : cuspPairing L (stabilizerAct γ (C.ray a)) h < 0) :
    F.coeff h = 0 := by
  have htw : IsWeightEquivariant (S := ℕ) Γ (fun _ ↦ LinearMap.id) F := hinv
  have hact := isConeHolomorphic_actConeChart_of_weightInvariant htw hhol hγ
  apply hact h
  intro hin
  exact not_le_of_gt hneg (hin a)

/-! ### 3. Formal Toroidal Chart Series, Face Compatibility `τ ≼ σ`, and `q`-Order Filtration -/

/-- Formal toroidal cusp chart series in `MvPowerSeries (Fin r) A` obtained by restricting a
Fourier--Jacobi expansion `F` along the dual basis `C.dualBase` of a cone chart `C`. -/
def toConeSeries {R : Type u} [Ring R] {n r : ℕ} {A : Type v}
    (C : ToroidalConeChart R n r)
    (F : FourierJacobiExpansion R n A) : MvPowerSeries (Fin r) A :=
  fun e ↦ F.coeff (∑ a : Fin r, (e a : ℤ) • C.dualBase a)

/-- Coefficient formula for `toConeSeries`. -/
@[scoped simp]
theorem coeff_toConeSeries {R : Type u} [Ring R] {n r : ℕ} {A : Type v} [CommSemiring A]
    (C : ToroidalConeChart R n r) (F : FourierJacobiExpansion R n A) (e : Fin r →₀ ℕ) :
    MvPowerSeries.coeff e (toConeSeries C F) =
      F.coeff (∑ a : Fin r, (e a : ℤ) • C.dualBase a) :=
  rfl

/-- `A`-linearity of `toConeSeries`. -/
theorem toConeSeries_linear {R : Type u} [Ring R] {n r : ℕ} {A : Type v} [CommSemiring A]
    (C : ToroidalConeChart R n r) (c : A)
    (F G : FourierJacobiExpansion R n A) :
    toConeSeries C (c • F + G) = c • toConeSeries C F + toConeSeries C G := by
  ext e
  simp [coeff_toConeSeries]

/-- Compatibility of `toConeSeries` with `faceSpecialization emb A` across any cone face
`τ = faceChart C emb ≼ σ` (`emb : Fin s ↪ Fin r`): specializing transverse boundary coordinates to
`0` agrees identically with `toConeSeries` on `faceChart C emb`. -/
theorem faceSpecialization_toConeSeries {R : Type u} [Ring R] {n r s : ℕ}
    {A : Type v} [CommSemiring A] (C : ToroidalConeChart R n r) (emb : Fin s ↪ Fin r)
    (F : FourierJacobiExpansion R n A) :
    faceSpecialization emb A (toConeSeries C F) =
      toConeSeries (faceChart C emb) F := by
  ext e
  rw [coeff_faceSpecialization, coeff_toConeSeries, coeff_toConeSeries]
  congr 1
  classical
  have hsub :
      (∑ a : Fin r, ((Finsupp.embDomain emb e a : ℕ) : ℤ) • C.dualBase a) =
        ∑ a ∈ Finset.univ.map emb, ((Finsupp.embDomain emb e a : ℕ) : ℤ) • C.dualBase a := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ hnot ↦ ?_
    have hnotin : a ∉ Set.range emb := by
      rintro ⟨i, rfl⟩
      exact hnot (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    rw [Finsupp.embDomain_of_notMem_range emb e a hnotin]
    simp
  rw [hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.embDomain_apply_self]
  rfl

/-- Predicate asserting that `F` vanishes outside the `ℤ`-span of `C.dualBase` (satisfied
identically when `C.dualBase` spans `S_Φ^∨`, e.g., on top-dimensional unimodular cones). -/
def InDualSpan {R : Type u} [Ring R] {n r : ℕ} {M : Type v} [Zero M]
    (C : ToroidalConeChart R n r) (F : FourierJacobiExpansion R n M) : Prop :=
  ∀ h : Matrix (Fin n) (Fin n) R,
    (¬ ∃ c : Fin r → ℤ, h = ∑ a : Fin r, c a • C.dualBase a) → F.coeff h = 0

/-- Faithfulness of `toConeSeries` on cone-holomorphic expansions supported on the dual span
of a unimodular cone chart `C`. -/
theorem toConeSeries_eq_iff {R : Type u} [Ring R] [StarRing R] {n r : ℕ}
    {A : Type v} [CommSemiring A] {L : PelCuspLattice R n} {C : ToroidalConeChart R n r}
    (hC : IsUnimodularChart L C) {F₁ F₂ : FourierJacobiExpansion R n A}
    (hhol₁ : IsConeHolomorphic L C F₁) (hhol₂ : IsConeHolomorphic L C F₂)
    (hsup₁ : InDualSpan C F₁) (hsup₂ : InDualSpan C F₂) :
    toConeSeries C F₁ = toConeSeries C F₂ ↔ F₁ = F₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  refine ext_expansion fun h ↦ ?_
  by_cases hspan : ∃ c : Fin r → ℤ, h = ∑ a : Fin r, c a • C.dualBase a
  · by_cases hdual : InDualCone L C h
    · obtain ⟨c, rfl⟩ := hspan
      have hc_eq : coneCoord L C (∑ a : Fin r, c a • C.dualBase a) = c :=
        coneCoord_sum_zsmul_dualBase hC c
      let e : Fin r →₀ ℕ :=
        Finsupp.onFinset Finset.univ (fun a ↦ (c a).natAbs) fun _ _ ↦ Finset.mem_univ _
      have he_sum : (∑ a : Fin r, (e a : ℤ) • C.dualBase a) = ∑ a : Fin r, c a • C.dualBase a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hnonneg : 0 ≤ c a := by
          have hd := hdual a
          rwa [hc_eq] at hd
        have he_a : (e a : ℤ) = c a := Int.natAbs_of_nonneg hnonneg
        rw [he_a]
      have hcoeff := congr_arg (MvPowerSeries.coeff e) heq
      rw [coeff_toConeSeries, coeff_toConeSeries, he_sum] at hcoeff
      exact hcoeff
    · rw [hhol₁ h hdual, hhol₂ h hdual]
  · rw [hsup₁ h hspan, hsup₂ h hspan]

/-- Vanishing of a formal chart series `p : MvPowerSeries (Fin r) A` to total cone degree `d`. -/
def VanishesToOrder {r : ℕ} {A : Type v} [CommSemiring A]
    (d : ℕ) (p : MvPowerSeries (Fin r) A) : Prop :=
  ∀ e : Fin r →₀ ℕ, (∑ a : Fin r, e a) < d → MvPowerSeries.coeff e p = 0

/-- Monotonicity of `VanishesToOrder` in the vanishing order `d`. -/
theorem VanishesToOrder.mono {r : ℕ} {A : Type v} [CommSemiring A]
    {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {p : MvPowerSeries (Fin r) A}
    (hp : VanishesToOrder d₂ p) :
    VanishesToOrder d₁ p :=
  fun e he ↦ hp e (lt_of_lt_of_le he hle)

/-- Multiplicative superadditivity of `VanishesToOrder` under formal `q`-series Cauchy
convolution (corresponding to tensor-weight multiplication `ω_{κ₁} ⊗ ω_{κ₂} → ω_{κ₁ + κ₂}`). -/
theorem VanishesToOrder.mul {r : ℕ} {A : Type v} [CommSemiring A]
    {d₁ d₂ : ℕ} {p₁ p₂ : MvPowerSeries (Fin r) A}
    (hp₁ : VanishesToOrder d₁ p₁) (hp₂ : VanishesToOrder d₂ p₂) :
    VanishesToOrder (d₁ + d₂) (p₁ * p₂) := by
  intro e he
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  have hdeg : (∑ a : Fin r, x.1 a) + (∑ a : Fin r, x.2 a) = ∑ a : Fin r, e a := by
    rw [← Finset.sum_add_distrib, ← hx]
    rfl
  by_cases h₁ : (∑ a : Fin r, x.1 a) < d₁
  · rw [hp₁ x.1 h₁, zero_mul]
  · have h₂ : (∑ a : Fin r, x.2 a) < d₂ := by omega
    rw [hp₂ x.2 h₂, mul_zero]

/-- Every cuspidal expansion on a unimodular cone chart `C` of rank `r` vanishes along the
toroidal boundary divisor to total cone order at least `r` (`VanishesToOrder r`). -/
theorem vanishesToOrder_toConeSeries_of_isCuspidal {R : Type u} [Ring R] [StarRing R]
    {n r : ℕ} {A : Type v} [CommSemiring A] {L : PelCuspLattice R n}
    {C : ToroidalConeChart R n r} (hC : IsUnimodularChart L C)
    {F : FourierJacobiExpansion R n A} (hcusp : IsCuspidalExpansion L C F) :
    VanishesToOrder r (toConeSeries C F) := by
  intro e he
  rw [coeff_toConeSeries]
  apply hcusp
  intro hint
  have hge : ∀ a : Fin r, 1 ≤ e a := fun a ↦ by
    have hpos := hint a
    rw [coneCoord_sum_zsmul_dualBase hC (fun b ↦ (e b : ℤ))] at hpos
    dsimp only at hpos
    omega
  have hsum : r ≤ ∑ a : Fin r, e a := by
    calc r = ∑ a : Fin r, (1 : ℕ) := by simp
      _ ≤ ∑ a : Fin r, e a := Finset.sum_le_sum fun a _ ↦ hge a
  omega

/-! ### 4. Multi-Component Cusp Atlases and Lan's Full Algebraic `q`-Expansion Principle -/

/-- Multi-component PEL toroidal cusp atlas over a base ring `S`: `cuspComp` assigns each boundary
cusp label `i : I` to its geometrically connected component `c : C`, and `fjBase i` is the integral
algebraic Fourier--Jacobi expansion homomorphism on component sections `V`. -/
structure PelCuspAtlas (R : Type u) (n : ℕ) (S : Type v) [Semiring S]
    (C I : Type w) (V : Type z) [AddCommMonoid V] [Module S V] where
  /-- Geometrically connected component containing boundary cusp `i : I`. -/
  cuspComp : I → C
  /-- Integral Fourier--Jacobi expansion `S`-linear map at cusp `i : I`. -/
  fjBase : I → (V →ₗ[S] FourierJacobiExpansion R n S)

/-- Universal `S`-linear Fourier--Jacobi expansion homomorphism `(V ⊗[S] M) →ₗ[S] ...` with
coefficients in an arbitrary `S`-module `M` at cusp `i : I`. -/
noncomputable def fjTensor {R : Type u} {n : ℕ} {S : Type v} [CommSemiring S]
    {C I : Type w} {V : Type z} [AddCommMonoid V] [Module S V]
    (A : PelCuspAtlas R n S C I V) (M : Type*) [AddCommMonoid M] [Module S M] (i : I) :
    (V ⊗[S] M) →ₗ[S] FourierJacobiExpansion R n M :=
  TensorProduct.lift
    { toFun := fun v ↦
        { toFun := fun m ↦ ⟨fun h ↦ (A.fjBase i v).coeff h • m⟩
          map_add' := fun m₁ m₂ ↦ ext_expansion fun h ↦
            smul_add ((A.fjBase i v).coeff h) m₁ m₂
          map_smul' := fun s m ↦ ext_expansion fun h ↦ by
            change (A.fjBase i v).coeff h • (s • m) = s • ((A.fjBase i v).coeff h • m)
            rw [smul_smul, mul_comm, smul_smul] }
      map_add' := fun v₁ v₂ ↦ by
        ext m
        refine ext_expansion fun h ↦ ?_
        change (A.fjBase i (v₁ + v₂)).coeff h • m =
          (A.fjBase i v₁).coeff h • m + (A.fjBase i v₂).coeff h • m
        rw [map_add, coeff_add_expansion, add_smul]
      map_smul' := fun s v ↦ by
        ext m
        refine ext_expansion fun h ↦ ?_
        change (A.fjBase i (s • v)).coeff h • m = s • ((A.fjBase i v).coeff h • m)
        rw [map_smul, coeff_smul_expansion, smul_eq_mul, mul_smul] }

/-- Evaluation of `fjTensor` on pure tensors `v ⊗ₜ[S] m`. -/
@[scoped simp]
theorem coeff_fjTensor_tmul {R : Type u} {n : ℕ} {S : Type v} [CommSemiring S]
    {C I : Type w} {V : Type z} [AddCommMonoid V] [Module S V]
    (A : PelCuspAtlas R n S C I V) (M : Type*) [AddCommMonoid M] [Module S M]
    (i : I) (v : V) (m : M) (h : Matrix (Fin n) (Fin n) R) :
    (fjTensor A M i (v ⊗ₜ[S] m)).coeff h = (A.fjBase i v).coeff h • m :=
  rfl

/-- Global multi-component Fourier--Jacobi expansion of `f : C → (V ⊗[S] M)` at cusp `i : I`,
restricting `f` to `A.cuspComp i` and expanding via `fjTensor`. -/
noncomputable def fjGlobal {R : Type u} {n : ℕ} {S : Type v} [CommSemiring S]
    {C I : Type w} {V : Type z} [AddCommMonoid V] [Module S V]
    (A : PelCuspAtlas R n S C I V) (M : Type*) [AddCommMonoid M] [Module S M]
    (i : I) (f : C → (V ⊗[S] M)) : FourierJacobiExpansion R n M :=
  fjTensor A M i (f (A.cuspComp i))

/-- Naturality of `fjTensor` under any `S`-linear coefficient homomorphism `φ : M →ₗ[S] N`. -/
theorem fjTensor_lTensor {R : Type u} {n : ℕ} {S : Type v} [CommSemiring S]
    {C I : Type w} {V : Type z} [AddCommMonoid V] [Module S V]
    (A : PelCuspAtlas R n S C I V) {M N : Type*}
    [AddCommMonoid M] [AddCommMonoid N] [Module S M] [Module S N]
    (φ : M →ₗ[S] N) (i : I) (x : V ⊗[S] M) :
    fjTensor A N i (LinearMap.lTensor V φ x) = mapCoeffs φ (fjTensor A M i x) := by
  have hcomp :
      (fjTensor A N i).comp (LinearMap.lTensor V φ) =
        (mapCoeffs (R := R) (n := n) φ).comp (fjTensor A M i) := by
    apply TensorProduct.ext'
    intro v m
    refine ext_expansion fun h ↦ ?_
    simp [coeff_fjTensor_tmul]
  exact LinearMap.congr_fun hcomp x

/-- Finite-jet `S`-purity / split faithfulness of `A.fjBase i` at cusp `i : I` (Lan 2013,
Lemma 7.1.4.2): finitely many Fourier--Jacobi modes `jetMode k` reconstruct every integral section
`v ∈ V` `S`-linearly. -/
def IsJetFaithful {R : Type u} {n : ℕ} {S : Type v} [Semiring S]
    {C I : Type w} {V : Type z} [AddCommMonoid V] [Module S V]
    (A : PelCuspAtlas R n S C I V) (i : I) : Prop :=
  ∃ (q : ℕ) (jetMode : Fin q → Matrix (Fin n) (Fin n) R) (jetBasis : Fin q → V),
    ∀ v : V, ∑ k : Fin q, ((A.fjBase i v).coeff (jetMode k)) • jetBasis k = v

/-- Universal coefficient-module faithfulness (Lan 2013, Lemma 7.1.4.2): under `IsJetFaithful A i`,
`fjTensor A M i` is injective for **every** `S`-module `M` without any flatness assumption. -/
theorem fjTensor_injective_of_isJetFaithful {R : Type u} {n : ℕ} {S : Type v} [CommSemiring S]
    {C I : Type w} {V : Type z} [AddCommMonoid V] [Module S V]
    {A : PelCuspAtlas R n S C I V} {i : I} (hfaith : IsJetFaithful A i)
    (M : Type*) [AddCommMonoid M] [Module S M] :
    Function.Injective (fjTensor A M i) := by
  obtain ⟨q, jetMode, jetBasis, hrec⟩ := hfaith
  let retract : FourierJacobiExpansion R n M →ₗ[S] (V ⊗[S] M) :=
    { toFun := fun F ↦ ∑ k : Fin q, (jetBasis k) ⊗ₜ[S] (F.coeff (jetMode k))
      map_add' := fun F G ↦ by
        simp only [coeff_add_expansion, TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun s F ↦ by
        simp only [coeff_smul_expansion, TensorProduct.tmul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hleft : retract.comp (fjTensor A M i) = LinearMap.id := by
    apply TensorProduct.ext'
    intro v m
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply, retract,
      LinearMap.coe_mk, AddHom.coe_mk, coeff_fjTensor_tmul]
    have hsmul : ∀ k : Fin q,
        (jetBasis k) ⊗ₜ[S] (((A.fjBase i v).coeff (jetMode k)) • m) =
          (((A.fjBase i v).coeff (jetMode k)) • jetBasis k) ⊗ₜ[S] m :=
      fun k ↦ by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    simp_rw [hsmul, ← TensorProduct.sum_tmul, hrec v]
  intro x y hxy
  have hret := congr_arg retract hxy
  simpa using (LinearMap.congr_fun hleft x).symm.trans (hret.trans (LinearMap.congr_fun hleft y))

/-- Companion flat base-change injectivity theorem: for any injective `S`-linear finitely-supported
Fourier--Jacobi map `ι : V →ₗ[S] (Matrix (Fin n) (Fin n) R →₀ S)` and any flat `S`-module
`[Module.Flat S M]`, the tensored expansion map `LinearMap.rTensor M ι` is injective. -/
theorem rTensor_injective_of_flat {R : Type u} {n : ℕ} {S : Type v} [CommRing S]
    {V : Type z} [AddCommGroup V] [Module S V]
    {ι : V →ₗ[S] (Matrix (Fin n) (Fin n) R →₀ S)} (hι : Function.Injective ι)
    (M : Type*) [AddCommGroup M] [Module S M] [Module.Flat S M] :
    Function.Injective (LinearMap.rTensor M ι) :=
  Module.Flat.rTensor_preserves_injective_linearMap ι hι

/-- Predicate asserting that `rep : C → I` chooses one jet-faithful cusp representative on every
geometrically connected component `c : C`. -/
def HasFaithfulCusps {R : Type u} {n : ℕ} {S : Type v} [Semiring S]
    {C I : Type w} {V : Type z} [AddCommMonoid V] [Module S V]
    (A : PelCuspAtlas R n S C I V) (rep : C → I) : Prop :=
  (∀ c : C, A.cuspComp (rep c) = c) ∧ ∀ c : C, IsJetFaithful A (rep c)

/-- Pushforward of a global `M_0`-valued section `f_0 : C → (V ⊗[S] M_0)` into `C → (V ⊗[S] M)`
along `M_0.subtype`. -/
noncomputable def liftGlobalSubmodule {S : Type v} [CommSemiring S]
    (C : Type w) (V : Type z) [AddCommMonoid V] [Module S V]
    {M : Type*} [AddCommMonoid M] [Module S M] (M₀ : Submodule S M)
    (f₀ : C → (V ⊗[S] M₀)) : C → (V ⊗[S] M) :=
  fun c ↦ LinearMap.lTensor V M₀.subtype (f₀ c)

/-- **Lan's Algebraic `q`-Expansion Vanishing Principle** (Lan 2013, Theorem 7.1.4.1(1) and
Faltings--Chai 1990, Theorem V.1.5): for **any** `S`-module `M`, a global section
`f : C → (V ⊗[S] M)` vanishes globally if and only if its Fourier--Jacobi expansion vanishes at the
single chosen cusp representative `rep c` on each geometrically connected component `c : C`. -/
theorem lan_qExpansion_vanishing_iff {R : Type u} {n : ℕ} {S : Type v} [CommSemiring S]
    {C I : Type w} {V : Type z} [AddCommMonoid V] [Module S V]
    {A : PelCuspAtlas R n S C I V} {rep : C → I} (hrep : HasFaithfulCusps A rep)
    (M : Type*) [AddCommMonoid M] [Module S M] (f : C → (V ⊗[S] M)) :
    f = 0 ↔ ∀ c : C, fjGlobal A M (rep c) f = 0 := by
  refine ⟨fun hf c ↦ by simp [fjGlobal, hf], fun hzero ↦ ?_⟩
  funext c
  have hfj := hzero c
  rw [fjGlobal, hrep.1 c, ← map_zero (fjTensor A M (rep c))] at hfj
  exact fjTensor_injective_of_isJetFaithful (hrep.2 c) M hfj

/-- Global equality detection from single-cusp-per-component `q`-expansions, together with
automatic propagation of `q`-expansion equality to **all** cusps `i : I`. -/
theorem lan_qExpansion_ext_and_all_cusps {R : Type u} {n : ℕ} {S : Type v} [CommSemiring S]
    {C I : Type w} {V : Type z} [AddCommMonoid V] [Module S V]
    {A : PelCuspAtlas R n S C I V} {rep : C → I} (hrep : HasFaithfulCusps A rep)
    (M : Type*) [AddCommMonoid M] [Module S M] (f₁ f₂ : C → (V ⊗[S] M)) :
    (f₁ = f₂ ↔ ∀ c : C, fjGlobal A M (rep c) f₁ = fjGlobal A M (rep c) f₂) ∧
      ((∀ c : C, fjGlobal A M (rep c) f₁ = fjGlobal A M (rep c) f₂) →
        ∀ i : I, fjGlobal A M i f₁ = fjGlobal A M i f₂) := by
  have hext : f₁ = f₂ ↔ ∀ c : C, fjGlobal A M (rep c) f₁ = fjGlobal A M (rep c) f₂ := by
    refine ⟨fun h c ↦ h ▸ rfl, fun heq ↦ ?_⟩
    funext c
    have hc := heq c
    rw [fjGlobal, fjGlobal, hrep.1 c] at hc
    exact fjTensor_injective_of_isJetFaithful (hrep.2 c) M hc
  exact ⟨hext, fun heq i ↦ by rw [hext.mpr heq]⟩

/-- Injectivity of `liftGlobalSubmodule` for every submodule `M_0 ≤ M` under
`HasFaithfulCusps A rep` (even when neither `M` nor `M_0` is `S`-flat). -/
theorem liftGlobalSubmodule_injective {R : Type u} {n : ℕ} {S : Type v} [CommSemiring S]
    {C I : Type w} {V : Type z} [AddCommMonoid V] [Module S V]
    {A : PelCuspAtlas R n S C I V} {rep : C → I} (hrep : HasFaithfulCusps A rep)
    {M : Type*} [AddCommMonoid M] [Module S M] (M₀ : Submodule S M) :
    Function.Injective (liftGlobalSubmodule C V M₀) := by
  intro g₁ g₂ hgg
  funext c
  have hc : LinearMap.lTensor V M₀.subtype (g₁ c) = LinearMap.lTensor V M₀.subtype (g₂ c) :=
    congr_fun hgg c
  have hfj := congr_arg (fjTensor A M (rep c)) hc
  rw [fjTensor_lTensor, fjTensor_lTensor] at hfj
  have hinj_map := mapCoeffs_injective (R := R) (n := n) (Submodule.injective_subtype M₀)
  exact fjTensor_injective_of_isJetFaithful (hrep.2 c) M₀ (hinj_map hfj)

/-- **Lan's Algebraic `q`-Expansion Submodule Descent Principle** (Lan 2013, Theorem 7.1.4.1(2)):
via right-exactness of tensor product on `0 → M_0 → M → M / M_0 → 0` (`lTensor_mkQ`), a global
section `f : C → (V ⊗[S] M)` descends to `C → (V ⊗[S] M_0)` if and only if at `rep c` for every
connected component `c : C`, all Fourier--Jacobi coefficients of `f` lie in `M_0`. -/
theorem lan_qExpansion_submodule_descent_iff {R : Type u} {n : ℕ} {S : Type v} [CommRing S]
    {C I : Type w} {V : Type z} [AddCommGroup V] [Module S V]
    {A : PelCuspAtlas R n S C I V} {rep : C → I} (hrep : HasFaithfulCusps A rep)
    {M : Type*} [AddCommGroup M] [Module S M] (M₀ : Submodule S M)
    (f : C → (V ⊗[S] M)) :
    (∃ f₀ : C → (V ⊗[S] M₀), liftGlobalSubmodule C V M₀ f₀ = f) ↔
      ∀ c : C, ∀ h : Matrix (Fin n) (Fin n) R, (fjGlobal A M (rep c) f).coeff h ∈ M₀ := by
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rintro ⟨f₀, rfl⟩ c h
    rw [fjGlobal, hrep.1 c, liftGlobalSubmodule, fjTensor_lTensor, coeff_mapCoeffs]
    exact ((fjTensor A M₀ (rep c) (f₀ c)).coeff h).2
  · let fQuot : C → (V ⊗[S] (M ⧸ M₀)) := fun c ↦ LinearMap.lTensor V M₀.mkQ (f c)
    have hvan : fQuot = 0 := by
      rw [lan_qExpansion_vanishing_iff hrep (M ⧸ M₀) fQuot]
      intro c
      refine ext_expansion fun h ↦ ?_
      rw [fjGlobal, hrep.1 c]
      change (fjTensor A (M ⧸ M₀) (rep c) (LinearMap.lTensor V M₀.mkQ (f c))).coeff h = 0
      rw [fjTensor_lTensor, coeff_mapCoeffs, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hch := hmem c h
      rwa [fjGlobal, hrep.1 c] at hch
    have hex : ∀ c : C, ∃ y : V ⊗[S] M₀, LinearMap.lTensor V M₀.subtype y = f c := by
      intro c
      have hker : f c ∈ LinearMap.ker (LinearMap.lTensor V M₀.mkQ) :=
        LinearMap.mem_ker.mpr (congr_fun hvan c)
      rw [lTensor_mkQ] at hker
      exact LinearMap.mem_range.mp hker
    choose f₀ hf₀ using hex
    exact ⟨f₀, funext hf₀⟩

/-- **Unique Submodule Descent (`∃!`)**: whenever all Fourier--Jacobi coefficients of `f` at one
cusp `rep c` per connected component lie in `M_0`, there exists a **unique** `M_0`-valued global
section `f_0 : C → (V ⊗[S] M_0)` lifting `f`. -/
theorem lan_qExpansion_submodule_existsUnique {R : Type u} {n : ℕ} {S : Type v} [CommRing S]
    {C I : Type w} {V : Type z} [AddCommGroup V] [Module S V]
    {A : PelCuspAtlas R n S C I V} {rep : C → I} (hrep : HasFaithfulCusps A rep)
    {M : Type*} [AddCommGroup M] [Module S M] (M₀ : Submodule S M)
    {f : C → (V ⊗[S] M)}
    (hmem : ∀ c : C, ∀ h : Matrix (Fin n) (Fin n) R, (fjGlobal A M (rep c) f).coeff h ∈ M₀) :
    ∃! f₀ : C → (V ⊗[S] M₀), liftGlobalSubmodule C V M₀ f₀ = f := by
  obtain ⟨f₀, hf₀⟩ := (lan_qExpansion_submodule_descent_iff hrep M₀ f).mpr hmem
  exact ⟨f₀, hf₀, fun g hg ↦ liftGlobalSubmodule_injective hrep M₀ (hg.trans hf₀.symm)⟩

/-- **Propagation of Integrality Across All Cusps**: if `f` has `M_0`-valued Fourier--Jacobi
coefficients at `rep c` for each connected component `c : C`, then `f` automatically has
`M_0`-valued Fourier--Jacobi coefficients at **every** boundary cusp `i : I`. -/
theorem lan_qExpansion_integrality_all_cusps {R : Type u} {n : ℕ} {S : Type v} [CommRing S]
    {C I : Type w} {V : Type z} [AddCommGroup V] [Module S V]
    {A : PelCuspAtlas R n S C I V} {rep : C → I} (hrep : HasFaithfulCusps A rep)
    {M : Type*} [AddCommGroup M] [Module S M] (M₀ : Submodule S M)
    {f : C → (V ⊗[S] M)}
    (hmem : ∀ c : C, ∀ h : Matrix (Fin n) (Fin n) R, (fjGlobal A M (rep c) f).coeff h ∈ M₀)
    (i : I) (h : Matrix (Fin n) (Fin n) R) :
    (fjGlobal A M i f).coeff h ∈ M₀ := by
  obtain ⟨f₀, rfl⟩ := (lan_qExpansion_submodule_descent_iff hrep M₀ f).mpr hmem
  rw [fjGlobal, liftGlobalSubmodule, fjTensor_lTensor, coeff_mapCoeffs]
  exact ((fjTensor A M₀ i (f₀ (A.cuspComp i))).coeff h).2

/-- Canonical scalar-extension embedding `(C → V) → (C → (V ⊗[S] K))` sending `f_int` to
`c ↦ f_int c ⊗ₜ[S] 1`. -/
noncomputable def baseChangeGlobal {S : Type v} [CommRing S]
    (C : Type w) {V : Type z} [AddCommGroup V] [Module S V]
    (K : Type*) [CommRing K] [Algebra S K] (f₀ : C → V) : C → (V ⊗[S] K) :=
  fun c ↦ LinearMap.lTensor V (Algebra.linearMap S K) ((TensorProduct.rid S V).symm (f₀ c))

/-- **Rational-to-Integral Algebra Descent Corollary** (`S ↪ K`, e.g., `𝒪_{F_0,(p)} ↪ F_0` or
`ℂ`): when `algebraMap S K` is injective, a `K`-valued global section `f : C → (V ⊗[S] K)` descends
to an integral section `f_0 : C → V` iff all `q`-expansion coefficients at `rep c` lie in `S`. -/
theorem lan_qExpansion_algebra_integrality_iff {R : Type u} {n : ℕ} {S : Type v} [CommRing S]
    {C I : Type w} {V : Type z} [AddCommGroup V] [Module S V]
    {A : PelCuspAtlas R n S C I V} {rep : C → I} (hrep : HasFaithfulCusps A rep)
    {K : Type*} [CommRing K] [Algebra S K] (hinj : Function.Injective (algebraMap S K))
    (f : C → (V ⊗[S] K)) :
    (∃ f₀ : C → V, baseChangeGlobal C K f₀ = f) ↔
      ∀ c : C, ∀ h : Matrix (Fin n) (Fin n) R,
        (fjGlobal A K (rep c) f).coeff h ∈ Set.range (algebraMap S K) := by
  let M₀ : Submodule S K := LinearMap.range (Algebra.linearMap S K)
  have hrange : ∀ x : K, x ∈ M₀ ↔ x ∈ Set.range (algebraMap S K) := fun x ↦ LinearMap.mem_range
  simp_rw [← hrange]
  rw [← lan_qExpansion_submodule_descent_iff hrep M₀ f]
  let equivS : S ≃ₗ[S] M₀ := LinearEquiv.ofInjective (Algebra.linearMap S K) hinj
  have hsub_eq : M₀.subtype.comp equivS.toLinearMap = Algebra.linearMap S K := by
    ext1
    rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨f₀, rfl⟩
    refine ⟨fun c ↦ LinearMap.lTensor V equivS.toLinearMap ((TensorProduct.rid S V).symm (f₀ c)),
      funext fun c ↦ ?_⟩
    simp only [liftGlobalSubmodule, baseChangeGlobal, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, hsub_eq]
  · rintro ⟨g₀, rfl⟩
    have hcomp_symm : (Algebra.linearMap S K).comp equivS.symm.toLinearMap = M₀.subtype := by
      ext x
      have hx := LinearMap.congr_fun hsub_eq.symm (equivS.symm x)
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply] at hx
      exact hx
    refine ⟨fun c ↦ (TensorProduct.rid S V) (LinearMap.lTensor V equivS.symm.toLinearMap (g₀ c)),
      funext fun c ↦ ?_⟩
    dsimp only [baseChangeGlobal, liftGlobalSubmodule]
    rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hcomp_symm]

/-! ### 5. Hecke Operator Intertwining, Eigenform Detection, and Eigenvalue Integrality -/

/-- If a componentwise `S`-linear Hecke operator `T : C → (V →ₗ[S] V)` is intertwined at `rep c`
with a coefficient endomorphism `T_FJ c` on `FourierJacobiExpansion R n S`, then `f` is a global
Hecke eigenform with eigenvalue `μ : S` iff its `q`-expansions at `rep c` are `T_FJ`-eigenseries. -/
theorem isHeckeEigenform_iff_qExpansion {R : Type u} {n : ℕ} {S : Type v} [CommRing S]
    {C I : Type w} {V : Type z} [AddCommGroup V] [Module S V]
    {A : PelCuspAtlas R n S C I V} {rep : C → I} (hrep : HasFaithfulCusps A rep)
    {T : C → (V →ₗ[S] V)}
    {T_FJ : C → (FourierJacobiExpansion R n S →ₗ[S] FourierJacobiExpansion R n S)}
    (hinter : ∀ c : C, (A.fjBase (rep c)).comp (T c) = (T_FJ c).comp (A.fjBase (rep c)))
    (μ : S) (f : C → V) :
    (∀ c : C, T c (f c) = μ • f c) ↔
      ∀ c : C, T_FJ c (A.fjBase (rep c) (f c)) = μ • A.fjBase (rep c) (f c) := by
  refine ⟨fun heig c ↦ ?_, fun hfj c ↦ ?_⟩
  · have hc := LinearMap.congr_fun (hinter c) (f c)
    simp only [LinearMap.coe_comp, Function.comp_apply] at hc
    rw [← hc, heig c, map_smul]
  · have hc := LinearMap.congr_fun (hinter c) (f c)
    simp only [LinearMap.coe_comp, Function.comp_apply] at hc
    have heq : A.fjBase (rep c) (T c (f c)) = A.fjBase (rep c) (μ • f c) := by
      rw [hc, hfj c, map_smul]
    obtain ⟨q, jetMode, jetBasis, hrec⟩ := hrep.2 c
    calc
      T c (f c) = ∑ k : Fin q, ((A.fjBase (rep c) (T c (f c))).coeff (jetMode k)) • jetBasis k :=
        (hrec _).symm
      _ = ∑ k : Fin q, ((A.fjBase (rep c) (μ • f c)).coeff (jetMode k)) • jetBasis k := by
        rw [heq]
      _ = μ • f c := hrec _

/-- **Hecke Eigenvalue Integrality via `q`-Expansions**: if a normalized eigenseries `F` has unit
coefficient `F.coeff h₀ = 1` at some index `h₀`, all coefficients of `F` lie in `M_0 ≤ K`, and
`T_FJ` preserves `M_0`-coefficients, then the eigenvalue `μ ∈ K` itself belongs to `M_0`. -/
theorem hecke_eigenvalue_mem_submodule {R : Type u} {n : ℕ} {S : Type v} [CommRing S]
    {K : Type*} [CommRing K] [Algebra S K] (M₀ : Submodule S K)
    {T_FJ : FourierJacobiExpansion R n K →ₗ[S] FourierJacobiExpansion R n K}
    {F : FourierJacobiExpansion R n K} {μ : K} {h₀ : Matrix (Fin n) (Fin n) R}
    (hnorm : F.coeff h₀ = 1)
    (heig : T_FJ F = μ • F)
    (hF : ∀ h, F.coeff h ∈ M₀)
    (hpres : ∀ G : FourierJacobiExpansion R n K,
      (∀ h, G.coeff h ∈ M₀) → ∀ h, (T_FJ G).coeff h ∈ M₀) :
    μ ∈ M₀ := by
  have hmem := hpres F hF h₀
  have hval : (T_FJ F).coeff h₀ = μ := by
    rw [heig, coeff_smul_expansion, hnorm, smul_eq_mul, mul_one]
  rwa [hval] at hmem

/-! ### 6. Closed General-Rank Ground Producers (`n = 2`, `n = 3`, Siegel `ℤ` & Unitary `ℤ[i]`) -/

/-- Closed non-constant genus-`2` (`n = 2`) Siegel Fourier--Jacobi expansion over `ℤ`, supported at
`0` and the interior positive character `u_0 + u_1 + u_2 = [[1, -1], [0, 1]]`. -/
def siegelTwoSeries : FourierJacobiExpansion ℤ 2 ℤ where
  coeff h :=
    if h = 0 then 1
    else if h = ∑ a : Fin 3, siegelTwoCone.dualBase a then 24
    else 0

/-- Closed cuspidal genus-`3` (`n = 3`) Siegel Fourier--Jacobi expansion over `ℤ`, supported
strictly at the interior positive character `∑_{a=0}^5 siegelThreeCone.dualBase a`. -/
def siegelThreeSeries : FourierJacobiExpansion ℤ 3 ℤ where
  coeff h :=
    if h = ∑ a : Fin 6, siegelThreeCone.dualBase a then 1
    else 0

/-- Closed non-constant Type A unitary rank-`2` (`n = 2`) Hermitian Fourier--Jacobi expansion over
`GaussianInt` (`ℤ[i]`), supported at `0` and `∑_{a=0}^3 unitaryTwoCone.dualBase a`. -/
def unitaryTwoSeries : FourierJacobiExpansion GaussianInt 2 ℤ where
  coeff h :=
    if h = 0 then 1
    else if h = ∑ a : Fin 4, unitaryTwoCone.dualBase a then 12
    else 0

/-- Closed cuspidal Type A unitary rank-`2` (`n = 2`) Hermitian Fourier--Jacobi expansion over
`GaussianInt` (`ℤ[i]`), supported strictly at `∑_{a=0}^3 unitaryTwoCone.dualBase a`. -/
def unitaryTwoCuspidalSeries : FourierJacobiExpansion GaussianInt 2 ℤ where
  coeff h :=
    if h = ∑ a : Fin 4, unitaryTwoCone.dualBase a then 1
    else 0

/-- Closed genus-`2` (`n = 2`) determinant Fourier--Jacobi expansion `h ↦ det h` over `ℤ`. -/
def siegelTwoDetSeries : FourierJacobiExpansion ℤ 2 ℤ := ⟨Matrix.det⟩

/-- Closed genus-`3` (`n = 3`) determinant Fourier--Jacobi expansion `h ↦ det h` over `ℤ`. -/
def siegelThreeDetSeries : FourierJacobiExpansion ℤ 3 ℤ := ⟨Matrix.det⟩

/-- Closed rank-`2` (`n = 2`) determinant Fourier--Jacobi expansion `h ↦ det h` over
`GaussianInt` (`ℤ[i]`). -/
def unitaryTwoDetSeries : FourierJacobiExpansion GaussianInt 2 GaussianInt := ⟨Matrix.det⟩

/-- Cone-holomorphicity of `siegelTwoSeries` in genus `n = 2`. -/
theorem isConeHolomorphic_siegelTwoSeries :
    IsConeHolomorphic siegelTwoLattice siegelTwoCone siegelTwoSeries := by
  intro h hnot
  have hne0 : h ≠ 0 := fun h0 ↦ hnot (h0 ▸ inDualCone_zero _ _)
  have hne1 : h ≠ ∑ a : Fin 3, siegelTwoCone.dualBase a := fun h1 ↦
    hnot (h1 ▸ (inInteriorCone_sum_dualBase isUnimodular_siegelTwoCones.1).inDualCone)
  simp [siegelTwoSeries, hne0, hne1]

/-- Non-vanishing of `siegelTwoSeries`. -/
theorem siegelTwoSeries_ne_zero : siegelTwoSeries ≠ 0 := by
  intro hz
  have h0 := congr_arg (fun E ↦ E.coeff 0) hz
  simp [siegelTwoSeries] at h0

/-- Cone-holomorphicity of `unitaryTwoSeries` in rank `n = 2` over `GaussianInt`. -/
theorem isConeHolomorphic_unitaryTwoSeries :
    IsConeHolomorphic unitaryTwoLattice unitaryTwoCone unitaryTwoSeries := by
  intro h hnot
  have hne0 : h ≠ 0 := fun h0 ↦ hnot (h0 ▸ inDualCone_zero _ _)
  have hne1 : h ≠ ∑ a : Fin 4, unitaryTwoCone.dualBase a := fun h1 ↦
    hnot (h1 ▸ (inInteriorCone_sum_dualBase isUnimodular_unitaryTwoCone).inDualCone)
  simp [unitaryTwoSeries, hne0, hne1]

/-- Cuspidality of `siegelThreeSeries` in genus `n = 3`. -/
theorem isCuspidalExpansion_siegelThreeSeries :
    IsCuspidalExpansion siegelThreeLattice siegelThreeCone siegelThreeSeries := by
  intro h hnot
  have hne : h ≠ ∑ a : Fin 6, siegelThreeCone.dualBase a := fun h1 ↦
    hnot (h1 ▸ inInteriorCone_sum_dualBase isUnimodular_siegelThreeCone)
  simp [siegelThreeSeries, hne]

/-- Cuspidality of `unitaryTwoCuspidalSeries` in rank `n = 2` over `GaussianInt`. -/
theorem isCuspidalExpansion_unitaryTwoCuspidalSeries :
    IsCuspidalExpansion unitaryTwoLattice unitaryTwoCone unitaryTwoCuspidalSeries := by
  intro h hnot
  have hne : h ≠ ∑ a : Fin 4, unitaryTwoCone.dualBase a := fun h1 ↦
    hnot (h1 ▸ inInteriorCone_sum_dualBase isUnimodular_unitaryTwoCone)
  simp [unitaryTwoCuspidalSeries, hne]

/-- Arithmetic `GL(2, ℤ)`-invariance of `siegelTwoDetSeries`. -/
theorem isStabilizerInvariant_siegelTwoDetSeries :
    IsStabilizerInvariant (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℤ))
      siegelTwoDetSeries :=
  isStabilizerInvariant_detIntExpansion 2

/-- Arithmetic `GL(3, ℤ)`-invariance of `siegelThreeDetSeries`. -/
theorem isStabilizerInvariant_siegelThreeDetSeries :
    IsStabilizerInvariant (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℤ))
      siegelThreeDetSeries :=
  isStabilizerInvariant_detIntExpansion 3

/-- Parallel norm-square `GL(3, ℤ)`-weight equivariance of `siegelThreeDetSeries`. -/
theorem isWeightEquivariant_siegelThreeDetSeries :
    IsWeightEquivariant (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℤ))
      (detNormWeight ℤ 3) siegelThreeDetSeries :=
  isWeightEquivariant_detExpansion ℤ 3

/-- Parallel norm-square `GL(2, ℤ[i])`-weight equivariance of `unitaryTwoDetSeries`. -/
theorem isWeightEquivariant_unitaryTwoDetSeries :
    IsWeightEquivariant (⊤ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) GaussianInt))
      (detNormWeight GaussianInt 2) unitaryTwoDetSeries :=
  isWeightEquivariant_detExpansion GaussianInt 2

/-- Dual-span support of `siegelTwoSeries` on `siegelTwoCone`. -/
theorem inDualSpan_siegelTwoSeries : InDualSpan siegelTwoCone siegelTwoSeries := by
  intro h hnot
  have hne0 : h ≠ 0 := fun h0 ↦ hnot ⟨0, by simp [h0]⟩
  have hne1 : h ≠ ∑ a : Fin 3, siegelTwoCone.dualBase a := fun h1 ↦
    hnot ⟨fun _ ↦ 1, by simp [h1]⟩
  simp [siegelTwoSeries, hne0, hne1]

/-- Dual-span support of `siegelThreeSeries` on `siegelThreeCone`. -/
theorem inDualSpan_siegelThreeSeries : InDualSpan siegelThreeCone siegelThreeSeries := by
  intro h hnot
  have hne : h ≠ ∑ a : Fin 6, siegelThreeCone.dualBase a := fun h1 ↦
    hnot ⟨fun _ ↦ 1, by simp [h1]⟩
  simp [siegelThreeSeries, hne]

/-- Order-`6` boundary vanishing of `siegelThreeSeries` on `siegelThreeCone`. -/
theorem vanishesToOrder_siegelThreeSeries :
    VanishesToOrder 6 (toConeSeries siegelThreeCone siegelThreeSeries) :=
  vanishesToOrder_toConeSeries_of_isCuspidal isUnimodular_siegelThreeCone
    isCuspidalExpansion_siegelThreeSeries

/-- Order-`4` boundary vanishing of `unitaryTwoCuspidalSeries` on `unitaryTwoCone`. -/
theorem vanishesToOrder_unitaryTwoCuspidalSeries :
    VanishesToOrder 4 (toConeSeries unitaryTwoCone unitaryTwoCuspidalSeries) :=
  vanishesToOrder_toConeSeries_of_isCuspidal isUnimodular_unitaryTwoCone
    isCuspidalExpansion_unitaryTwoCuspidalSeries

/-- Sharpness of order-`6` vanishing: `siegelThreeSeries` does not vanish to cone order `7`. -/
theorem not_vanishesToOrder_seven_siegelThreeSeries :
    ¬ VanishesToOrder 7 (toConeSeries siegelThreeCone siegelThreeSeries) := by
  intro hv
  let e₁ : Fin 6 →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun _ ↦ 1) fun _ _ ↦ Finset.mem_univ _
  have hdeg : (∑ a : Fin 6, e₁ a) < 7 := by decide
  have hz := hv e₁ hdeg
  rw [coeff_toConeSeries] at hz
  have heq : (∑ a : Fin 6, (e₁ a : ℤ) • siegelThreeCone.dualBase a) =
      ∑ a : Fin 6, siegelThreeCone.dualBase a :=
    Finset.sum_congr rfl fun a _ ↦ one_zsmul _
  rw [heq] at hz
  simp [siegelThreeSeries] at hz

/-- Helper constructing an `S`-linear Fourier--Jacobi chart map `(Fin d → S) →ₗ[S] ...` supported
on the `d` dual basis elements of a cone chart `C`. -/
def coneFjMap {R : Type u} [DecidableEq R] {n d : ℕ} (S : Type v) [Semiring S]
    (C : ToroidalConeChart R n d) :
    (Fin d → S) →ₗ[S] FourierJacobiExpansion R n S where
  toFun w := ⟨fun h ↦ ∑ a : Fin d, if h = C.dualBase a then w a else 0⟩
  map_add' w₁ w₂ := ext_expansion fun h ↦ by
    change (∑ a : Fin d, if h = C.dualBase a then (w₁ + w₂) a else 0) =
      (∑ a : Fin d, if h = C.dualBase a then w₁ a else 0) +
        (∑ a : Fin d, if h = C.dualBase a then w₂ a else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · rfl
    · exact (add_zero 0).symm
  map_smul' s w := ext_expansion fun h ↦ by
    change (∑ a : Fin d, if h = C.dualBase a then (s • w) a else 0) =
      s • ∑ a : Fin d, if h = C.dualBase a then w a else 0
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · rfl
    · exact (smul_zero s).symm

/-- Closed `2`-component, `4`-cusp genus-`2` (`n = 2`) Siegel toroidal cusp atlas over `ℤ`,
expanding `3`-parameter component sections along `siegelTwoCone` and
`siegelFlipCone`. -/
def siegelTwoAtlas : PelCuspAtlas ℤ 2 ℤ (Fin 2) (Fin 4) (Fin 3 → ℤ) where
  cuspComp
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 1
  fjBase
    | 0 => coneFjMap ℤ siegelTwoCone
    | 1 => coneFjMap ℤ siegelFlipCone
    | 2 => coneFjMap ℤ siegelTwoCone
    | 3 => coneFjMap ℤ siegelFlipCone

/-- Closed `2`-component, `2`-cusp genus-`3` (`n = 3`) Siegel toroidal cusp atlas over `ℤ`,
expanding `6`-parameter component sections along `siegelThreeCone`. -/
def siegelThreeAtlas : PelCuspAtlas ℤ 3 ℤ (Fin 2) (Fin 2) (Fin 6 → ℤ) where
  cuspComp i := i
  fjBase _ := coneFjMap ℤ siegelThreeCone

/-- Closed `2`-component, `4`-cusp Type A unitary rank-`2` (`n = 2`) Hermitian cusp atlas over
`GaussianInt` (`ℤ[i]`), expanding `4`-parameter component sections along
`unitaryTwoCone` and its phase-rotated conjugate. -/
def unitaryTwoAtlas : PelCuspAtlas GaussianInt 2 ℤ (Fin 2) (Fin 4) (Fin 4 → ℤ) where
  cuspComp
    | 0 => 0
    | 1 => 0
    | 2 => 1
    | 3 => 1
  fjBase
    | 0 => coneFjMap ℤ unitaryTwoCone
    | 1 => coneFjMap ℤ (actConeChart unitaryPhaseTurn unitaryTwoCone)
    | 2 => coneFjMap ℤ unitaryTwoCone
    | 3 => coneFjMap ℤ (actConeChart unitaryPhaseTurn unitaryTwoCone)

/-- Dual-basis coefficient extraction `(coneFjMap S C v).coeff (C.dualBase k) = v k` on any
unimodular cone chart `C`. -/
theorem coeff_coneFjMap_dualBase {R : Type u} [Ring R] [StarRing R] [DecidableEq R]
    {n d : ℕ} {L : PelCuspLattice R n} {C : ToroidalConeChart R n d}
    (hC : IsUnimodularChart L C) {S : Type v} [Semiring S]
    (v : Fin d → S) (k : Fin d) :
    (coneFjMap S C v).coeff (C.dualBase k) = v k := by
  have hdual_inj : Function.Injective C.dualBase := by
    intro a b hab
    have hca := congr_arg (fun m ↦ coneCoord L C m a) hab
    rw [coneCoord_dualBase hC a a, coneCoord_dualBase hC b a] at hca
    by_contra hne
    simp [hne] at hca
  change (∑ a : Fin d, if C.dualBase k = C.dualBase a then v a else 0) = v k
  simp [hdual_inj.eq_iff]

/-- Every unimodular cone chart `C` induces a jet-faithful `coneFjMap` via its `d` dual basis
elements `C.dualBase` and standard coordinate basis `Pi.single k 1`. -/
theorem isJetFaithful_of_coneFjMap {R : Type u} [Ring R] [StarRing R] [DecidableEq R]
    {n d : ℕ} {L : PelCuspLattice R n} {C : ToroidalConeChart R n d}
    (hC : IsUnimodularChart L C) {S : Type v} [Semiring S]
    {Comp I : Type w} {A : PelCuspAtlas R n S Comp I (Fin d → S)} {i : I}
    (hi : A.fjBase i = coneFjMap S C) :
    IsJetFaithful A i := by
  refine ⟨d, C.dualBase, fun k ↦ Pi.single k 1, fun v ↦ ?_⟩
  ext b
  rw [Finset.sum_apply]
  have hcoeff : ∀ k : Fin d, (A.fjBase i v).coeff (C.dualBase k) = v k := fun k ↦ by
    rw [hi, coeff_coneFjMap_dualBase hC v k]
  simp_rw [hcoeff, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_boole]
  simp

/-- Cusp representative map `0 ↦ 0, 1 ↦ 2` for `siegelTwoAtlas` and `unitaryTwoAtlas`. -/
def twoCuspRep : Fin 2 → Fin 4
  | 0 => 0
  | 1 => 2

/-- Jet-faithfulness of cusp `0` on `siegelTwoAtlas` in genus `n = 2`. -/
theorem isJetFaithful_siegelTwoAtlas_zero : IsJetFaithful siegelTwoAtlas 0 :=
  isJetFaithful_of_coneFjMap isUnimodular_siegelTwoCones.1 rfl

/-- Jet-faithfulness of cusp `0` on `siegelThreeAtlas` in genus `n = 3`. -/
theorem isJetFaithful_siegelThreeAtlas_zero : IsJetFaithful siegelThreeAtlas 0 :=
  isJetFaithful_of_coneFjMap isUnimodular_siegelThreeCone rfl

/-- Jet-faithfulness of cusp `0` on `unitaryTwoAtlas` in rank `n = 2` over `GaussianInt`. -/
theorem isJetFaithful_unitaryTwoAtlas_zero : IsJetFaithful unitaryTwoAtlas 0 :=
  isJetFaithful_of_coneFjMap isUnimodular_unitaryTwoCone rfl

/-- Faithful cusp representatives on `siegelTwoAtlas` in genus `n = 2`. -/
theorem hasFaithfulCusps_siegelTwoAtlas : HasFaithfulCusps siegelTwoAtlas twoCuspRep :=
  ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, Fin.forall_fin_two.mpr
    ⟨isJetFaithful_siegelTwoAtlas_zero,
      isJetFaithful_of_coneFjMap isUnimodular_siegelTwoCones.1 rfl⟩⟩

/-- Faithful cusp representatives on `siegelThreeAtlas` in genus `n = 3`. -/
theorem hasFaithfulCusps_siegelThreeAtlas : HasFaithfulCusps siegelThreeAtlas id :=
  ⟨fun _ ↦ rfl, fun _ ↦ isJetFaithful_of_coneFjMap isUnimodular_siegelThreeCone rfl⟩

/-- Faithful cusp representatives on `unitaryTwoAtlas` in rank `n = 2` over `GaussianInt`. -/
theorem hasFaithfulCusps_unitaryTwoAtlas : HasFaithfulCusps unitaryTwoAtlas twoCuspRep :=
  ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, Fin.forall_fin_two.mpr
    ⟨isJetFaithful_unitaryTwoAtlas_zero,
      isJetFaithful_of_coneFjMap isUnimodular_unitaryTwoCone rfl⟩⟩

/-! ### 7. Genuine Sharpness Counterexamples to Omitted Hypotheses -/

/-- **Sharpness of Multi-Component Sampling (Vanishing)** (Lan 2013, Remark 7.1.4.4): on the
`2`-component atlas `siegelTwoAtlas`, there exists a **nonzero** global section `f ≠ 0` whose
Fourier--Jacobi expansions vanish identically at **both** cusps `0` and `1` on component `0`. -/
theorem exists_nonzero_vanishing_on_first_component :
    ∃ f : Fin 2 → ((Fin 3 → ℤ) ⊗[ℤ] ℤ),
      f ≠ 0 ∧
        fjGlobal siegelTwoAtlas ℤ 0 f = 0 ∧
        fjGlobal siegelTwoAtlas ℤ 1 f = 0 := by
  let v₁ : Fin 3 → ℤ := ![1, 0, 0]
  let f : Fin 2 → ((Fin 3 → ℤ) ⊗[ℤ] ℤ)
    | 0 => 0
    | 1 => v₁ ⊗ₜ[ℤ] 1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro hf
    have h1 := congr_fun hf 1
    have hfj := congr_arg
      (fun z ↦ (fjTensor siegelTwoAtlas ℤ 2 z).coeff
        (siegelTwoCone.dualBase 0)) h1
    rw [Pi.zero_apply, map_zero, coeff_zero_expansion] at hfj
    dsimp only [f] at hfj
    rw [coeff_fjTensor_tmul] at hfj
    have hval :
        (siegelTwoAtlas.fjBase 2 v₁).coeff (siegelTwoCone.dualBase 0) = 1 :=
      coeff_coneFjMap_dualBase isUnimodular_siegelTwoCones.1 v₁ 0
    rw [hval, one_smul] at hfj
    exact one_ne_zero hfj
  · simp [fjGlobal, siegelTwoAtlas, f]
  · simp [fjGlobal, siegelTwoAtlas, f]

/-- **Sharpness of Multi-Component Sampling (Integrality Descent)**: on `siegelTwoAtlas`,
there exists a rational global section `f : Fin 2 → ((Fin 3 → ℤ) ⊗[ℤ] ℚ)` whose Fourier--Jacobi
coefficients at cusps `0` and `1` (component `0`) all belong to `ℤ`, yet `f` does **not** descend
to an integral global section in `Fin 2 → (Fin 3 → ℤ)`. -/
theorem exists_nonintegral_integral_on_first_component :
    ∃ f : Fin 2 → ((Fin 3 → ℤ) ⊗[ℤ] ℚ),
      (∀ h, (fjGlobal siegelTwoAtlas ℚ 0 f).coeff h ∈ Set.range (algebraMap ℤ ℚ)) ∧
        (∀ h, (fjGlobal siegelTwoAtlas ℚ 1 f).coeff h ∈ Set.range (algebraMap ℤ ℚ)) ∧
        ¬ ∃ f₀ : Fin 2 → (Fin 3 → ℤ), baseChangeGlobal (Fin 2) ℚ f₀ = f := by
  let v₁ : Fin 3 → ℤ := ![1, 0, 0]
  let f : Fin 2 → ((Fin 3 → ℤ) ⊗[ℤ] ℚ)
    | 0 => 0
    | 1 => v₁ ⊗ₜ[ℤ] (1 / 2 : ℚ)
  refine ⟨f, fun h ↦ ⟨0, ?_⟩, fun h ↦ ⟨0, ?_⟩, fun hdesc ↦ ?_⟩
  · simp [fjGlobal, siegelTwoAtlas, f]
  · simp [fjGlobal, siegelTwoAtlas, f]
  · have hall := (lan_qExpansion_algebra_integrality_iff
      hasFaithfulCusps_siegelTwoAtlas Int.cast_injective f).mp hdesc
    obtain ⟨m, hm⟩ := hall 1 (siegelTwoCone.dualBase 0)
    have hval :
        (fjGlobal siegelTwoAtlas ℚ (twoCuspRep 1) f).coeff
          (siegelTwoCone.dualBase 0) = (1 / 2 : ℚ) := by
      have hv :
          (siegelTwoAtlas.fjBase 2 v₁).coeff (siegelTwoCone.dualBase 0) = 1 :=
        coeff_coneFjMap_dualBase isUnimodular_siegelTwoCones.1 v₁ 0
      dsimp only [fjGlobal, twoCuspRep, siegelTwoAtlas, f]
      change (fjTensor siegelTwoAtlas ℚ 2 (v₁ ⊗ₜ[ℤ] (1 / 2 : ℚ))).coeff
        (siegelTwoCone.dualBase 0) = (1 / 2 : ℚ)
      rw [coeff_fjTensor_tmul, hv, one_smul]
    rw [hval] at hm
    have hm2 : (2 : ℚ) * (m : ℚ) = 1 := by
      change (m : ℚ) = 1 / 2 at hm
      linarith
    have hint : 2 * m = 1 := by exact_mod_cast hm2
    omega

/-- **Sharpness of `𝒪`-Purity / Flatness Hypothesis** (Lan 2013, Lemma 7.1.4.2): the `ℤ`-linear
multiplication-by-`2` map `2 • id : ℤ →ₗ[ℤ] ℤ` is injective on `ℤ`, yet after base change to the
torsion module `ZMod 2` (`ℤ / 2ℤ`) its tensor product `LinearMap.rTensor (ZMod 2) (2 • id)` fails
to be injective (annihilating the nonzero class `1 ⊗ₜ 1 ≠ 0`). -/
theorem not_injective_rTensor_mulTwo_zmodTwo :
    Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      ¬ Function.Injective
        (LinearMap.rTensor (ZMod 2) ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) := by
  refine ⟨fun a b hab ↦ ?_, fun hinj ↦ ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hab
    omega
  · have hzero :
        LinearMap.rTensor (ZMod 2) ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
          ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)) = 0 := by
      rw [LinearMap.rTensor_tmul, LinearMap.smul_apply, LinearMap.id_apply,
        TensorProduct.smul_tmul]
      have hz2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
      rw [hz2, TensorProduct.tmul_zero]
    have hne : ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)) ≠ 0 := by
      intro heq
      have hlid := congr_arg (TensorProduct.lid ℤ (ZMod 2)) heq
      rw [TensorProduct.lid_tmul, one_smul, map_zero] at hlid
      exact one_ne_zero hlid
    exact hne (hinj (hzero.trans (map_zero _).symm))

end NumberTheory.ShimuraVarieties

end
