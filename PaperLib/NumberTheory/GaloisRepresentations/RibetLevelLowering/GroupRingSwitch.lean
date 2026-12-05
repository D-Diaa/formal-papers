module

public import
  PaperLib.NumberTheory.GaloisRepresentations.RibetLevelLowering.SylowAugmentationIdeal
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Character Coinvariants, Free `R[Δ]`-Module Hecke Switch, and Oldform Vanishing

Building on `SylowAugmentationIdeal`, this module develops the module-theoretic and
Hecke-operator character-switch congruence engine over modular group algebras `MonoidAlgebra R Δ`
(`R[Δ]`) of `ℓ`-groups `Δ`, following F. Diamond and R. Taylor (*Invent. Math.* **115**, 1994,
§2 Lemma 1 and §3 Theorem 3) and K. A. Ribet (*Invent. Math.* **100**, 1990).

1. **General `R[Δ]`-Module Character Switch (`modCharCoinvariantsEquiv`)**:
   For any `MonoidAlgebra R Δ`-module `M` (before assuming freeness), the integral `χ`-coinvariant
   quotient `charCoinvariants χ M` and its mod-`𝔪` reduction `modCharCoinvariants 𝔪 χ M` carry
   canonical `R`-linear descents `heckeCoinvariantsMap` and `modHeckeCoinvariantsMap` of every
   `R[Δ]`-linear Hecke operator `T : M →ₗ[MonoidAlgebra R Δ] M`. When `IsPGroup ℓ Δ` and `R ⧸ 𝔪`
   is reduced of prime characteristic `ℓ`, the ideal equality `modAugIdeal 𝔪 χ₁ = modAugIdeal 𝔪 χ₂`
   yields a canonical Hecke-equivariant `R`-linear isomorphism
   `modCharCoinvariantsEquiv : modCharCoinvariants 𝔪 χ₁ M ≃ₗ[R] modCharCoinvariants 𝔪 χ₂ M`.
2. **Free `R[Δ]`-Modules and Matrix Hecke Congruence (`charCoinvariantsFreeEquiv`,
   `charMatrix_mod_eq`, `exists_eigenvector_iff_switch`)**:
   On `FreeGroupRingModule R Δ n := Fin n → MonoidAlgebra R Δ`, coordinatewise `twistedAug χ`
   induces an `R`-linear isomorphism `charCoinvariantsFreeEquiv χ n : charCoinvariants χ M ≃ₗ[R]
   (Fin n → R)` of constant rank `n` for every `χ`. When `Δ` is an abelian `ℓ`-group, every
   `R[Δ]`-linear Hecke operator `T` descends multiplicatively at `χ` to the `n × n` matrix
   `charMatrix χ T` over `R`, whose mod-`𝔪` reductions `modCharMatrix 𝔪 χ₁ T` and
   `modCharMatrix 𝔪 χ₂ T` are entrywise equal (sharing identical mod-`𝔪` traces, determinants, and
   simultaneous eigenvector systems between any character `χ` and the trivial character `1`).
3. **Killing Trivial-Action `p`-Old Subspaces (`coinvariants_eq_zero_of_trivial_action`)**:
   On any module `N` where `Δ` acts trivially (`IsTrivialGroupAction`), a nontrivial character
   `χ ≠ 1` annihilates `χ`-eigenforms over any integral domain and kills `charCoinvariants χ N`
   identically whenever `(χ g₀ : R) - 1` is a unit (in particular over any field `K = Frac(R)`).
4. **Concrete Producers and Sharpness Counterexamples**:
   Explicit `0`-axiom witnesses at `(p = 7, ℓ = 3, R = ZMod 9, Δ = C₃)` and `(ℓ = 2, R = ℤ, Δ = C₂)`
   exhibit distinct integral Hecke traces becoming congruent mod `𝔪` with shared simultaneous
   eigenvectors, while `TrivialGroupModule` demonstrates both failure of mod-`𝔪` coinvariant
   switching when `ℓ ∤ |Δ|` (`ℓ = 3, |Δ| = 2`) and failure of characteristic-`0` eigenform lifting
   when `M` is not free over `R[Δ]`.

## Main declarations

* `charCoinvariants`, `modCharCoinvariants`, `charCoinvariantsMk`, `modCharCoinvariantsMk`,
  `heckeCoinvariantsMap`, `modHeckeCoinvariantsMap`, `modCharCoinvariantsEquiv`,
  `modCharCoinvariantsEquiv_comm_hecke`, `IsModCoinvariantEigenvector`,
  `exists_coinvariant_eigenvector_iff_switch`: general-module coinvariants and Hecke-equivariant
  mod-`𝔪` character switch.
* `FreeGroupRingModule`, `charCoinvariantsFreeEquiv`, `modCharCoinvariantsFreeEquiv`,
  `charMatrix`, `modCharMatrix`, `charMatrix_comp`, `charMatrix_mod_eq`,
  `trace_charMatrix_mod_eq`, `det_charMatrix_mod_eq`, `IsModHeckeEigenvector`,
  `exists_eigenvector_iff_switch`: Diamond–Taylor free `R[Δ]`-module rank invariance, matrix
  multiplicativity, entrywise mod-`𝔪` congruence, and simultaneous eigenvalue switch.
* `IsTrivialGroupAction`, `TrivialGroupModule`, `eq_zero_of_trivial_action_of_char_ne_one`,
  `coinvariants_eq_zero_of_trivial_action`, `subsingleton_coinvariants_of_trivial_action_field`:
  annihilation of trivial-action `p`-old modules by nontrivial characters.
* `p7Ell3HeckeOp`, `trace_p7Ell3HeckeOp_ne_and_mod_eq`, `isModHeckeEigenvector_p7Ell3HeckeOp`,
  `intSignHeckeOp`, `isModHeckeEigenvector_intSignHeckeOp`,
  `subsingleton_modCharCoinvariants_intSignChar_span_three`,
  `nontrivial_modCharCoinvariants_trivial_span_three`,
  `nontrivial_mod_two_and_subsingleton_rat_sign_coinvariants`: concrete Hecke producers and
  sharpness counterexamples.

## Source correspondence

* Companion TeX file:
  `GroupRingSwitch.tex` (`\label{subsec:rll-group-ring-switch}`)
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.GroupRingSwitch

open NumberTheory.GaloisRepresentations.SylowAugmentationIdeal

/-! ### Part I: Character coinvariant modules and canonical mod-`𝔪` switch isomorphism -/

section CoinvariantsAndSwitch

variable {R Δ : Type*} [CommRing R] [Group Δ]

/-- Integral `χ`-coinvariant quotient module `M ⧸ (ker (twistedAug χ) • ⊤)` of a
`MonoidAlgebra R Δ`-module `M`. -/
abbrev charCoinvariants (χ : Δ →* Rˣ) (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra R Δ) M] : Type _ :=
  M ⧸ (RingHom.ker (twistedAug χ).toRingHom • (⊤ : Submodule (MonoidAlgebra R Δ) M))

/-- Mod-`𝔪` `χ`-coinvariant quotient module `M ⧸ (modAugIdeal 𝔪 χ • ⊤)` of a
`MonoidAlgebra R Δ`-module `M`. -/
abbrev modCharCoinvariants (𝔪 : Ideal R) (χ : Δ →* Rˣ) (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra R Δ) M] : Type _ :=
  M ⧸ (modAugIdeal 𝔪 χ • (⊤ : Submodule (MonoidAlgebra R Δ) M))

section GeneralModule

variable {M : Type*} [AddCommGroup M] [Module R M] [Module (MonoidAlgebra R Δ) M]
  [IsScalarTower R (MonoidAlgebra R Δ) M]

/-- Canonical surjective `R`-linear projection `M →ₗ[R] charCoinvariants χ M`. -/
noncomputable def charCoinvariantsMk (χ : Δ →* Rˣ) : M →ₗ[R] charCoinvariants χ M :=
  ((RingHom.ker (twistedAug χ).toRingHom •
    (⊤ : Submodule (MonoidAlgebra R Δ) M)).mkQ).restrictScalars R

/-- Canonical surjective `R`-linear projection `M →ₗ[R] modCharCoinvariants 𝔪 χ M`. -/
noncomputable def modCharCoinvariantsMk (𝔪 : Ideal R) (χ : Δ →* Rˣ) :
    M →ₗ[R] modCharCoinvariants 𝔪 χ M :=
  ((modAugIdeal 𝔪 χ • (⊤ : Submodule (MonoidAlgebra R Δ) M)).mkQ).restrictScalars R

/-- Surjectivity of `charCoinvariantsMk χ`. -/
theorem charCoinvariantsMk_surjective (χ : Δ →* Rˣ) :
    Function.Surjective (charCoinvariantsMk (M := M) χ) :=
  Submodule.Quotient.mk_surjective _

/-- Surjectivity of `modCharCoinvariantsMk 𝔪 χ`. -/
theorem modCharCoinvariantsMk_surjective (𝔪 : Ideal R) (χ : Δ →* Rˣ) :
    Function.Surjective (modCharCoinvariantsMk (M := M) 𝔪 χ) :=
  Submodule.Quotient.mk_surjective _

/-- Kernel characterization of `charCoinvariantsMk χ`. -/
theorem charCoinvariantsMk_eq_zero_iff (χ : Δ →* Rˣ) (m : M) :
    charCoinvariantsMk χ m = 0 ↔
      m ∈ RingHom.ker (twistedAug χ).toRingHom • (⊤ : Submodule (MonoidAlgebra R Δ) M) :=
  Submodule.Quotient.mk_eq_zero _

/-- Kernel characterization of `modCharCoinvariantsMk 𝔪 χ`. -/
theorem modCharCoinvariantsMk_eq_zero_iff (𝔪 : Ideal R) (χ : Δ →* Rˣ) (m : M) :
    modCharCoinvariantsMk 𝔪 χ m = 0 ↔
      m ∈ modAugIdeal 𝔪 χ • (⊤ : Submodule (MonoidAlgebra R Δ) M) :=
  Submodule.Quotient.mk_eq_zero _

/-- In `charCoinvariants χ M`, every group element `g : Δ` acts via scalar multiplication by
`χ g : R`. -/
theorem charCoinvariantsMk_single_smul (χ : Δ →* Rˣ) (g : Δ) (m : M) :
    charCoinvariantsMk χ (MonoidAlgebra.single g (1 : R) • m) =
      (χ g : R) • charCoinvariantsMk χ m := by
  have hgen : augGenerator χ g ∈ RingHom.ker (twistedAug χ).toRingHom :=
    augGenerator_mem_ker_twistedAug χ g
  have hmem :
      augGenerator χ g • m ∈
        RingHom.ker (twistedAug χ).toRingHom • (⊤ : Submodule (MonoidAlgebra R Δ) M) :=
    Submodule.smul_mem_smul hgen trivial
  have hzero : charCoinvariantsMk χ (augGenerator χ g • m) = 0 :=
    (charCoinvariantsMk_eq_zero_iff χ _).mpr hmem
  have hscalar : MonoidAlgebra.single (1 : Δ) (χ g : R) • m = (χ g : R) • m := by
    have halg :
        MonoidAlgebra.single (1 : Δ) (χ g : R) = algebraMap R (MonoidAlgebra R Δ) (χ g : R) :=
      rfl
    rw [halg, algebraMap_smul]
  rw [augGenerator_def, sub_smul, hscalar, map_sub, LinearMap.map_smul, sub_eq_zero] at hzero
  exact hzero

/-- Canonical surjective mod-`𝔪` reduction map
`charCoinvariants χ M →ₗ[R] modCharCoinvariants 𝔪 χ M`. -/
noncomputable def charCoinvariantsToMod (𝔪 : Ideal R) (χ : Δ →* Rˣ) :
    charCoinvariants χ M →ₗ[R] modCharCoinvariants 𝔪 χ M :=
  (Submodule.mapQ
    (RingHom.ker (twistedAug χ).toRingHom • (⊤ : Submodule (MonoidAlgebra R Δ) M))
    (modAugIdeal 𝔪 χ • (⊤ : Submodule (MonoidAlgebra R Δ) M))
    LinearMap.id
    (by
      rw [Submodule.comap_id]
      exact Submodule.smul_mono_left (ker_twistedAug_le_modAugIdeal 𝔪 χ))).restrictScalars R

/-- `charCoinvariantsToMod` commutes with quotient projections from `M`. -/
@[simp]
theorem charCoinvariantsToMod_mk (𝔪 : Ideal R) (χ : Δ →* Rˣ) (m : M) :
    charCoinvariantsToMod 𝔪 χ (charCoinvariantsMk χ m) = modCharCoinvariantsMk 𝔪 χ m :=
  rfl

/-- Surjectivity of `charCoinvariantsToMod 𝔪 χ`. -/
theorem charCoinvariantsToMod_surjective (𝔪 : Ideal R) (χ : Δ →* Rˣ) :
    Function.Surjective (charCoinvariantsToMod (M := M) 𝔪 χ) := by
  intro q
  rcases modCharCoinvariantsMk_surjective 𝔪 χ q with ⟨m, rfl⟩
  exact ⟨charCoinvariantsMk χ m, charCoinvariantsToMod_mk 𝔪 χ m⟩

/-- Descent of a `MonoidAlgebra R Δ`-linear Hecke endomorphism `T : M →ₗ[MonoidAlgebra R Δ] M` to
an `R`-linear endomorphism of `charCoinvariants χ M`. -/
noncomputable def heckeCoinvariantsMap (χ : Δ →* Rˣ)
    (T : M →ₗ[MonoidAlgebra R Δ] M) :
    charCoinvariants χ M →ₗ[R] charCoinvariants χ M :=
  (Submodule.mapQ
    (RingHom.ker (twistedAug χ).toRingHom • (⊤ : Submodule (MonoidAlgebra R Δ) M))
    (RingHom.ker (twistedAug χ).toRingHom • (⊤ : Submodule (MonoidAlgebra R Δ) M))
    T
    (by
      intro m hm
      rw [Submodule.mem_comap]
      refine Submodule.smul_induction_on hm ?_ ?_
      · intro a ha x _
        rw [map_smul]
        exact Submodule.smul_mem_smul ha trivial
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy)).restrictScalars R

/-- Evaluation of `heckeCoinvariantsMap χ T` on `charCoinvariantsMk χ m`. -/
@[simp]
theorem heckeCoinvariantsMap_mk (χ : Δ →* Rˣ)
    (T : M →ₗ[MonoidAlgebra R Δ] M) (m : M) :
    heckeCoinvariantsMap χ T (charCoinvariantsMk χ m) = charCoinvariantsMk χ (T m) :=
  rfl

/-- Functoriality of `heckeCoinvariantsMap` on the identity map. -/
@[simp]
theorem heckeCoinvariantsMap_id (χ : Δ →* Rˣ) :
    heckeCoinvariantsMap χ (LinearMap.id : M →ₗ[MonoidAlgebra R Δ] M) = LinearMap.id := by
  refine LinearMap.ext fun q => ?_
  rcases charCoinvariantsMk_surjective χ q with ⟨m, rfl⟩
  rfl

/-- Functoriality of `heckeCoinvariantsMap` under composition of Hecke operators. -/
theorem heckeCoinvariantsMap_comp (χ : Δ →* Rˣ)
    (T₁ T₂ : M →ₗ[MonoidAlgebra R Δ] M) :
    heckeCoinvariantsMap χ (T₁ ∘ₗ T₂) =
      heckeCoinvariantsMap χ T₁ ∘ₗ heckeCoinvariantsMap χ T₂ := by
  refine LinearMap.ext fun q => ?_
  rcases charCoinvariantsMk_surjective χ q with ⟨m, rfl⟩
  rfl

/-- Descent of a `MonoidAlgebra R Δ`-linear Hecke endomorphism `T : M →ₗ[MonoidAlgebra R Δ] M` to
an `R`-linear endomorphism of `modCharCoinvariants 𝔪 χ M`. -/
noncomputable def modHeckeCoinvariantsMap (𝔪 : Ideal R) (χ : Δ →* Rˣ)
    (T : M →ₗ[MonoidAlgebra R Δ] M) :
    modCharCoinvariants 𝔪 χ M →ₗ[R] modCharCoinvariants 𝔪 χ M :=
  (Submodule.mapQ
    (modAugIdeal 𝔪 χ • (⊤ : Submodule (MonoidAlgebra R Δ) M))
    (modAugIdeal 𝔪 χ • (⊤ : Submodule (MonoidAlgebra R Δ) M))
    T
    (by
      intro m hm
      rw [Submodule.mem_comap]
      refine Submodule.smul_induction_on hm ?_ ?_
      · intro a ha x _
        rw [map_smul]
        exact Submodule.smul_mem_smul ha trivial
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy)).restrictScalars R

/-- Evaluation of `modHeckeCoinvariantsMap 𝔪 χ T` on `modCharCoinvariantsMk 𝔪 χ m`. -/
@[simp]
theorem modHeckeCoinvariantsMap_mk (𝔪 : Ideal R) (χ : Δ →* Rˣ)
    (T : M →ₗ[MonoidAlgebra R Δ] M) (m : M) :
    modHeckeCoinvariantsMap 𝔪 χ T (modCharCoinvariantsMk 𝔪 χ m) =
      modCharCoinvariantsMk 𝔪 χ (T m) :=
  rfl

/-- Compatibility of integral and mod-`𝔪` Hecke descent along `charCoinvariantsToMod`. -/
theorem charCoinvariantsToMod_comp_hecke (𝔪 : Ideal R) (χ : Δ →* Rˣ)
    (T : M →ₗ[MonoidAlgebra R Δ] M) :
    charCoinvariantsToMod 𝔪 χ ∘ₗ heckeCoinvariantsMap χ T =
      modHeckeCoinvariantsMap 𝔪 χ T ∘ₗ charCoinvariantsToMod 𝔪 χ := by
  refine LinearMap.ext fun q => ?_
  rcases charCoinvariantsMk_surjective χ q with ⟨m, rfl⟩
  rfl

/-- **Theorem 1 (Canonical Mod-`𝔪` Character-Switch Isomorphism)**: for ANY
`MonoidAlgebra R Δ`-module `M`, whenever `Δ` is an `ℓ`-group and `R ⧸ 𝔪` is reduced of prime
characteristic `ℓ`, the equality `modAugIdeal 𝔪 χ₁ = modAugIdeal 𝔪 χ₂` induces a canonical
`R`-linear isomorphism between `modCharCoinvariants 𝔪 χ₁ M` and `modCharCoinvariants 𝔪 χ₂ M`. -/
noncomputable def modCharCoinvariantsEquiv (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ) (χ₁ χ₂ : Δ →* Rˣ) :
    modCharCoinvariants 𝔪 χ₁ M ≃ₗ[R] modCharCoinvariants 𝔪 χ₂ M :=
  (Submodule.quotEquivOfEq
    (modAugIdeal 𝔪 χ₁ • (⊤ : Submodule (MonoidAlgebra R Δ) M))
    (modAugIdeal 𝔪 χ₂ • (⊤ : Submodule (MonoidAlgebra R Δ) M))
    (by rw [modAugIdeal_eq_of_isPGroup 𝔪 hΔ χ₁ χ₂])).restrictScalars R

/-- `modCharCoinvariantsEquiv` carries `modCharCoinvariantsMk 𝔪 χ₁ m` directly to
`modCharCoinvariantsMk 𝔪 χ₂ m`. -/
@[simp]
theorem modCharCoinvariantsEquiv_mk (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ)
    (χ₁ χ₂ : Δ →* Rˣ) (m : M) :
    modCharCoinvariantsEquiv 𝔪 hΔ χ₁ χ₂ (modCharCoinvariantsMk 𝔪 χ₁ m) =
      modCharCoinvariantsMk 𝔪 χ₂ m :=
  rfl

/-- Symmetry of `modCharCoinvariantsEquiv` reverses `(χ₁, χ₂)` to `(χ₂, χ₁)`. -/
@[scoped simp]
theorem modCharCoinvariantsEquiv_symm (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ) (χ₁ χ₂ : Δ →* Rˣ) :
    (modCharCoinvariantsEquiv (M := M) 𝔪 hΔ χ₁ χ₂).symm =
      modCharCoinvariantsEquiv 𝔪 hΔ χ₂ χ₁ := by
  refine LinearEquiv.ext fun q => ?_
  rcases modCharCoinvariantsMk_surjective 𝔪 χ₂ q with ⟨m, rfl⟩
  rfl

/-- Transitivity coherence of `modCharCoinvariantsEquiv` across three characters `χ₁, χ₂, χ₃`. -/
theorem modCharCoinvariantsEquiv_trans (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ)
    (χ₁ χ₂ χ₃ : Δ →* Rˣ) :
    (modCharCoinvariantsEquiv (M := M) 𝔪 hΔ χ₁ χ₂).trans
      (modCharCoinvariantsEquiv 𝔪 hΔ χ₂ χ₃) =
      modCharCoinvariantsEquiv 𝔪 hΔ χ₁ χ₃ := by
  refine LinearEquiv.ext fun q => ?_
  rcases modCharCoinvariantsMk_surjective 𝔪 χ₁ q with ⟨m, rfl⟩
  rfl

/-- **Hecke Equivariance of `modCharCoinvariantsEquiv`**: for every `MonoidAlgebra R Δ`-linear
operator `T : M →ₗ[MonoidAlgebra R Δ] M`, `modCharCoinvariantsEquiv` intertwines
`modHeckeCoinvariantsMap 𝔪 χ₁ T` and `modHeckeCoinvariantsMap 𝔪 χ₂ T`. -/
theorem modCharCoinvariantsEquiv_comm_hecke (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ)
    (χ₁ χ₂ : Δ →* Rˣ) (T : M →ₗ[MonoidAlgebra R Δ] M) :
    (modCharCoinvariantsEquiv (M := M) 𝔪 hΔ χ₁ χ₂).toLinearMap ∘ₗ
        modHeckeCoinvariantsMap 𝔪 χ₁ T =
      modHeckeCoinvariantsMap 𝔪 χ₂ T ∘ₗ
        (modCharCoinvariantsEquiv (M := M) 𝔪 hΔ χ₁ χ₂).toLinearMap := by
  refine LinearMap.ext fun q => ?_
  rcases modCharCoinvariantsMk_surjective 𝔪 χ₁ q with ⟨m, rfl⟩
  rfl

/-- Pointwise form of `modCharCoinvariantsEquiv_comm_hecke`. -/
theorem modCharCoinvariantsEquiv_hecke_apply (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ)
    (χ₁ χ₂ : Δ →* Rˣ) (T : M →ₗ[MonoidAlgebra R Δ] M)
    (q : modCharCoinvariants 𝔪 χ₁ M) :
    modCharCoinvariantsEquiv 𝔪 hΔ χ₁ χ₂ (modHeckeCoinvariantsMap 𝔪 χ₁ T q) =
      modHeckeCoinvariantsMap 𝔪 χ₂ T (modCharCoinvariantsEquiv 𝔪 hΔ χ₁ χ₂ q) :=
  LinearMap.congr_fun (modCharCoinvariantsEquiv_comm_hecke 𝔪 hΔ χ₁ χ₂ T) q

/-- Simultaneous eigenvector predicate directly on `modCharCoinvariants 𝔪 χ M` for an `S`-indexed
family of `R[Δ]`-linear operators `T` and scalar eigenvalue family `a : S → R`. -/
def IsModCoinvariantEigenvector (𝔪 : Ideal R) (χ : Δ →* Rˣ) {S : Type*}
    (T : S → (M →ₗ[MonoidAlgebra R Δ] M)) (a : S → R)
    (q : modCharCoinvariants 𝔪 χ M) : Prop :=
  q ≠ 0 ∧ ∀ s : S, modHeckeCoinvariantsMap 𝔪 χ (T s) q = a s • q

/-- Unfolding characterization of `IsModCoinvariantEigenvector`. -/
@[simp]
theorem isModCoinvariantEigenvector_iff (𝔪 : Ideal R) (χ : Δ →* Rˣ) {S : Type*}
    (T : S → (M →ₗ[MonoidAlgebra R Δ] M)) (a : S → R)
    (q : modCharCoinvariants 𝔪 χ M) :
    IsModCoinvariantEigenvector 𝔪 χ T a q ↔
      q ≠ 0 ∧ ∀ s : S, modHeckeCoinvariantsMap 𝔪 χ (T s) q = a s • q :=
  Iff.rfl

/-- General-module simultaneous mod-`𝔪` Hecke eigenvector switch across characters `χ₁` and `χ₂`. -/
theorem exists_coinvariant_eigenvector_iff_switch (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ)
    (χ₁ χ₂ : Δ →* Rˣ) {S : Type*} (T : S → (M →ₗ[MonoidAlgebra R Δ] M)) (a : S → R) :
    (∃ q : modCharCoinvariants 𝔪 χ₁ M, IsModCoinvariantEigenvector 𝔪 χ₁ T a q) ↔
      (∃ q : modCharCoinvariants 𝔪 χ₂ M, IsModCoinvariantEigenvector 𝔪 χ₂ T a q) := by
  let e := modCharCoinvariantsEquiv (M := M) 𝔪 hΔ χ₁ χ₂
  constructor
  · rintro ⟨q, hne, heig⟩
    refine ⟨e q, ?_, ?_⟩
    · intro hzero
      exact hne (e.injective (hzero.trans e.map_zero.symm))
    · intro s
      rw [← modCharCoinvariantsEquiv_hecke_apply 𝔪 hΔ χ₁ χ₂ (T s) q, heig s, map_smul]
  · rintro ⟨q, hne, heig⟩
    refine ⟨e.symm q, ?_, ?_⟩
    · intro hzero
      exact hne (e.symm.injective (hzero.trans e.symm.map_zero.symm))
    · intro s
      rw [modCharCoinvariantsEquiv_symm, ← modCharCoinvariantsEquiv_hecke_apply 𝔪 hΔ χ₂ χ₁ (T s) q,
        heig s, map_smul]

end GeneralModule

end CoinvariantsAndSwitch

/-! ### Part II: Free `R[Δ]`-modules, matrix Hecke descent, and eigenvalue switch -/

section FreeGroupRingModules

/-- Rank-`n` free module `Fin n → MonoidAlgebra R Δ` over `MonoidAlgebra R Δ`. -/
abbrev FreeGroupRingModule (R Δ : Type*) [CommRing R] (n : ℕ) : Type _ :=
  Fin n → MonoidAlgebra R Δ

section FreeCoinvariantEquiv

variable {R Δ : Type*} [CommRing R] [Group Δ]

/-- For any ring homomorphism `f : A →+* B`, an element `v : Fin n → A` belongs to
`(RingHom.ker f) • ⊤` if and only if `f (v i) = 0` for every coordinate `i : Fin n`. -/
theorem mem_ker_smul_top_pi_iff {A B : Type*} [Ring A] [Ring B] {n : ℕ}
    (f : A →+* B) (v : Fin n → A) :
    v ∈ RingHom.ker f • (⊤ : Submodule A (Fin n → A)) ↔ ∀ i : Fin n, f (v i) = 0 := by
  constructor
  · intro hv
    refine Submodule.smul_induction_on hv ?_ ?_
    · intro a ha w _ i
      rw [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.mem_ker.mp ha, zero_mul]
    · intro x y hx hy i
      rw [Pi.add_apply, map_add, hx i, hy i, add_zero]
  · intro hv
    have hsum : v = ∑ i : Fin n, v i • Pi.single i (1 : A) := by
      ext j
      rw [Finset.sum_apply, Fintype.sum_eq_single j]
      · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro i hij
        rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_eq_mul, mul_zero]
    rw [hsum]
    refine Submodule.sum_mem _ ?_
    intro i _
    exact Submodule.smul_mem_smul (hv i) trivial

/-- Coordinatewise `χ`-twisted augmentation `R`-linear map
`FreeGroupRingModule R Δ n →ₗ[R] (Fin n → R)`. -/
noncomputable def piTwistedAug (χ : Δ →* Rˣ) (n : ℕ) :
    FreeGroupRingModule R Δ n →ₗ[R] (Fin n → R) where
  toFun v i := twistedAug χ (v i)
  map_add' x y := by
    ext i
    exact map_add (twistedAug χ) (x i) (y i)
  map_smul' r x := by
    ext i
    exact map_smul (twistedAug χ) r (x i)

/-- Coordinate evaluation of `piTwistedAug χ n`. -/
@[simp]
theorem piTwistedAug_apply (χ : Δ →* Rˣ) (n : ℕ)
    (v : FreeGroupRingModule R Δ n) (i : Fin n) :
    piTwistedAug χ n v i = twistedAug χ (v i) :=
  rfl

/-- Coordinatewise mod-`𝔪` `χ`-twisted augmentation `R`-linear map
`FreeGroupRingModule R Δ n →ₗ[R] (Fin n → R ⧸ 𝔪)`. -/
noncomputable def piModTwistedAug (𝔪 : Ideal R) (χ : Δ →* Rˣ) (n : ℕ) :
    FreeGroupRingModule R Δ n →ₗ[R] (Fin n → R ⧸ 𝔪) where
  toFun v i := Ideal.Quotient.mk 𝔪 (twistedAug χ (v i))
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, map_add]
  map_smul' r x := by
    ext i
    change modTwistedAug 𝔪 χ (r • x i) = r • modTwistedAug 𝔪 χ (x i)
    exact map_smul (modTwistedAug 𝔪 χ) r (x i)

/-- Coordinate evaluation of `piModTwistedAug 𝔪 χ n`. -/
@[simp]
theorem piModTwistedAug_apply (𝔪 : Ideal R) (χ : Δ →* Rˣ) (n : ℕ)
    (v : FreeGroupRingModule R Δ n) (i : Fin n) :
    piModTwistedAug 𝔪 χ n v i = Ideal.Quotient.mk 𝔪 (twistedAug χ (v i)) :=
  rfl

/-- **Theorem 2a (Diamond–Taylor Integral Free Coinvariant Isomorphism)**: for every character
`χ : Δ →* Rˣ`, coordinatewise `twistedAug χ` induces an explicit `R`-linear isomorphism
`charCoinvariants χ (Fin n → MonoidAlgebra R Δ) ≃ₗ[R] (Fin n → R)` of constant rank `n`. -/
noncomputable def charCoinvariantsFreeEquiv (χ : Δ →* Rˣ) (n : ℕ) :
    charCoinvariants χ (FreeGroupRingModule R Δ n) ≃ₗ[R] (Fin n → R) where
  toLinearMap :=
    Submodule.liftQ
      ((RingHom.ker (twistedAug χ).toRingHom •
        (⊤ : Submodule (MonoidAlgebra R Δ) (FreeGroupRingModule R Δ n))).restrictScalars R)
      (piTwistedAug χ n)
      (by
        intro v hv
        have hker :
            v ∈ RingHom.ker (twistedAug χ).toRingHom •
              (⊤ : Submodule (MonoidAlgebra R Δ) (FreeGroupRingModule R Δ n)) := hv
        rw [mem_ker_smul_top_pi_iff] at hker
        ext i
        exact hker i)
  invFun u := charCoinvariantsMk χ (fun i => MonoidAlgebra.single (1 : Δ) (u i))
  left_inv q := by
    rcases charCoinvariantsMk_surjective χ q with ⟨v, rfl⟩
    apply (Submodule.Quotient.eq _).mpr
    rw [mem_ker_smul_top_pi_iff]
    intro i
    change twistedAug χ (MonoidAlgebra.single 1 (twistedAug χ (v i)) - v i) = 0
    rw [map_sub, twistedAug_single_one, sub_self]
  right_inv u := by
    ext i
    exact twistedAug_single_one χ (u i)

/-- Evaluation of `charCoinvariantsFreeEquiv χ n` on `charCoinvariantsMk χ v`. -/
@[simp]
theorem charCoinvariantsFreeEquiv_mk (χ : Δ →* Rˣ) (n : ℕ)
    (v : FreeGroupRingModule R Δ n) :
    charCoinvariantsFreeEquiv χ n (charCoinvariantsMk χ v) = fun i => twistedAug χ (v i) :=
  rfl

/-- Evaluation of `(charCoinvariantsFreeEquiv χ n).symm` on `u : Fin n → R`. -/
@[scoped simp]
theorem charCoinvariantsFreeEquiv_symm_apply (χ : Δ →* Rˣ) (n : ℕ) (u : Fin n → R) :
    (charCoinvariantsFreeEquiv χ n).symm u =
      charCoinvariantsMk χ (fun i => MonoidAlgebra.single (1 : Δ) (u i)) :=
  rfl

/-- **Mod-`𝔪` Free Coinvariant Isomorphism**: coordinatewise mod-`𝔪` augmentation induces an
`R`-linear isomorphism
`modCharCoinvariants 𝔪 χ (Fin n → MonoidAlgebra R Δ) ≃ₗ[R] (Fin n → R ⧸ 𝔪)`. -/
noncomputable def modCharCoinvariantsFreeEquiv (𝔪 : Ideal R) (χ : Δ →* Rˣ) (n : ℕ) :
    modCharCoinvariants 𝔪 χ (FreeGroupRingModule R Δ n) ≃ₗ[R] (Fin n → R ⧸ 𝔪) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ
      ((modAugIdeal 𝔪 χ •
        (⊤ : Submodule (MonoidAlgebra R Δ) (FreeGroupRingModule R Δ n))).restrictScalars R)
      (piModTwistedAug 𝔪 χ n)
      (by
        intro v hv
        have hker :
            v ∈ RingHom.ker ((Ideal.Quotient.mk 𝔪).comp (twistedAug χ).toRingHom) •
              (⊤ : Submodule (MonoidAlgebra R Δ) (FreeGroupRingModule R Δ n)) := hv
        rw [mem_ker_smul_top_pi_iff] at hker
        ext i
        exact hker i))
    ⟨by
      intro q₁ q₂ hq
      rcases modCharCoinvariantsMk_surjective 𝔪 χ q₁ with ⟨v₁, rfl⟩
      rcases modCharCoinvariantsMk_surjective 𝔪 χ q₂ with ⟨v₂, rfl⟩
      apply (Submodule.Quotient.eq _).mpr
      change v₁ - v₂ ∈ RingHom.ker ((Ideal.Quotient.mk 𝔪).comp (twistedAug χ).toRingHom) •
        (⊤ : Submodule (MonoidAlgebra R Δ) (FreeGroupRingModule R Δ n))
      rw [mem_ker_smul_top_pi_iff]
      intro i
      simp only [Pi.sub_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, sub_eq_zero]
      exact congr_fun hq i,
    by
      intro u
      refine ⟨modCharCoinvariantsMk 𝔪 χ
        (fun i => MonoidAlgebra.single (1 : Δ) (Quotient.out (u i))), ?_⟩
      ext i
      change Ideal.Quotient.mk 𝔪
        (twistedAug χ (MonoidAlgebra.single (1 : Δ) (Quotient.out (u i)))) = u i
      rw [twistedAug_single_one]
      exact Quotient.out_eq (u i)⟩

/-- Evaluation of `modCharCoinvariantsFreeEquiv 𝔪 χ n` on `modCharCoinvariantsMk 𝔪 χ v`. -/
@[simp]
theorem modCharCoinvariantsFreeEquiv_mk (𝔪 : Ideal R) (χ : Δ →* Rˣ) (n : ℕ)
    (v : FreeGroupRingModule R Δ n) :
    modCharCoinvariantsFreeEquiv 𝔪 χ n (modCharCoinvariantsMk 𝔪 χ v) =
      fun i => Ideal.Quotient.mk 𝔪 (twistedAug χ (v i)) :=
  rfl

/-- Commutative square identifying `modCharCoinvariantsEquiv` on `FreeGroupRingModule R Δ n` with
the identity on `Fin n → R ⧸ 𝔪` under `modCharCoinvariantsFreeEquiv`. -/
theorem modCharCoinvariantsFreeEquiv_comp_switch (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ)
    (χ₁ χ₂ : Δ →* Rˣ) (n : ℕ)
    (q : modCharCoinvariants 𝔪 χ₁ (FreeGroupRingModule R Δ n)) :
    modCharCoinvariantsFreeEquiv 𝔪 χ₂ n (modCharCoinvariantsEquiv 𝔪 hΔ χ₁ χ₂ q) =
      modCharCoinvariantsFreeEquiv 𝔪 χ₁ n q := by
  rcases modCharCoinvariantsMk_surjective 𝔪 χ₁ q with ⟨v, rfl⟩
  ext i
  simp only [modCharCoinvariantsEquiv_mk, modCharCoinvariantsFreeEquiv_mk]
  exact RingHom.congr_fun (modTwistedAug_ringHom_eq_of_isPGroup 𝔪 hΔ χ₂ χ₁) (v i)

end FreeCoinvariantEquiv

section AbelianGroupMatrixSwitch

variable {R Δ : Type*} [CommRing R] [CommGroup Δ]

/-- Integral `n × n` matrix over `R` obtained by applying `twistedAug χ` entrywise to the matrix of
an `R[Δ]`-linear operator `T` on `FreeGroupRingModule R Δ n`. -/
noncomputable def charMatrix (χ : Δ →* Rˣ) {n : ℕ}
    (T : FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n) :
    Matrix (Fin n) (Fin n) R :=
  (twistedAug χ).toRingHom.mapMatrix (LinearMap.toMatrix' T)

/-- Entrywise formula for `charMatrix χ T`. -/
@[simp]
theorem charMatrix_apply (χ : Δ →* Rˣ) {n : ℕ}
    (T : FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n)
    (i j : Fin n) :
    charMatrix χ T i j = twistedAug χ (LinearMap.toMatrix' T i j) :=
  rfl

/-- `charMatrix χ` sends the identity operator to the `n × n` identity matrix `1`. -/
@[simp]
theorem charMatrix_id (χ : Δ →* Rˣ) (n : ℕ) :
    charMatrix χ (LinearMap.id :
      FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n) = 1 := by
  unfold charMatrix
  rw [LinearMap.toMatrix'_id, map_one]

/-- `charMatrix χ` sends composition of `R[Δ]`-linear operators to matrix multiplication. -/
theorem charMatrix_comp (χ : Δ →* Rˣ) {n : ℕ}
    (T₁ T₂ : FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n) :
    charMatrix χ (T₁ ∘ₗ T₂) = charMatrix χ T₁ * charMatrix χ T₂ := by
  unfold charMatrix
  rw [LinearMap.toMatrix'_comp, map_mul]

/-- Mod-`𝔪` `n × n` matrix over `R ⧸ 𝔪` obtained by reducing `charMatrix χ T` modulo `𝔪`. -/
noncomputable def modCharMatrix (𝔪 : Ideal R) (χ : Δ →* Rˣ) {n : ℕ}
    (T : FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n) :
    Matrix (Fin n) (Fin n) (R ⧸ 𝔪) :=
  (Ideal.Quotient.mk 𝔪).mapMatrix (charMatrix χ T)

/-- Entrywise formula for `modCharMatrix 𝔪 χ T`. -/
@[simp]
theorem modCharMatrix_apply (𝔪 : Ideal R) (χ : Δ →* Rˣ) {n : ℕ}
    (T : FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n)
    (i j : Fin n) :
    modCharMatrix 𝔪 χ T i j =
      Ideal.Quotient.mk 𝔪 (twistedAug χ (LinearMap.toMatrix' T i j)) :=
  rfl

/-- Coordinatewise `twistedAug χ` intertwines any `R[Δ]`-linear endomorphism `T` with matrix
multiplication by `charMatrix χ T`. -/
theorem piTwistedAug_apply_op (χ : Δ →* Rˣ) {n : ℕ}
    (T : FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n)
    (v : FreeGroupRingModule R Δ n) :
    piTwistedAug χ n (T v) = Matrix.toLin' (charMatrix χ T) (piTwistedAug χ n v) := by
  ext i
  have hTv : T v = Matrix.toLin' (LinearMap.toMatrix' T) v := by
    rw [Matrix.toLin'_toMatrix']
  rw [hTv, piTwistedAug_apply, Matrix.toLin'_apply, Matrix.toLin'_apply,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_mul, charMatrix_apply, piTwistedAug_apply]

/-- **Integral Matrix Descent of `R[Δ]`-Linear Hecke Operators**: under `charCoinvariantsFreeEquiv`,
`heckeCoinvariantsMap χ T` corresponds to `Matrix.toLin' (charMatrix χ T)` on `Fin n → R`. -/
theorem charCoinvariantsFreeEquiv_hecke (χ : Δ →* Rˣ) {n : ℕ}
    (T : FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n)
    (q : charCoinvariants χ (FreeGroupRingModule R Δ n)) :
    charCoinvariantsFreeEquiv χ n (heckeCoinvariantsMap χ T q) =
      Matrix.toLin' (charMatrix χ T) (charCoinvariantsFreeEquiv χ n q) := by
  rcases charCoinvariantsMk_surjective χ q with ⟨v, rfl⟩
  exact piTwistedAug_apply_op χ T v

/-- **Mod-`𝔪` Matrix Descent of `R[Δ]`-Linear Hecke Operators**: under
`modCharCoinvariantsFreeEquiv`, `modHeckeCoinvariantsMap 𝔪 χ T` corresponds to
`Matrix.toLin' (modCharMatrix 𝔪 χ T)` on `Fin n → R ⧸ 𝔪`. -/
theorem modCharCoinvariantsFreeEquiv_hecke (𝔪 : Ideal R) (χ : Δ →* Rˣ) {n : ℕ}
    (T : FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n)
    (q : modCharCoinvariants 𝔪 χ (FreeGroupRingModule R Δ n)) :
    modCharCoinvariantsFreeEquiv 𝔪 χ n (modHeckeCoinvariantsMap 𝔪 χ T q) =
      Matrix.toLin' (modCharMatrix 𝔪 χ T) (modCharCoinvariantsFreeEquiv 𝔪 χ n q) := by
  rcases modCharCoinvariantsMk_surjective 𝔪 χ q with ⟨v, rfl⟩
  ext i
  change Ideal.Quotient.mk 𝔪 (piTwistedAug χ n (T v) i) =
    (Matrix.toLin' (modCharMatrix 𝔪 χ T) (fun j => Ideal.Quotient.mk 𝔪 (twistedAug χ (v j)))) i
  rw [piTwistedAug_apply_op, Matrix.toLin'_apply, Matrix.toLin'_apply,
    Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [map_mul, modCharMatrix_apply, charMatrix_apply, piTwistedAug_apply]

/-- **Theorem 2b (Entrywise Mod-`𝔪` Hecke Matrix Congruence)**: for an abelian `ℓ`-group `Δ` and
reduced quotient `R ⧸ 𝔪` of prime characteristic `ℓ`, any `R[Δ]`-linear Hecke operator `T` on
`FreeGroupRingModule R Δ n` satisfies
`Ideal.Quotient.mk 𝔪 (twistedAug χ₁ (T_{i,j})) = Ideal.Quotient.mk 𝔪 (twistedAug χ₂ (T_{i,j}))`
for all `i, j : Fin n` and all characters `χ₁, χ₂ : Δ →* Rˣ`. -/
theorem charMatrix_entry_mod_eq (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ) (χ₁ χ₂ : Δ →* Rˣ) {n : ℕ}
    (T : FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n)
    (i j : Fin n) :
    Ideal.Quotient.mk 𝔪 (twistedAug χ₁ (LinearMap.toMatrix' T i j)) =
      Ideal.Quotient.mk 𝔪 (twistedAug χ₂ (LinearMap.toMatrix' T i j)) :=
  RingHom.congr_fun (modTwistedAug_ringHom_eq_of_isPGroup 𝔪 hΔ χ₁ χ₂)
    (LinearMap.toMatrix' T i j)

/-- **Matrix Identity Mod `𝔪`**: `modCharMatrix 𝔪 χ₁ T = modCharMatrix 𝔪 χ₂ T` for every
`R[Δ]`-linear operator `T` when `IsPGroup ℓ Δ` and `CharP (R ⧸ 𝔪) ℓ` with `R ⧸ 𝔪` reduced. -/
theorem charMatrix_mod_eq (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ) (χ₁ χ₂ : Δ →* Rˣ) {n : ℕ}
    (T : FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n) :
    modCharMatrix 𝔪 χ₁ T = modCharMatrix 𝔪 χ₂ T := by
  ext i j
  exact charMatrix_entry_mod_eq 𝔪 hΔ χ₁ χ₂ T i j

/-- **Mod-`𝔪` Hecke Trace Congruence**: the integral traces of `charMatrix χ₁ T` and
`charMatrix χ₂ T` coincide modulo `𝔪`. -/
theorem trace_charMatrix_mod_eq (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ) (χ₁ χ₂ : Δ →* Rˣ) {n : ℕ}
    (T : FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n) :
    Ideal.Quotient.mk 𝔪 (Matrix.trace (charMatrix χ₁ T)) =
      Ideal.Quotient.mk 𝔪 (Matrix.trace (charMatrix χ₂ T)) := by
  simp only [Matrix.trace, Matrix.diag, map_sum, charMatrix_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact charMatrix_entry_mod_eq 𝔪 hΔ χ₁ χ₂ T i i

/-- **Mod-`𝔪` Hecke Determinant Congruence**: the integral determinants of `charMatrix χ₁ T` and
`charMatrix χ₂ T` coincide modulo `𝔪`. -/
theorem det_charMatrix_mod_eq (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ) (χ₁ χ₂ : Δ →* Rˣ) {n : ℕ}
    (T : FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n) :
    Ideal.Quotient.mk 𝔪 (Matrix.det (charMatrix χ₁ T)) =
      Ideal.Quotient.mk 𝔪 (Matrix.det (charMatrix χ₂ T)) := by
  rw [RingHom.map_det, RingHom.map_det]
  exact congr_arg Matrix.det (charMatrix_mod_eq 𝔪 hΔ χ₁ χ₂ T)

/-- Predicate asserting that `v : Fin n → R ⧸ 𝔪` is a non-zero simultaneous mod-`𝔪` eigenvector at
character `χ` for an `S`-indexed family `T` of `R[Δ]`-linear Hecke operators with eigenvalue
system `a : S → R ⧸ 𝔪`. -/
def IsModHeckeEigenvector (𝔪 : Ideal R) (χ : Δ →* Rˣ) {n : ℕ} {S : Type*}
    (T : S → (FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n))
    (a : S → R ⧸ 𝔪) (v : Fin n → R ⧸ 𝔪) : Prop :=
  v ≠ 0 ∧ ∀ s : S, Matrix.toLin' (modCharMatrix 𝔪 χ (T s)) v = a s • v

/-- Unfolding characterization of `IsModHeckeEigenvector`. -/
@[simp]
theorem isModHeckeEigenvector_iff (𝔪 : Ideal R) (χ : Δ →* Rˣ) {n : ℕ} {S : Type*}
    (T : S → (FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n))
    (a : S → R ⧸ 𝔪) (v : Fin n → R ⧸ 𝔪) :
    IsModHeckeEigenvector 𝔪 χ T a v ↔
      v ≠ 0 ∧ ∀ s : S, Matrix.toLin' (modCharMatrix 𝔪 χ (T s)) v = a s • v :=
  Iff.rfl

/-- Pointwise equivalence of `IsModHeckeEigenvector` between any two characters `χ₁, χ₂` of an
abelian `ℓ`-group `Δ` in residue characteristic `ℓ`. -/
theorem isModHeckeEigenvector_iff_switch (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ)
    (χ₁ χ₂ : Δ →* Rˣ) {n : ℕ} {S : Type*}
    (T : S → (FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n))
    (a : S → R ⧸ 𝔪) (v : Fin n → R ⧸ 𝔪) :
    IsModHeckeEigenvector 𝔪 χ₁ T a v ↔ IsModHeckeEigenvector 𝔪 χ₂ T a v := by
  simp only [isModHeckeEigenvector_iff]
  refine and_congr_right' (forall_congr' fun s => ?_)
  rw [charMatrix_mod_eq 𝔪 hΔ χ₁ χ₂ (T s)]

/-- **Eigenvalue Congruence Switch Corollary (`exists_eigenvector_iff_switch`)**: over `R ⧸ 𝔪`, an
`S`-indexed family of `R[Δ]`-linear Hecke operators on `Fin n → MonoidAlgebra R Δ` admits a
non-zero simultaneous mod-`𝔪` eigenvector with eigenvalue system `a : S → R ⧸ 𝔪` at character `χ`
if and only if it admits one with the exact same eigenvalue system `a` at the trivial character
`1`. -/
theorem exists_eigenvector_iff_switch (𝔪 : Ideal R) {ℓ : ℕ} [Fact ℓ.Prime]
    [IsReduced (R ⧸ 𝔪)] [CharP (R ⧸ 𝔪) ℓ] (hΔ : IsPGroup ℓ Δ)
    (χ : Δ →* Rˣ) {n : ℕ} {S : Type*}
    (T : S → (FreeGroupRingModule R Δ n →ₗ[MonoidAlgebra R Δ] FreeGroupRingModule R Δ n))
    (a : S → R ⧸ 𝔪) :
    (∃ v : Fin n → R ⧸ 𝔪, IsModHeckeEigenvector 𝔪 χ T a v) ↔
      (∃ v : Fin n → R ⧸ 𝔪, IsModHeckeEigenvector 𝔪 1 T a v) :=
  exists_congr (fun v => isModHeckeEigenvector_iff_switch 𝔪 hΔ χ 1 T a v)

end AbelianGroupMatrixSwitch

end FreeGroupRingModules

/-! ### Part III: Killing trivial-action `p`-old modules by nontrivial characters -/

section TrivialActionOldforms

/-- Predicate asserting that `Δ` acts trivially on a `MonoidAlgebra R Δ`-module `N`, modeling the
`p`-old subspace of modular forms or cohomology at level `U₁(p)` factoring through `U₀(p)`. -/
def IsTrivialGroupAction (R Δ N : Type*) [CommRing R] [Group Δ]
    [AddCommGroup N] [Module (MonoidAlgebra R Δ) N] : Prop :=
  ∀ (g : Δ) (x : N), MonoidAlgebra.single g (1 : R) • x = x

/-- Unfolding characterization of `IsTrivialGroupAction`. -/
@[simp]
theorem isTrivialGroupAction_iff (R Δ N : Type*) [CommRing R] [Group Δ]
    [AddCommGroup N] [Module (MonoidAlgebra R Δ) N] :
    IsTrivialGroupAction R Δ N ↔
      ∀ (g : Δ) (x : N), MonoidAlgebra.single g (1 : R) • x = x :=
  Iff.rfl

/-- Canonical carrier equipping a commutative ring `R` with the trivial `MonoidAlgebra R Δ`-action
via `trivialAug`. -/
def TrivialGroupModule (R _Δ : Type*) : Type _ := R

/-- Underlying element of `R` from `TrivialGroupModule R Δ`. -/
def TrivialGroupModule.toRing {R Δ : Type*} (x : TrivialGroupModule R Δ) : R := x

/-- Viewing an element of `R` inside `TrivialGroupModule R Δ`. -/
def TrivialGroupModule.ofRing {R Δ : Type*} (r : R) : TrivialGroupModule R Δ := r

@[simp]
theorem TrivialGroupModule.toRing_ofRing {R Δ : Type*} (r : R) :
    TrivialGroupModule.toRing (TrivialGroupModule.ofRing r : TrivialGroupModule R Δ) = r :=
  rfl

@[simp]
theorem TrivialGroupModule.ofRing_toRing {R Δ : Type*} (x : TrivialGroupModule R Δ) :
    TrivialGroupModule.ofRing (TrivialGroupModule.toRing x) = x :=
  rfl

/-- Additive group structure on `TrivialGroupModule R Δ` inherited from `R`. -/
scoped instance instAddCommGroupTrivialGroupModule {R Δ : Type*} [CommRing R] :
    AddCommGroup (TrivialGroupModule R Δ) :=
  inferInstanceAs (AddCommGroup R)

/-- Base `R`-module structure on `TrivialGroupModule R Δ` inherited from `R`. -/
scoped instance instModuleRingTrivialGroupModule {R Δ : Type*} [CommRing R] :
    Module R (TrivialGroupModule R Δ) :=
  inferInstanceAs (Module R R)

/-- Trivial `MonoidAlgebra R Δ`-module structure on `TrivialGroupModule R Δ` via `trivialAug`. -/
noncomputable scoped instance instModuleMonoidAlgebraTrivialGroupModule
    {R Δ : Type*} [CommRing R] [Group Δ] :
    Module (MonoidAlgebra R Δ) (TrivialGroupModule R Δ) where
  smul a x := (trivialAug a : R) • x
  one_smul x := by
    change (trivialAug (1 : MonoidAlgebra R Δ) : R) • x = x
    rw [map_one, one_smul]
  mul_smul a b x := by
    change (trivialAug (a * b) : R) • x = (trivialAug a : R) • ((trivialAug b : R) • x)
    rw [map_mul, mul_smul]
  smul_zero a := smul_zero (trivialAug a : R)
  smul_add a x y := smul_add (trivialAug a : R) x y
  add_smul a b x := by
    change (trivialAug (a + b) : R) • x = (trivialAug a : R) • x + (trivialAug b : R) • x
    rw [map_add, add_smul]
  zero_smul x := by
    change (trivialAug (0 : MonoidAlgebra R Δ) : R) • x = 0
    rw [map_zero, zero_smul]

/-- Scalar tower compatibility between `R` and `MonoidAlgebra R Δ` on `TrivialGroupModule R Δ`. -/
scoped instance instIsScalarTowerTrivialGroupModule
    {R Δ : Type*} [CommRing R] [Group Δ] :
    IsScalarTower R (MonoidAlgebra R Δ) (TrivialGroupModule R Δ) where
  smul_assoc r a x := by
    change (trivialAug (r • a) : R) • x = r • ((trivialAug a : R) • x)
    rw [map_smul, smul_eq_mul, mul_smul]

/-- `R`-torsion-freeness of `TrivialGroupModule R Δ` over an integral domain `R`. -/
scoped instance instIsTorsionFreeTrivialGroupModule
    {R Δ : Type*} [CommRing R] [IsDomain R] :
    @Module.IsTorsionFree R (TrivialGroupModule R Δ) _ _ instModuleRingTrivialGroupModule where
  isSMulRegular r hr x y hxy := by
    have hr0 : r ≠ 0 := isRegular_iff_ne_zero.mp hr
    have hxy' : r * TrivialGroupModule.toRing x = r * TrivialGroupModule.toRing y := hxy
    have heq : TrivialGroupModule.toRing x = TrivialGroupModule.toRing y :=
      mul_left_cancel₀ hr0 hxy'
    exact heq

/-- `TrivialGroupModule R Δ` satisfies `IsTrivialGroupAction R Δ` for every commutative ring `R`
and group `Δ`. -/
theorem isTrivialGroupAction_trivialGroupModule (R Δ : Type*) [CommRing R] [Group Δ] :
    IsTrivialGroupAction R Δ (TrivialGroupModule R Δ) := by
  intro g x
  change (trivialAug (MonoidAlgebra.single g (1 : R)) : R) • x = x
  rw [trivialAug_single, one_smul]

/-- On any `R[Δ]`-module `N` with trivial `Δ`-action, `((χ g : R) - 1) • x` lies in
`ker (twistedAug χ) • ⊤` for all `g : Δ` and `x : N`. -/
theorem sub_one_smul_mem_coinvariantSubmodule_of_trivial
    {R Δ N : Type*} [CommRing R] [Group Δ] [AddCommGroup N] [Module R N]
    [Module (MonoidAlgebra R Δ) N] [IsScalarTower R (MonoidAlgebra R Δ) N]
    (htriv : IsTrivialGroupAction R Δ N) (χ : Δ →* Rˣ) (g : Δ) (x : N) :
    ((χ g : R) - 1) • x ∈
      RingHom.ker (twistedAug χ).toRingHom • (⊤ : Submodule (MonoidAlgebra R Δ) N) := by
  have hgen : -augGenerator χ g ∈ RingHom.ker (twistedAug χ).toRingHom :=
    Submodule.neg_mem _ (augGenerator_mem_ker_twistedAug χ g)
  have hmem :
      (-augGenerator χ g) • x ∈
        RingHom.ker (twistedAug χ).toRingHom • (⊤ : Submodule (MonoidAlgebra R Δ) N) :=
    Submodule.smul_mem_smul hgen trivial
  have hact : (-augGenerator χ g) • x = ((χ g : R) - 1) • x := by
    have hscalar : MonoidAlgebra.single (1 : Δ) (χ g : R) • x = (χ g : R) • x := by
      have halg :
          MonoidAlgebra.single (1 : Δ) (χ g : R) = algebraMap R (MonoidAlgebra R Δ) (χ g : R) :=
        rfl
      rw [halg, algebraMap_smul]
    rw [augGenerator_def, neg_sub, sub_smul, hscalar, htriv g x, sub_smul, one_smul]
  rwa [hact] at hmem

/-- Over an integral domain `R`, if `N` is `R`-torsion-free and `χ g₀ ≠ 1`, then
`(χ g₀ - 1)`-torsion in `N` vanishes identically. -/
theorem eq_zero_of_char_sub_one_smul_eq_zero
    {R Δ N : Type*} [CommRing R] [IsDomain R] [Group Δ]
    [AddCommGroup N] [Module R N] [Module.IsTorsionFree R N]
    {χ : Δ →* Rˣ} {g₀ : Δ} (hg₀ : χ g₀ ≠ 1) {x : N}
    (hx : ((χ g₀ : R) - 1) • x = 0) :
    x = 0 := by
  have hne : (χ g₀ : R) - 1 ≠ 0 := by
    intro hsub
    apply hg₀
    ext
    exact sub_eq_zero.mp hsub
  exact (smul_eq_zero.mp hx).resolve_left hne

/-- **Annihilation of Trivial-Action `χ`-Eigenforms over Integral Domains**: if `Δ` acts trivially
on an `R`-torsion-free module `N` over an integral domain `R` and `χ g₀ ≠ 1`, then no non-zero
element of `N` can transform by `χ`. -/
theorem eq_zero_of_trivial_action_of_char_ne_one
    {R Δ N : Type*} [CommRing R] [IsDomain R] [Group Δ]
    [AddCommGroup N] [Module R N] [Module.IsTorsionFree R N]
    [Module (MonoidAlgebra R Δ) N]
    (htriv : IsTrivialGroupAction R Δ N) {χ : Δ →* Rˣ} {g₀ : Δ} (hg₀ : χ g₀ ≠ 1)
    {x : N} (heig : ∀ g : Δ, MonoidAlgebra.single g (1 : R) • x = (χ g : R) • x) :
    x = 0 := by
  have hsmul : ((χ g₀ : R) - 1) • x = 0 := by
    rw [sub_smul, one_smul, ← heig g₀, htriv g₀ x, sub_self]
  exact eq_zero_of_char_sub_one_smul_eq_zero hg₀ hsmul

/-- **Theorem 3 (`coinvariants_eq_zero_of_trivial_action`)**: if `Δ` acts trivially on `N` and
`χ : Δ →* Rˣ` admits `g₀ : Δ` such that `(χ g₀ : R) - 1` is a unit in `R` (for instance over any
field `K = Frac(R)` whenever `χ ≠ 1`), then `charCoinvariants χ N` vanishes identically. -/
theorem coinvariants_eq_zero_of_trivial_action
    {R Δ N : Type*} [CommRing R] [Group Δ] [AddCommGroup N] [Module R N]
    [Module (MonoidAlgebra R Δ) N] [IsScalarTower R (MonoidAlgebra R Δ) N]
    (htriv : IsTrivialGroupAction R Δ N) {χ : Δ →* Rˣ} {g₀ : Δ}
    (hu : IsUnit ((χ g₀ : R) - 1)) (q : charCoinvariants χ N) :
    q = 0 := by
  rcases charCoinvariantsMk_surjective χ q with ⟨x, rfl⟩
  rcases hu with ⟨u, hu_eq⟩
  have hmem := sub_one_smul_mem_coinvariantSubmodule_of_trivial htriv χ g₀ ((↑u⁻¹ : R) • x)
  have hcancel : ((χ g₀ : R) - 1) • ((↑u⁻¹ : R) • x) = x := by
    rw [← mul_smul, ← hu_eq, Units.mul_inv, one_smul]
  rw [hcancel] at hmem
  exact (charCoinvariantsMk_eq_zero_iff χ x).mpr hmem

/-- Over a field `K`, any nontrivial character `χ ≠ 1` makes `charCoinvariants χ N` a
`Subsingleton` for every trivial-action `K[Δ]`-module `N`. -/
theorem subsingleton_coinvariants_of_trivial_action_field
    {K Δ N : Type*} [Field K] [Group Δ] [AddCommGroup N] [Module K N]
    [Module (MonoidAlgebra K Δ) N] [IsScalarTower K (MonoidAlgebra K Δ) N]
    (htriv : IsTrivialGroupAction K Δ N) {χ : Δ →* Kˣ} (hχ : χ ≠ 1) :
    Subsingleton (charCoinvariants χ N) := by
  have hex : ∃ g₀ : Δ, χ g₀ ≠ 1 := by
    by_contra hall
    apply hχ
    ext g
    exact congr_arg Units.val (not_ne_iff.mp fun hne => hall ⟨g, hne⟩)
  rcases hex with ⟨g₀, hg₀⟩
  have hne : (χ g₀ : K) - 1 ≠ 0 := by
    intro hsub
    apply hg₀
    ext
    exact sub_eq_zero.mp hsub
  refine Subsingleton.intro ?_
  intro q₁ q₂
  rw [coinvariants_eq_zero_of_trivial_action htriv (IsUnit.mk0 _ hne) q₁,
    coinvariants_eq_zero_of_trivial_action htriv (IsUnit.mk0 _ hne) q₂]

end TrivialActionOldforms

/-! ### Part IV: Concrete Hecke producers and sharpness counterexamples -/

section ConcreteHeckeAndSharpness

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- First concrete `0`-axiom producer for `IsTrivialGroupAction` over `ZMod 9` and
`Multiplicative (ZMod 3)`. -/
theorem isTrivialGroupAction_zmod9_c3 :
    IsTrivialGroupAction (ZMod 9) (Multiplicative (ZMod 3))
      (TrivialGroupModule (ZMod 9) (Multiplicative (ZMod 3))) :=
  isTrivialGroupAction_trivialGroupModule (ZMod 9) (Multiplicative (ZMod 3))

/-- Second concrete `0`-axiom producer for `IsTrivialGroupAction` over `ℤ` and
`Multiplicative (ZMod 2)`. -/
theorem isTrivialGroupAction_int_c2 :
    IsTrivialGroupAction ℤ (Multiplicative (ZMod 2))
      (TrivialGroupModule ℤ (Multiplicative (ZMod 2))) :=
  isTrivialGroupAction_trivialGroupModule ℤ (Multiplicative (ZMod 2))

/-- Concrete `2 × 2` diagonal Hecke operator `diag([g₁], [1])` on the rank-`2` free module over
`MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 3))` at `(p = 7, ℓ = 3)`. -/
noncomputable def p7Ell3HeckeOp :
    FreeGroupRingModule (ZMod 9) (Multiplicative (ZMod 3)) 2 →ₗ[
      MonoidAlgebra (ZMod 9) (Multiplicative (ZMod 3))]
    FreeGroupRingModule (ZMod 9) (Multiplicative (ZMod 3)) 2 :=
  Matrix.toLin' (Matrix.diagonal
    ![MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ZMod 9),
      MonoidAlgebra.single (1 : Multiplicative (ZMod 3)) (1 : ZMod 9)])

/-- The integral Hecke traces of `p7Ell3HeckeOp` at `zmod9OrderThreeChar` (`4 + 1 = 5`) and at `1`
(`1 + 1 = 2`) are distinct in `ZMod 9`, yet congruent modulo `3`. -/
theorem trace_p7Ell3HeckeOp_ne_and_mod_eq :
    Matrix.trace (charMatrix zmod9OrderThreeChar p7Ell3HeckeOp) ≠
      Matrix.trace (charMatrix 1 p7Ell3HeckeOp) ∧
    Ideal.Quotient.mk (Ideal.span {(3 : ZMod 9)})
        (Matrix.trace (charMatrix zmod9OrderThreeChar p7Ell3HeckeOp)) =
      Ideal.Quotient.mk (Ideal.span {(3 : ZMod 9)})
        (Matrix.trace (charMatrix 1 p7Ell3HeckeOp)) := by
  constructor
  · have htr1 : Matrix.trace (charMatrix zmod9OrderThreeChar p7Ell3HeckeOp) = 5 := by
      unfold p7Ell3HeckeOp
      rw [Matrix.trace_fin_two, charMatrix_apply, charMatrix_apply, LinearMap.toMatrix'_toLin',
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero, twistedAug_single, one_mul,
        zmod9OrderThreeChar_ofAdd_one, twistedAug_single_one]
      decide
    have htr0 : Matrix.trace (charMatrix 1 p7Ell3HeckeOp) = 2 := by
      unfold p7Ell3HeckeOp
      rw [Matrix.trace_fin_two, charMatrix_apply, charMatrix_apply, LinearMap.toMatrix'_toLin',
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero, twistedAug_single, MonoidHom.one_apply,
        Units.val_one, mul_one, twistedAug_single_one]
      decide
    rw [htr1, htr0]
    decide
  · let _ : (Ideal.span {(3 : ZMod 9)}).IsMaximal := isMaximal_span_three_zmod9
    let _ : CharP (ZMod 9 ⧸ Ideal.span {(3 : ZMod 9)}) 3 := charP_quotient_span_three_zmod9
    exact trace_charMatrix_mod_eq (Ideal.span {(3 : ZMod 9)})
      isPGroup_mult_zmod3 zmod9OrderThreeChar 1 p7Ell3HeckeOp

/-- First concrete `0`-axiom producer for `IsModHeckeEigenvector`: `![1, 0]` over `ZMod 9 ⧸ (3)` is
a simultaneous non-zero mod-`(3)` eigenvector of `p7Ell3HeckeOp` with eigenvalue `1` at BOTH
`zmod9OrderThreeChar` and `1`. -/
theorem isModHeckeEigenvector_p7Ell3HeckeOp :
    IsModHeckeEigenvector (Ideal.span {(3 : ZMod 9)}) zmod9OrderThreeChar
      (fun _ : Unit => p7Ell3HeckeOp) (fun _ => 1) ![1, 0] ∧
    IsModHeckeEigenvector (Ideal.span {(3 : ZMod 9)}) 1
      (fun _ : Unit => p7Ell3HeckeOp) (fun _ => 1) ![1, 0] := by
  let _ : (Ideal.span {(3 : ZMod 9)}).IsMaximal := isMaximal_span_three_zmod9
  let _ : CharP (ZMod 9 ⧸ Ideal.span {(3 : ZMod 9)}) 3 := charP_quotient_span_three_zmod9
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h1 :
      IsModHeckeEigenvector (Ideal.span {(3 : ZMod 9)}) 1
        (fun _ : Unit => p7Ell3HeckeOp) (fun _ => 1) ![1, 0] := by
    rw [isModHeckeEigenvector_iff]
    constructor
    · intro hzero
      have h0 :
          (![ (1 : ZMod 9 ⧸ Ideal.span {(3 : ZMod 9)}), 0 ]) 0 =
            (0 : Fin 2 → ZMod 9 ⧸ Ideal.span {(3 : ZMod 9)}) 0 :=
        congr_fun hzero 0
      rw [Matrix.cons_val_zero, Pi.zero_apply] at h0
      exact one_ne_zero h0
    · intro _
      ext i
      unfold p7Ell3HeckeOp
      rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one, mul_zero,
        add_zero, modCharMatrix_apply, LinearMap.toMatrix'_toLin', one_smul]
      fin_cases i
      · rw [Fin.zero_eta, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, twistedAug_single,
          MonoidHom.one_apply, Units.val_one, mul_one, map_one]
        rfl
      · rw [Fin.mk_one, Matrix.diagonal_apply_ne _ h10, map_zero, map_zero]
        rfl
  exact ⟨(isModHeckeEigenvector_iff_switch (Ideal.span {(3 : ZMod 9)})
    isPGroup_mult_zmod3 zmod9OrderThreeChar 1 _ _ _).mpr h1, h1⟩

/-- First concrete `0`-axiom producer for `IsModCoinvariantEigenvector` at `(p = 7, ℓ = 3)` on the
rank-`2` free module over `ZMod 9[C₃]`. -/
theorem exists_modCoinvariantEigenvector_p7Ell3 :
    ∃ q : modCharCoinvariants (Ideal.span {(3 : ZMod 9)}) zmod9OrderThreeChar
        (FreeGroupRingModule (ZMod 9) (Multiplicative (ZMod 3)) 2),
      IsModCoinvariantEigenvector (Ideal.span {(3 : ZMod 9)}) zmod9OrderThreeChar
        (fun _ : Unit => p7Ell3HeckeOp) (fun _ => 1) q := by
  let _ : (Ideal.span {(3 : ZMod 9)}).IsMaximal := isMaximal_span_three_zmod9
  let _ : CharP (ZMod 9 ⧸ Ideal.span {(3 : ZMod 9)}) 3 := charP_quotient_span_three_zmod9
  let e := modCharCoinvariantsFreeEquiv (Ideal.span {(3 : ZMod 9)}) zmod9OrderThreeChar 2
  refine ⟨e.symm ![1, 0], ?_, ?_⟩
  · intro hzero
    have hv := isModHeckeEigenvector_p7Ell3HeckeOp.1.1
    exact hv (e.symm.injective (hzero.trans e.symm.map_zero.symm))
  · intro _
    apply e.injective
    rw [modCharCoinvariantsFreeEquiv_hecke, e.apply_symm_apply, one_smul, e.apply_symm_apply]
    simpa only [one_smul] using isModHeckeEigenvector_p7Ell3HeckeOp.1.2 ()

/-- Concrete rank-`1` group-ring operator multiplying by `[ofAdd 1]` on
`FreeGroupRingModule ℤ (Multiplicative (ZMod 2)) 1`. -/
noncomputable def intSignHeckeOp :
    FreeGroupRingModule ℤ (Multiplicative (ZMod 2)) 1 →ₗ[
      MonoidAlgebra ℤ (Multiplicative (ZMod 2))]
    FreeGroupRingModule ℤ (Multiplicative (ZMod 2)) 1 :=
  Matrix.toLin' (Matrix.of fun _ _ : Fin 1 =>
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℤ))

/-- Second concrete `0`-axiom producer for `IsModHeckeEigenvector` over the characteristic-`0`
domain `ℤ` at `𝔪 = (2)`: `(fun _ => 1)` is a simultaneous non-zero mod-`(2)` eigenvector of
`intSignHeckeOp` with eigenvalue `1` at BOTH `intSignChar` and `1`. -/
theorem isModHeckeEigenvector_intSignHeckeOp :
    IsModHeckeEigenvector (Ideal.span {(2 : ℤ)}) intSignChar
      (fun _ : Unit => intSignHeckeOp) (fun _ => 1) (fun _ => 1) ∧
    IsModHeckeEigenvector (Ideal.span {(2 : ℤ)}) 1
      (fun _ : Unit => intSignHeckeOp) (fun _ => 1) (fun _ => 1) := by
  let _ : (Ideal.span {(2 : ℤ)}).IsMaximal := isMaximal_span_two_int
  let _ : CharP (ℤ ⧸ Ideal.span {(2 : ℤ)}) 2 := charP_quotient_span_two_int
  have h1 :
      IsModHeckeEigenvector (Ideal.span {(2 : ℤ)}) 1
        (fun _ : Unit => intSignHeckeOp) (fun _ => 1) (fun _ => 1) := by
    rw [isModHeckeEigenvector_iff]
    constructor
    · intro hzero
      have h0 :
          (fun _ : Fin 1 => (1 : ℤ ⧸ Ideal.span {(2 : ℤ)})) 0 =
            (0 : Fin 1 → ℤ ⧸ Ideal.span {(2 : ℤ)}) 0 :=
        congr_fun hzero 0
      rw [Pi.zero_apply] at h0
      exact one_ne_zero h0
    · intro _
      ext i
      fin_cases i
      unfold intSignHeckeOp
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, modCharMatrix_apply,
        LinearMap.toMatrix'_toLin', Matrix.of_apply, twistedAug_single, MonoidHom.one_apply,
        Units.val_one, mul_one, map_one, one_smul]
  exact ⟨(isModHeckeEigenvector_iff_switch (Ideal.span {(2 : ℤ)})
    isPGroup_mult_zmod2 intSignChar 1 _ _ _).mpr h1, h1⟩

/-- Second concrete `0`-axiom producer for `IsModCoinvariantEigenvector` over `ℤ` at `𝔪 = (2)`. -/
theorem exists_modCoinvariantEigenvector_intSign :
    ∃ q : modCharCoinvariants (Ideal.span {(2 : ℤ)}) intSignChar
        (FreeGroupRingModule ℤ (Multiplicative (ZMod 2)) 1),
      IsModCoinvariantEigenvector (Ideal.span {(2 : ℤ)}) intSignChar
        (fun _ : Unit => intSignHeckeOp) (fun _ => 1) q := by
  let _ : (Ideal.span {(2 : ℤ)}).IsMaximal := isMaximal_span_two_int
  let _ : CharP (ℤ ⧸ Ideal.span {(2 : ℤ)}) 2 := charP_quotient_span_two_int
  let e := modCharCoinvariantsFreeEquiv (Ideal.span {(2 : ℤ)}) intSignChar 1
  refine ⟨e.symm (fun _ => 1), ?_, ?_⟩
  · intro hzero
    have hv := isModHeckeEigenvector_intSignHeckeOp.1.1
    exact hv (e.symm.injective (hzero.trans e.symm.map_zero.symm))
  · intro _
    apply e.injective
    rw [modCharCoinvariantsFreeEquiv_hecke, e.apply_symm_apply, one_smul, e.apply_symm_apply]
    simpa only [one_smul] using isModHeckeEigenvector_intSignHeckeOp.1.2 ()

/-- Concrete characteristic-`0` oldform vanishing witness: on `TrivialGroupModule ℤ
(Multiplicative (ZMod 2))`, no non-zero element can transform by `intSignChar`. -/
theorem intSignChar_kills_trivialGroupModule_eigenforms
    (x : TrivialGroupModule ℤ (Multiplicative (ZMod 2)))
    (heig : ∀ g : Multiplicative (ZMod 2),
      MonoidAlgebra.single g (1 : ℤ) • x = (intSignChar g : ℤ) • x) :
    x = 0 := by
  have hg₀ : intSignChar (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
    intro h
    have hv : (intSignChar (Multiplicative.ofAdd (1 : ZMod 2)) : ℤ) = 1 :=
      congr_arg Units.val h
    rw [intSignChar_ofAdd_one] at hv
    omega
  exact @eq_zero_of_trivial_action_of_char_ne_one
    ℤ (Multiplicative (ZMod 2)) (TrivialGroupModule ℤ (Multiplicative (ZMod 2)))
    _ _ _ _ instModuleRingTrivialGroupModule instIsTorsionFreeTrivialGroupModule _
    isTrivialGroupAction_int_c2 _ _ hg₀ x heig

/-- Helper showing that `modCharCoinvariants (Ideal.span {(p : ℤ)}) 1` of the trivial `ℤ[C₂]`-module
is `Nontrivial` whenever `2 ≤ p`. -/
theorem nontrivial_modCharCoinvariants_trivial_int {p : ℕ} (hp : (2 : ℤ) ≤ p) :
    Nontrivial
      (modCharCoinvariants (Ideal.span {(p : ℤ)})
        (1 : Multiplicative (ZMod 2) →* ℤˣ)
        (TrivialGroupModule ℤ (Multiplicative (ZMod 2)))) := by
  let 𝔪 : Ideal ℤ := Ideal.span {(p : ℤ)}
  let χ₀ : Multiplicative (ZMod 2) →* ℤˣ := 1
  let toRingLin : TrivialGroupModule ℤ (Multiplicative (ZMod 2)) →ₗ[ℤ] ℤ :=
    { toFun := TrivialGroupModule.toRing
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : TrivialGroupModule ℤ (Multiplicative (ZMod 2)) →ₗ[ℤ] ℤ ⧸ 𝔪 :=
    (Ideal.Quotient.mkₐ ℤ 𝔪).toLinearMap.comp toRingLin
  have hker :
      (modAugIdeal 𝔪 χ₀ •
        (⊤ : Submodule (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))
          (TrivialGroupModule ℤ (Multiplicative (ZMod 2))))).restrictScalars ℤ ≤
        LinearMap.ker f := by
    intro x hx
    have hx' : x ∈ modAugIdeal 𝔪 χ₀ •
      (⊤ : Submodule (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))
        (TrivialGroupModule ℤ (Multiplicative (ZMod 2)))) := hx
    refine Submodule.smul_induction_on hx' ?_ ?_
    · intro a ha y _
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk 𝔪 (trivialAug a * TrivialGroupModule.toRing y) = 0
      have ha' : trivialAug a ∈ 𝔪 := (mem_modAugIdeal_iff 𝔪 χ₀ a).mp ha
      rw [map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr ha', zero_mul]
    · intro u v hu hv
      exact Submodule.add_mem _ hu hv
  let π :
      modCharCoinvariants 𝔪 χ₀ (TrivialGroupModule ℤ (Multiplicative (ZMod 2))) →ₗ[ℤ] ℤ ⧸ 𝔪 :=
    Submodule.liftQ _ f hker
  refine ⟨⟨modCharCoinvariantsMk 𝔪 χ₀
    (TrivialGroupModule.ofRing 1 : TrivialGroupModule ℤ (Multiplicative (ZMod 2))), 0, ?_⟩⟩
  intro heq
  have hπ :
      π (modCharCoinvariantsMk 𝔪 χ₀
        (TrivialGroupModule.ofRing 1 : TrivialGroupModule ℤ (Multiplicative (ZMod 2)))) = π 0 :=
    congr_arg π heq
  rw [map_zero] at hπ
  change Ideal.Quotient.mk 𝔪 (1 : ℤ) = 0 at hπ
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hπ
  rcases hπ with ⟨c, hc⟩
  have hdiv : (p : ℤ) ∣ 1 := ⟨c, hc⟩
  have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdiv
  omega

/-- **Sharpness 1a (Collapse of `intSignChar` Coinvariants Mod `3` on `TrivialGroupModule`)**: when
`3 ∤ |Δ| = 2`, the mod-`(3)` `intSignChar`-coinvariant module of
`TrivialGroupModule ℤ (Multiplicative (ZMod 2))` is `Subsingleton` (`0`). -/
theorem subsingleton_modCharCoinvariants_intSignChar_span_three :
    Subsingleton
      (modCharCoinvariants (Ideal.span {(3 : ℤ)}) intSignChar
        (TrivialGroupModule ℤ (Multiplicative (ZMod 2)))) := by
  let 𝔪 : Ideal ℤ := Ideal.span {(3 : ℤ)}
  let I := modAugIdeal 𝔪 intSignChar
  refine Subsingleton.intro ?_
  intro q₁ q₂
  have hkill :
      ∀ q : modCharCoinvariants 𝔪 intSignChar
        (TrivialGroupModule ℤ (Multiplicative (ZMod 2))), q = 0 := by
    intro q
    rcases modCharCoinvariantsMk_surjective 𝔪 intSignChar q with ⟨x, rfl⟩
    apply (modCharCoinvariantsMk_eq_zero_iff 𝔪 intSignChar x).mpr
    let a₃ : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) :=
      MonoidAlgebra.single 1 (3 : ℤ)
    let a₂ : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) :=
      augGenerator intSignChar (Multiplicative.ofAdd (1 : ZMod 2))
    have ha₃ : a₃ ∈ I :=
      (single_one_mem_modAugIdeal_iff 𝔪 intSignChar 3).mpr (Ideal.subset_span rfl)
    have ha₂ : a₂ ∈ I :=
      augIdeal_le_modAugIdeal 𝔪 intSignChar (augGenerator_mem_augIdeal intSignChar _)
    have hdiff : a₃ - a₂ ∈ I := Ideal.sub_mem I ha₃ ha₂
    have hmem :
        (a₃ - a₂) • x ∈
          I • (⊤ : Submodule (MonoidAlgebra ℤ (Multiplicative (ZMod 2)))
            (TrivialGroupModule ℤ (Multiplicative (ZMod 2)))) :=
      Submodule.smul_mem_smul hdiff trivial
    have hact : (a₃ - a₂) • x = x := by
      change (trivialAug (a₃ - a₂) : ℤ) • x = x
      have hval : (trivialAug (a₃ - a₂) : ℤ) = 1 := by
        unfold a₃ a₂
        rw [augGenerator_def, map_sub, map_sub, trivialAug_single, trivialAug_single,
          trivialAug_single, intSignChar_ofAdd_one]
        ring
      rw [hval, one_smul]
    rwa [hact] at hmem
  rw [hkill q₁, hkill q₂]

/-- **Sharpness 1b (Non-Vanishing of Trivial-Character Coinvariants Mod `3`)**: on the same module
`TrivialGroupModule ℤ (Multiplicative (ZMod 2))`, `modCharCoinvariants (Ideal.span {3}) 1` is
`Nontrivial`, proving that `modCharCoinvariantsEquiv` fails when `ℓ ∤ |Δ|`. -/
theorem nontrivial_modCharCoinvariants_trivial_span_three :
    Nontrivial
      (modCharCoinvariants (Ideal.span {(3 : ℤ)})
        (1 : Multiplicative (ZMod 2) →* ℤˣ)
        (TrivialGroupModule ℤ (Multiplicative (ZMod 2)))) :=
  nontrivial_modCharCoinvariants_trivial_int (p := 3) (by omega)

/-- **Sharpness 2 (Necessity of Freeness over `R[Δ]` for Characteristic-`0` Lifting)**: even when
`IsPGroup 2 (Multiplicative (ZMod 2))` holds at `ℓ = 2`, on the non-free `ℤ[C₂]`-module
`TrivialGroupModule ℤ (Multiplicative (ZMod 2))` the mod-`(2)` `intSignChar`-coinvariants are
`Nontrivial`, whereas over `ℚ` the characteristic-`0` `ℚ`-sign-coinvariants vanish
(`Subsingleton`). -/
theorem nontrivial_mod_two_and_subsingleton_rat_sign_coinvariants :
    Nontrivial
      (modCharCoinvariants (Ideal.span {(2 : ℤ)}) intSignChar
        (TrivialGroupModule ℤ (Multiplicative (ZMod 2)))) ∧
    Subsingleton
      (charCoinvariants ((Units.map (Int.castRingHom ℚ).toMonoidHom).comp intSignChar)
        (TrivialGroupModule ℚ (Multiplicative (ZMod 2)))) := by
  let _ : (Ideal.span {(2 : ℤ)}).IsMaximal := isMaximal_span_two_int
  let _ : CharP (ℤ ⧸ Ideal.span {(2 : ℤ)}) 2 := charP_quotient_span_two_int
  constructor
  · let _ :
        Nontrivial
          (modCharCoinvariants (Ideal.span {(2 : ℤ)})
            (1 : Multiplicative (ZMod 2) →* ℤˣ)
            (TrivialGroupModule ℤ (Multiplicative (ZMod 2)))) :=
      nontrivial_modCharCoinvariants_trivial_int (p := 2) (by omega)
    exact (modCharCoinvariantsEquiv
      (M := TrivialGroupModule ℤ (Multiplicative (ZMod 2)))
      (Ideal.span {(2 : ℤ)}) isPGroup_mult_zmod2 intSignChar 1).toEquiv.nontrivial
  · let χℚ : Multiplicative (ZMod 2) →* ℚˣ :=
      (Units.map (Int.castRingHom ℚ).toMonoidHom).comp intSignChar
    have hχℚ : χℚ ≠ 1 := by
      intro h
      have hv : (χℚ (Multiplicative.ofAdd (1 : ZMod 2)) : ℚ) = 1 := by
        rw [h, MonoidHom.one_apply, Units.val_one]
      have hm1 : (χℚ (Multiplicative.ofAdd (1 : ZMod 2)) : ℚ) = -1 := by
        change ((Int.castRingHom ℚ) (intSignChar (Multiplicative.ofAdd (1 : ZMod 2)) : ℤ)) = -1
        rw [intSignChar_ofAdd_one, map_neg, map_one]
      rw [hm1] at hv
      norm_num at hv
    exact subsingleton_coinvariants_of_trivial_action_field
      (isTrivialGroupAction_trivialGroupModule ℚ (Multiplicative (ZMod 2))) hχℚ

end ConcreteHeckeAndSharpness

end NumberTheory.GaloisRepresentations.GroupRingSwitch

end
