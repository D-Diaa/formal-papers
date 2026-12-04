module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs
public import Mathlib.FieldTheory.Galois.Profinite
public import TauCeti.Algebra.Module.Lattice

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.FinCases

/-!
# Serre–Carayol Compact-Group Lattice Stabilization over Adic DVR Completions

For a number field `K`, a height-one prime `𝔭` of `𝓞 K`, and any compact topological group `G`,
every entrywise continuous representation `ρ : G →* GL (Fin 2) (𝔭.adicCompletion K)` stabilizes a
free rank-`2` full `𝔭.adicCompletionIntegers K`-lattice in `Fin 2 → 𝔭.adicCompletion K`, and is
therefore conjugate in `GL (Fin 2) (𝔭.adicCompletion K)` to `intLatticePushforward 𝔭 ρ₀` for an
entrywise continuous integral lattice representation
`ρ₀ : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K)` with identical kernel, Frobenius traces, and
determinants. Specializing to the profinite Krull group `Gal(ℚ̄/ℚ)` reduces integral
`GL₂(𝒪_{K, 𝔭})` Galois realization to rational `GL₂(K_𝔭)` realization, while an explicit
uniformizer-hyperbolic representation of `Multiplicative ℤ` proves that compactness of `G` is
indispensable.

## Main definitions

* `DvrCompactLattice.conjGL2Rep`: conjugation of a `GL₂` group representation by an invertible
  `2 × 2` matrix `P`.
* `DvrCompactLattice.diagonalZPowersRep`: cyclic hyperbolic representation
  `Multiplicative ℤ →* GL (Fin 2) R` sending `ofAdd 1` to `diag(u⁻¹, u)`.

## Main results

* `DvrCompactLattice.exists_stable_fullLattice_adicCompletionIntegers`:
  every entrywise continuous `G →* GL₂(K_𝔭)` on a compact space `G` stabilizes a full
  `𝒪_{K, 𝔭}`-lattice in `K_𝔭²`.
* `DvrCompactLattice.exists_conjugate_intLatticePushforward`:
  every entrywise continuous `G →* GL₂(K_𝔭)` on a compact space `G` is `GL₂(K_𝔭)`-conjugate to an
  entrywise continuous `intLatticePushforward 𝔭 ρ₀` preserving kernel, trace, and determinant.
* `DvrCompactLattice.exists_galois_intLattice_of_adicCompletion`:
  profinite `Gal(ℚ̄/ℚ)` specialization reducing integral `GL₂(𝒪_{K, 𝔭})` realization to `GL₂(K_𝔭)`.
* `DvrCompactLattice.exists_not_conjugate_intLatticePushforward_of_discrete_int`:
  compactness of `G` cannot be omitted over `Multiplicative ℤ`.

## References

* J.-P. Serre, *Abelian ℓ-Adic Representations and Elliptic Curves*, W. A. Benjamin (1968), Ch. I.
* H. Carayol, *Formes modulaires et représentations galoisiennes à valeurs dans un anneau local
  complet*, Contemp. Math. **165**, AMS (1994), 213–237.
* K. A. Ribet, *Galois representations attached to eigenforms with Nebentypus*, Lecture Notes in
  Math. **601**, Springer (1977), §2.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open PaperLib.GaloisRepresentation.ModularNewform
open scoped MatrixGroups NumberField

namespace PaperLib.GaloisRepresentation.ModularNewform.DvrCompactLattice

/-! ### 1. Matrix Conjugation of `GL₂` Representations and Invariant Preservation -/

/-- Conjugation of a `2`-dimensional representation `ρ : G →* GL (Fin 2) R` by `P : GL (Fin 2) R`,
sending `g` to `P * ρ g * P⁻¹`. -/
@[expose]
def conjGL2Rep {R G : Type*} [CommRing R] [Group G]
    (P : GL (Fin 2) R) (ρ : G →* GL (Fin 2) R) : G →* GL (Fin 2) R :=
  (MulAut.conj P).toMonoidHom.comp ρ

/-- Explicit formula `conjGL2Rep P ρ g = P * ρ g * P⁻¹`. -/
@[simp]
theorem conjGL2Rep_apply {R G : Type*} [CommRing R] [Group G]
    (P : GL (Fin 2) R) (ρ : G →* GL (Fin 2) R) (g : G) :
    conjGL2Rep P ρ g = P * ρ g * P⁻¹ :=
  rfl

/-- Conjugation by `1 : GL (Fin 2) ℤ` fixes the trivial `GL₂(ℤ)` representation of `ℤˣ`. -/
theorem conjGL2Rep_one_trivial :
    conjGL2Rep (1 : GL (Fin 2) ℤ) (1 : ℤˣ →* GL (Fin 2) ℤ) = 1 := by
  ext _ i j
  simp [conjGL2Rep]

private theorem continuous_matrix_mul_const_left {R X : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [TopologicalSpace X] (A : Matrix (Fin 2) (Fin 2) R)
    {f : X → Matrix (Fin 2) (Fin 2) R} (hf : Continuous f) :
    Continuous (fun x ↦ A * f x) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hentry : (fun x ↦ (A * f x) i j) =
      fun x ↦ A i 0 * f x 0 j + A i 1 * f x 1 j := by
    funext x
    exact Fin.sum_univ_two fun k ↦ A i k * f x k j
  rw [hentry]
  exact (continuous_const.mul ((continuous_apply j).comp ((continuous_apply 0).comp hf))).add
    (continuous_const.mul ((continuous_apply j).comp ((continuous_apply 1).comp hf)))

private theorem continuous_matrix_mul_const_right {R X : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [TopologicalSpace X] (B : Matrix (Fin 2) (Fin 2) R)
    {f : X → Matrix (Fin 2) (Fin 2) R} (hf : Continuous f) :
    Continuous (fun x ↦ f x * B) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hentry : (fun x ↦ (f x * B) i j) =
      fun x ↦ f x i 0 * B 0 j + f x i 1 * B 1 j := by
    funext x
    exact Fin.sum_univ_two fun k ↦ f x i k * B k j
  rw [hentry]
  exact (((continuous_apply 0).comp ((continuous_apply i).comp hf)).mul continuous_const).add
    (((continuous_apply 1).comp ((continuous_apply i).comp hf)).mul continuous_const)

/-- Entrywise continuity is preserved under `conjGL2Rep P` over any topological ring `R`. -/
theorem continuous_conjGL2Rep {R G : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Group G] [TopologicalSpace G]
    (P : GL (Fin 2) R) {ρ : G →* GL (Fin 2) R}
    (hcont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) R))) :
    Continuous (fun g ↦ (conjGL2Rep P ρ g : Matrix (Fin 2) (Fin 2) R)) := by
  have heq : (fun g ↦ (conjGL2Rep P ρ g : Matrix (Fin 2) (Fin 2) R)) =
      fun g ↦ ((P : Matrix (Fin 2) (Fin 2) R) * (ρ g : Matrix (Fin 2) (Fin 2) R)) *
        ((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
    funext _
    rfl
  rw [heq]
  exact continuous_matrix_mul_const_right ((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
    (continuous_matrix_mul_const_left (P : Matrix (Fin 2) (Fin 2) R) hcont)

/-- Conjugation by `P : GL (Fin 2) R` preserves the representation kernel exactly. -/
theorem ker_conjGL2Rep_eq {R G : Type*} [CommRing R] [Group G]
    (P : GL (Fin 2) R) (ρ : G →* GL (Fin 2) R) :
    (conjGL2Rep P ρ).ker = ρ.ker := by
  ext _
  simp [conjGL2Rep]

/-- Matrix trace is invariant under `conjGL2Rep P`. -/
theorem trace_conjGL2Rep {R G : Type*} [CommRing R] [Group G]
    (P : GL (Fin 2) R) (ρ : G →* GL (Fin 2) R) (g : G) :
    Matrix.trace (conjGL2Rep P ρ g : Matrix (Fin 2) (Fin 2) R) =
      Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) R) := by
  change Matrix.trace ((P : Matrix (Fin 2) (Fin 2) R) * (ρ g : Matrix (Fin 2) (Fin 2) R) *
    ((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) =
    Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) R)
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Matrix determinant is invariant under `conjGL2Rep P`. -/
theorem det_conjGL2Rep {R G : Type*} [CommRing R] [Group G]
    (P : GL (Fin 2) R) (ρ : G →* GL (Fin 2) R) (g : G) :
    Matrix.det (conjGL2Rep P ρ g : Matrix (Fin 2) (Fin 2) R) =
      Matrix.det (ρ g : Matrix (Fin 2) (Fin 2) R) := by
  change Matrix.det ((P : Matrix (Fin 2) (Fin 2) R) * (ρ g : Matrix (Fin 2) (Fin 2) R) *
    ((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) =
    Matrix.det (ρ g : Matrix (Fin 2) (Fin 2) R)
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.mul_inv,
    Matrix.det_one, one_mul]

/-! ### 2. Compact-Group Stable Full Lattice Construction over `𝔭.adicCompletionIntegers K` -/

private theorem mem_span_pi_basisFun_adicCompletionIntegers {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K))
    {v : Fin 2 → 𝔭.adicCompletion K}
    (hv : ∀ i : Fin 2, v i ∈ 𝔭.adicCompletionIntegers K) :
    v ∈ Submodule.span (𝔭.adicCompletionIntegers K)
      (Set.range (Pi.basisFun (𝔭.adicCompletion K) (Fin 2))) := by
  let R := 𝔭.adicCompletionIntegers K
  let b₀ := Pi.basisFun (𝔭.adicCompletion K) (Fin 2)
  let c₀ : R := ⟨v 0, hv 0⟩
  let c₁ : R := ⟨v 1, hv 1⟩
  have hdecomp : v = c₀ • b₀ 0 + c₁ • b₀ 1 := by
    ext i
    fin_cases i
    · simp [c₀, c₁, b₀, Algebra.smul_def]
    · simp [c₀, c₁, b₀, Algebra.smul_def]
  rw [hdecomp]
  exact add_mem
    (Submodule.smul_mem _ c₀ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ c₁ (Submodule.subset_span ⟨1, rfl⟩))

/-- Every entrywise continuous `G →* GL (Fin 2) (𝔭.adicCompletion K)` on a compact space `G`
stabilizes a full `𝔭.adicCompletionIntegers K`-lattice in `Fin 2 → 𝔭.adicCompletion K`. -/
theorem exists_stable_fullLattice_adicCompletionIntegers {K G : Type*} [Field K] [NumberField K]
    [Group G] [TopologicalSpace G] [CompactSpace G]
    (𝔭 : HeightOneSpectrum (𝓞 K))
    {ρ : G →* GL (Fin 2) (𝔭.adicCompletion K)}
    (hcont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K)))) :
    ∃ L : Submodule (𝔭.adicCompletionIntegers K) (Fin 2 → 𝔭.adicCompletion K),
      L.IsFullLattice (𝔭.adicCompletion K) ∧
      ∀ (g : G) (v : Fin 2 → 𝔭.adicCompletion K), v ∈ L →
        (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K)) *ᵥ v ∈ L := by
  let F := 𝔭.adicCompletion K
  let R := 𝔭.adicCompletionIntegers K
  let b₀ : Module.Basis (Fin 2) F (Fin 2 → F) := Pi.basisFun F (Fin 2)
  let L₀ : Submodule R (Fin 2 → F) := Submodule.span R (Set.range b₀)
  have _ : L₀.IsFullLattice F :=
    Submodule.isFullLattice_span (Set.finite_range b₀) b₀.span_eq
  let r : G → (Fin 2 → F) →ₗ[R] (Fin 2 → F) :=
    fun g ↦ (Matrix.mulVecLin (ρ g : Matrix (Fin 2) (Fin 2) F)).restrictScalars R
  have hr_one : r 1 = LinearMap.id := by
    ext _ _
    simp [r, map_one]
  have hr_mul : ∀ g h : G, r (g * h) = (r g).comp (r h) := by
    intro g h
    ext _ _
    simp [r, map_mul]
  let W : G → Set G := fun g ↦
    ⋂ i : Fin 2, ⋂ j : Fin 2,
      (fun h : G ↦ (((ρ g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (ρ h : Matrix (Fin 2) (Fin 2) F)) i j) ⁻¹' (R : Set F)
  have hW_open : ∀ g : G, IsOpen (W g) := by
    intro g
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    have hmul_cont : Continuous (fun h : G ↦
        (((ρ g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          (ρ h : Matrix (Fin 2) (Fin 2) F))) :=
      continuous_matrix_mul_const_left ((ρ g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) hcont
    exact (Valued.isOpen_valuationSubring F).preimage
      ((continuous_apply j).comp ((continuous_apply i).comp hmul_cont))
  have hW_self : ∀ g : G, g ∈ W g := by
    intro g
    refine Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦ ?_
    change (((ρ g⁻¹ * ρ g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j) ∈ R
    rw [← map_mul, inv_mul_cancel, map_one]
    fin_cases i
    · fin_cases j
      · exact R.one_mem
      · exact R.zero_mem
    · fin_cases j
      · exact R.zero_mem
      · exact R.one_mem
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW_open
    fun g _ ↦ Set.mem_iUnion.mpr ⟨g, hW_self g⟩
  have hmap_le : ∀ h : G, L₀.map (r h) ≤ ⨆ g ∈ t, L₀.map (r g) := by
    intro h
    obtain ⟨g, hg, hh⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ h))
    have hL₀ : L₀.map (r (g⁻¹ * h)) ≤ L₀ := by
      rw [Submodule.map_span_le]
      rintro _ ⟨j, rfl⟩
      refine mem_span_pi_basisFun_adicCompletionIntegers 𝔭 fun i ↦ ?_
      have hij : (((ρ g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          (ρ h : Matrix (Fin 2) (Fin 2) F)) i j ∈ R :=
        Set.mem_iInter.mp (Set.mem_iInter.mp hh i) j
      have hval : (r (g⁻¹ * h) (b₀ j)) i =
          (((ρ g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
            (ρ h : Matrix (Fin 2) (Fin 2) F)) i j := by
        have hgh : (ρ (g⁻¹ * h) : Matrix (Fin 2) (Fin 2) F) =
            ((ρ g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
              (ρ h : Matrix (Fin 2) (Fin 2) F) := by
          rw [map_mul]
          rfl
        dsimp only [r, b₀]
        rw [LinearMap.restrictScalars_apply, Matrix.mulVecLin_apply, Pi.basisFun_apply, hgh,
          Matrix.mulVec_single_one]
        rfl
      rwa [hval]
    calc
      L₀.map (r h) = (L₀.map (r (g⁻¹ * h))).map (r g) := by
        rw [← Submodule.map_comp, ← hr_mul, mul_inv_cancel_left]
      _ ≤ L₀.map (r g) := Submodule.map_mono hL₀
      _ ≤ ⨆ g' ∈ t, L₀.map (r g') := le_iSup₂_of_le g hg le_rfl
  let L : Submodule R (Fin 2 → F) := ⨆ h : G, L₀.map (r h)
  have hL₀L : L₀ ≤ L := by
    refine le_iSup_of_le 1 ?_
    rw [hr_one, Submodule.map_id]
  have hL_eq : L = ⨆ g ∈ t, L₀.map (r g) :=
    le_antisymm (iSup_le hmap_le) (iSup₂_le fun g _ ↦ le_iSup_of_le g le_rfl)
  have hfg : L.FG := by
    rw [hL_eq]
    exact Submodule.fg_biSup t _ fun g _ ↦ (Submodule.IsLattice.fg F L₀).map (r g)
  refine ⟨L, Submodule.IsFullLattice.of_le_of_fg F hL₀L hfg, fun g _ hv ↦ ?_⟩
  have hstab : L ≤ L.comap (r g) := by
    refine iSup_le fun h ↦ ?_
    rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp, ← hr_mul]
    exact le_iSup_of_le (g * h) le_rfl
  exact hstab hv

/-! ### 3. Basis Extraction and `GL₂(K_𝔭)` Conjugacy to `intLatticePushforward` -/

/-- **Serre–Carayol DVR Lattice Stabilization**: for any compact topological space and group `G`,
every entrywise continuous representation `ρ : G →* GL (Fin 2) (𝔭.adicCompletion K)` is conjugate
by some `P : GL (Fin 2) (𝔭.adicCompletion K)` to `intLatticePushforward 𝔭 ρ₀` for an entrywise
continuous integral lattice representation `ρ₀ : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K)`
preserving kernel, trace, and determinant. -/
theorem exists_conjugate_intLatticePushforward {K G : Type*} [Field K] [NumberField K]
    [Group G] [TopologicalSpace G] [CompactSpace G]
    (𝔭 : HeightOneSpectrum (𝓞 K))
    {ρ : G →* GL (Fin 2) (𝔭.adicCompletion K)}
    (hcont : Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K)))) :
    ∃ (P : GL (Fin 2) (𝔭.adicCompletion K))
      (ρ₀ : G →* GL (Fin 2) (𝔭.adicCompletionIntegers K)),
      Continuous (fun g ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K))) ∧
      conjGL2Rep P (intLatticePushforward 𝔭 ρ₀) = ρ ∧
      ρ₀.ker = ρ.ker ∧
      (∀ g : G,
        ((Matrix.trace (ρ₀ g :
            Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K)) :
              𝔭.adicCompletionIntegers K) : 𝔭.adicCompletion K) =
          Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))) ∧
      ∀ g : G,
        ((Matrix.det (ρ₀ g :
            Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K)) :
              𝔭.adicCompletionIntegers K) : 𝔭.adicCompletion K) =
          Matrix.det (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K)) := by
  let F := 𝔭.adicCompletion K
  let R := 𝔭.adicCompletionIntegers K
  obtain ⟨L, hfull, hstab⟩ := exists_stable_fullLattice_adicCompletionIntegers 𝔭 hcont
  have _ : L.IsFullLattice F := hfull
  have _ : Module.Free R L := Submodule.IsLattice.free F L
  have _ : Module.Finite R L := Submodule.IsLattice.finite F L
  have hrank : Module.finrank R L = Fintype.card (Fin 2) := by
    rw [Submodule.finrank_eq_finrank F L (Submodule.IsFullLattice.span_eq_top (A := F) (M := L)),
      Module.finrank_eq_card_basis (Pi.basisFun F (Fin 2))]
  let b : Module.Basis (Fin 2) R L :=
    (Module.finBasisOfFinrankEq R L hrank).reindex (Fintype.equivFin (Fin 2)).symm
  let bF : Module.Basis (Fin 2) F (Fin 2 → F) := b.extendOfIsFullLattice F
  let P : GL (Fin 2) F :=
    Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv bF.equivFun.symm)
  have hP_mulVec : ∀ w : Fin 2 → F, (P : Matrix (Fin 2) (Fin 2) F) *ᵥ w = bF.equivFun.symm w := by
    intro w
    change (Matrix.GeneralLinearGroup.toLin P).1 w = bF.equivFun.symm w
    simp [P]
  let eL : G → L ≃ₗ[R] L := fun g ↦
    { toFun := fun x ↦ ⟨(ρ g : Matrix (Fin 2) (Fin 2) F) *ᵥ x.1, hstab g x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (by
        change (ρ g : Matrix (Fin 2) (Fin 2) F) *ᵥ ((c : F) • x.1) =
          (c : F) • ((ρ g : Matrix (Fin 2) (Fin 2) F) *ᵥ x.1)
        exact Matrix.mulVec_smul _ (c : F) x.1)
      invFun := fun x ↦ ⟨((ρ g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ x.1,
        hstab g⁻¹ x.1 x.2⟩
      left_inv := fun x ↦ Subtype.ext (by
        change ((ρ g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ
          ((ρ g : Matrix (Fin 2) (Fin 2) F) *ᵥ x.1) = x.1
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, Matrix.one_mulVec])
      right_inv := fun x ↦ Subtype.ext (by
        change (ρ g : Matrix (Fin 2) (Fin 2) F) *ᵥ
          (((ρ g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ x.1) = x.1
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
          Units.val_one, Matrix.one_mulVec]) }
  let ρL : G →* LinearMap.GeneralLinearGroup R L :=
    { toFun := fun g ↦ LinearMap.GeneralLinearGroup.ofLinearEquiv (eL g)
      map_one' := by
        refine Units.ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
        change ((ρ 1 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ x.1 = x.1
        rw [map_one, Units.val_one, Matrix.one_mulVec]
      map_mul' := fun g h ↦ by
        refine Units.ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
        change ((ρ (g * h) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ x.1 =
          (ρ g : Matrix (Fin 2) (Fin 2) F) *ᵥ ((ρ h : Matrix (Fin 2) (Fin 2) F) *ᵥ x.1)
        rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec] }
  let ρ₀ : G →* GL (Fin 2) R := (Matrix.GeneralLinearGroup.toLin' b).symm.toMonoidHom.comp ρL
  have hintertwine : ∀ g : G, P * intLatticePushforward 𝔭 ρ₀ g = ρ g * P := by
    intro g
    refine Units.ext (Matrix.ext_of_mulVec_single fun j ↦ ?_)
    have hcol_rhs :
        (((ρ g * P : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ Pi.single j (1 : F)) =
          ((eL g (b j) : L) : Fin 2 → F) := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, hP_mulVec]
      have hsingle : bF.equivFun.symm (Pi.single j (1 : F)) = bF j := by
        rw [Module.Basis.equivFun_symm_apply]
        simp [Pi.single_apply]
      rw [hsingle, Module.Basis.extendOfIsFullLattice_apply]
      rfl
    have hcol_lhs :
        (((P * intLatticePushforward 𝔭 ρ₀ g : GL (Fin 2) F) :
            Matrix (Fin 2) (Fin 2) F) *ᵥ Pi.single j (1 : F)) =
          ((eL g (b j) : L) : Fin 2 → F) := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, hP_mulVec, Module.Basis.equivFun_symm_apply]
      have hlin : (Matrix.GeneralLinearGroup.toLin' b (ρ₀ g)).toLinearEquiv (b j) =
          eL g (b j) := by
        change (Matrix.GeneralLinearGroup.toLin' b
          ((Matrix.GeneralLinearGroup.toLin' b).symm (ρL g))).toLinearEquiv (b j) = eL g (b j)
        rw [MulEquiv.apply_symm_apply]
        rfl
      have hcomb := Matrix.GeneralLinearGroup.toLin'_apply b (ρ₀ g) (b j)
      rw [hlin, Module.Basis.repr_self] at hcomb
      have hexp : ((eL g (b j) : L) : Fin 2 → F) =
          ∑ i : Fin 2, (((((ρ₀ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *ᵥ
            (Finsupp.single j (1 : R) : Fin 2 → R)) i : R) : F) • bF i := by
        rw [congrArg Subtype.val hcomb, Fintype.linearCombination_apply, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Submodule.coe_smul_of_tower, ← Module.Basis.extendOfIsFullLattice_apply F b i]
        rfl
      rw [hexp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvec_eq :
          (((intLatticePushforward 𝔭 ρ₀ g : GL (Fin 2) F) :
              Matrix (Fin 2) (Fin 2) F) *ᵥ Pi.single j (1 : F)) i =
            (((((ρ₀ g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *ᵥ
              (Finsupp.single j (1 : R) : Fin 2 → R)) i : R) : F) := by
        rw [Finsupp.single_eq_pi_single, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
        rfl
      rw [hvec_eq]
    exact hcol_lhs.trans hcol_rhs.symm
  have hconj : conjGL2Rep P (intLatticePushforward 𝔭 ρ₀) = ρ := by
    refine MonoidHom.ext fun g ↦ ?_
    change P * intLatticePushforward 𝔭 ρ₀ g * P⁻¹ = ρ g
    rw [hintertwine g, mul_inv_cancel_right]
  have hcont₀ : Continuous (fun g ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) R)) := by
    have hpush_eq : ∀ g : G, intLatticePushforward 𝔭 ρ₀ g = conjGL2Rep P⁻¹ ρ g := by
      intro g
      calc
        intLatticePushforward 𝔭 ρ₀ g = P⁻¹ * (P * intLatticePushforward 𝔭 ρ₀ g) := by
          rw [inv_mul_cancel_left]
        _ = P⁻¹ * (ρ g * P) := by rw [hintertwine g]
        _ = conjGL2Rep P⁻¹ ρ g := by simp [conjGL2Rep, mul_assoc]
    have hpush_cont : Continuous (fun g ↦
        (intLatticePushforward 𝔭 ρ₀ g : Matrix (Fin 2) (Fin 2) F)) := by
      have hfn : (fun g ↦ (intLatticePushforward 𝔭 ρ₀ g : Matrix (Fin 2) (Fin 2) F)) =
          fun g ↦ (conjGL2Rep P⁻¹ ρ g : Matrix (Fin 2) (Fin 2) F) := by
        funext g
        exact congrArg Units.val (hpush_eq g)
      rw [hfn]
      exact continuous_conjGL2Rep P⁻¹ hcont
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hentry_cont : Continuous (fun g ↦
        ((intLatticePushforward 𝔭 ρ₀ g : Matrix (Fin 2) (Fin 2) F) i j)) :=
      (continuous_apply j).comp ((continuous_apply i).comp hpush_cont)
    have hsub : (fun g ↦ (ρ₀ g : Matrix (Fin 2) (Fin 2) R) i j) =
        fun g ↦ (⟨((intLatticePushforward 𝔭 ρ₀ g : Matrix (Fin 2) (Fin 2) F) i j),
          ((ρ₀ g : Matrix (Fin 2) (Fin 2) R) i j).2⟩ : R) := by
      funext _
      rfl
    rw [hsub]
    exact Continuous.subtype_mk hentry_cont fun g ↦ ((ρ₀ g : Matrix (Fin 2) (Fin 2) R) i j).2
  have hker : ρ₀.ker = ρ.ker := by
    rw [← ker_intLatticePushforward_eq 𝔭 ρ₀, ← ker_conjGL2Rep_eq P (intLatticePushforward 𝔭 ρ₀),
      hconj]
  have htr : ∀ g : G,
      ((Matrix.trace (ρ₀ g : Matrix (Fin 2) (Fin 2) R) : R) : F) =
        Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) F) := by
    intro g
    rw [← trace_intLatticePushforward 𝔭 ρ₀ g,
      ← trace_conjGL2Rep P (intLatticePushforward 𝔭 ρ₀) g, hconj]
  have hdet : ∀ g : G,
      ((Matrix.det (ρ₀ g : Matrix (Fin 2) (Fin 2) R) : R) : F) =
        Matrix.det (ρ g : Matrix (Fin 2) (Fin 2) F) := by
    intro g
    rw [← det_intLatticePushforward 𝔭 ρ₀ g,
      ← det_conjGL2Rep P (intLatticePushforward 𝔭 ρ₀) g, hconj]
  exact ⟨P, ρ₀, hcont₀, hconj, hker, htr, hdet⟩

/-- **Profinite Galois Lattice Reduction**: every entrywise continuous rational `𝔭`-adic Galois
representation `ρ : Gal(ℚ̄/ℚ) →* GL (Fin 2) (𝔭.adicCompletion K)` descends up to
`GL₂(K_𝔭)`-conjugacy to an entrywise continuous integral lattice representation
`ρ₀ : Gal(ℚ̄/ℚ) →* GL (Fin 2) (𝔭.adicCompletionIntegers K)` with the same kernel, traces, and
determinants. -/
theorem exists_galois_intLattice_of_adicCompletion {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K))
    {ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (𝔭.adicCompletion K)}
    (hcont : Continuous (fun σ ↦ (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K)))) :
    ∃ (P : GL (Fin 2) (𝔭.adicCompletion K))
      (ρ₀ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        GL (Fin 2) (𝔭.adicCompletionIntegers K)),
      Continuous (fun σ ↦ (ρ₀ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K))) ∧
      conjGL2Rep P (intLatticePushforward 𝔭 ρ₀) = ρ ∧
      ρ₀.ker = ρ.ker ∧
      (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        ((Matrix.trace (ρ₀ σ :
            Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K)) :
              𝔭.adicCompletionIntegers K) : 𝔭.adicCompletion K) =
          Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))) ∧
      ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
        ((Matrix.det (ρ₀ σ :
            Matrix (Fin 2) (Fin 2) (𝔭.adicCompletionIntegers K)) :
              𝔭.adicCompletionIntegers K) : 𝔭.adicCompletion K) =
          Matrix.det (ρ σ : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K)) :=
  exists_conjugate_intLatticePushforward 𝔭 hcont

/-! ### 4. Necessity of Compactness: Uniformizer-Hyperbolic `Multiplicative ℤ` Counterexample -/

/-- Hyperbolic cyclic representation `Multiplicative ℤ →* GL (Fin 2) R` generated by the diagonal
matrix `diag(u⁻¹, u)` for any unit `u : Rˣ`. -/
@[expose]
def diagonalZPowersRep {R : Type*} [CommRing R] (u : Rˣ) :
    Multiplicative ℤ →* GL (Fin 2) R :=
  zpowersHom (GL (Fin 2) R)
    { val := Matrix.diagonal ![((u⁻¹ : Rˣ) : R), (u : R)]
      inv := Matrix.diagonal ![(u : R), ((u⁻¹ : Rˣ) : R)]
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        fin_cases i
        · fin_cases j
          · simp
          · simp
        · fin_cases j
          · simp
          · simp
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        fin_cases i
        · fin_cases j
          · simp
          · simp
        · fin_cases j
          · simp
          · simp }

/-- Trace of `diagonalZPowersRep u (Multiplicative.ofAdd 1)` equals `u⁻¹ + u`. -/
theorem trace_diagonalZPowersRep_ofAdd_one {R : Type*} [CommRing R] (u : Rˣ) :
    Matrix.trace (diagonalZPowersRep u (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) R) =
      ((u⁻¹ : Rˣ) : R) + (u : R) := by
  simp [diagonalZPowersRep, zpowersHom_apply, Matrix.trace_diagonal, Fin.sum_univ_two]

/-- **Sharpness of `[CompactSpace G]`**: on the discrete non-compact group `Multiplicative ℤ`,
there exists an entrywise continuous representation into `GL (Fin 2) (𝔭.adicCompletion K)` that is
not `GL₂(K_𝔭)`-conjugate to `intLatticePushforward 𝔭 ρ₀` for any integral representation `ρ₀`. -/
theorem exists_not_conjugate_intLatticePushforward_of_discrete_int
    {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ∃ ρ : Multiplicative ℤ →* GL (Fin 2) (𝔭.adicCompletion K),
      Continuous (fun g ↦ (ρ g : Matrix (Fin 2) (Fin 2) (𝔭.adicCompletion K))) ∧
      ¬ ∃ (P : GL (Fin 2) (𝔭.adicCompletion K))
          (ρ₀ : Multiplicative ℤ →* GL (Fin 2) (𝔭.adicCompletionIntegers K)),
          conjGL2Rep P (intLatticePushforward 𝔭 ρ₀) = ρ := by
  let F := 𝔭.adicCompletion K
  let R := 𝔭.adicCompletionIntegers K
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖF : (ϖ : F) ≠ 0 := fun h0 ↦ hϖ.ne_zero (Subtype.ext h0)
  let u : Fˣ := Units.mk0 (ϖ : F) hϖF
  refine ⟨diagonalZPowersRep u, continuous_of_discreteTopology, ?_⟩
  rintro ⟨P, ρ₀, hconj⟩
  have htr_eq :
      Matrix.trace (diagonalZPowersRep u (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) F) =
        ((Matrix.trace (ρ₀ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) R) : R) : F) := by
    rw [← hconj, trace_conjGL2Rep, trace_intLatticePushforward]
  rw [trace_diagonalZPowersRep_ofAdd_one] at htr_eq
  have hsum_mem : ((u⁻¹ : Fˣ) : F) + (ϖ : F) ∈ R := by
    change ((u⁻¹ : Fˣ) : F) + (u : F) ∈ R
    rw [htr_eq]
    exact (Matrix.trace (ρ₀ (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) R)).2
  have hinv_mem : ((u⁻¹ : Fˣ) : F) ∈ R := by
    have hsub : (((u⁻¹ : Fˣ) : F) + (ϖ : F)) - (ϖ : F) ∈ R := R.sub_mem hsum_mem ϖ.2
    rwa [add_sub_cancel_right] at hsub
  have hisUnit : IsUnit ϖ := by
    refine IsUnit.of_mul_eq_one ⟨((u⁻¹ : Fˣ) : F), hinv_mem⟩ (Subtype.ext ?_)
    exact u.val_inv
  exact hϖ.not_isUnit hisUnit

end PaperLib.GaloisRepresentation.ModularNewform.DvrCompactLattice

end
