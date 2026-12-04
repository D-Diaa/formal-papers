module

public import PaperLib.Optimization.IntegerProgramming.PolyhedronFacetCount
public import TauCeti.Analysis.Convex.CoordinateSimplex

import Mathlib.Data.ENat.Lattice

/-!
# Polyhedral Relaxations, Relaxation Complexity, and the Discrete Standard Simplex

This module develops the general theory of polyhedral relaxations of integer point sets, relative
relaxation complexity, and the discrete standard simplex:

- **Polyhedral relaxations and relaxation complexity**:
  `IsPolyhedralRelaxation X P`, `IsRelativePolyhedralRelaxation X Y P`, `relaxationComplexity X`,
  and `relRelaxationComplexity X Y` (valued in `ℕ∞`, taking `⊤` precisely when no polyhedral
  relaxation exists), together with attainment characterizations, monotonicity in `Y`, pullback
  monotonicity along integer-preserving affine maps, coordinate-equivalence invariance, and an
  infeasibility witness (`relaxationComplexity ({0, 2} : Set (Fin 1 → ℤ)) = ⊤`).
- **Discrete standard simplex**:
  `stdDiscreteSimplex ι` ($\Delta_\iota = \{\mathbf{0}\} \cup \{\mathbf{e}_i : i \in \iota\}$),
  its linear-inequality characterization on `ι → ℤ`, affine dimension `Fintype.card ι`, relaxation
  by `TauCeti.coordinateSimplex ι` giving `relaxationComplexity (stdDiscreteSimplex ι) ≤ |ι| + 1`,
  and monotonicity of `d ↦ relaxationComplexity (stdDiscreteSimplex (Fin d))`.

## Main declarations

- `Optimization.IntegerProgramming.IsPolyhedralRelaxation`,
  `Optimization.IntegerProgramming.IsRelativePolyhedralRelaxation`,
  `Optimization.IntegerProgramming.relaxationComplexity`,
  `Optimization.IntegerProgramming.relRelaxationComplexity`,
  `Optimization.IntegerProgramming.relRelaxationComplexity_univ`,
  `Optimization.IntegerProgramming.relRelaxationComplexity_le_relaxationComplexity`,
  `Optimization.IntegerProgramming.relaxationComplexity_preimage_le`,
  `Optimization.IntegerProgramming.relaxationComplexity_equiv`,
  `Optimization.IntegerProgramming.relaxationComplexity_pair_zero_two_eq_top`.
- `Optimization.IntegerProgramming.stdDiscreteSimplex`,
  `Optimization.IntegerProgramming.mem_stdDiscreteSimplex_iff_nonneg_sum_le_one`,
  `Optimization.IntegerProgramming.affineDim_stdDiscreteSimplex`,
  `Optimization.IntegerProgramming.isPolyhedralRelaxation_coordinateSimplex`,
  `Optimization.IntegerProgramming.relaxationComplexity_stdDiscreteSimplex_le`,
  `Optimization.IntegerProgramming.monotone_relaxationComplexity_stdDiscreteSimplex`.
-/

public section

open Set

namespace Optimization.IntegerProgramming

/-! ### 1. Polyhedral relaxations and relaxation complexity -/

section Relaxations

variable {ι κ : Type*}

/-- A subset `P ⊆ (ι → ℝ)` is a **polyhedral relaxation** of `X ⊆ (ι → ℤ)` if `P` is a convex
polyhedron (`TauCeti.IsConvexPolyhedron P`) whose integer points equal `X`. -/
def IsPolyhedralRelaxation (X : Set (ι → ℤ)) (P : Set (ι → ℝ)) : Prop :=
  TauCeti.IsConvexPolyhedron P ∧ {z : ι → ℤ | Pi.intCastAddMonoidHom ι z ∈ P} = X

/-- Definitional unfolding of `IsPolyhedralRelaxation`. -/
theorem isPolyhedralRelaxation_def (X : Set (ι → ℤ)) (P : Set (ι → ℝ)) :
    IsPolyhedralRelaxation X P =
      (TauCeti.IsConvexPolyhedron P ∧ {z : ι → ℤ | Pi.intCastAddMonoidHom ι z ∈ P} = X) := by rfl

/-- Characterization of `IsPolyhedralRelaxation`. -/
@[grind =]
theorem isPolyhedralRelaxation_iff {X : Set (ι → ℤ)} {P : Set (ι → ℝ)} :
    IsPolyhedralRelaxation X P ↔
      TauCeti.IsConvexPolyhedron P ∧ {z : ι → ℤ | Pi.intCastAddMonoidHom ι z ∈ P} = X := by rfl

private lemma intCastAddMonoidHom_injective (n : Type*) :
    Function.Injective (Pi.intCastAddMonoidHom n) := by
  intro z₁ z₂ h
  ext i
  exact Int.cast_injective (congrFun h i)

/-- Equivalence between `IsPolyhedralRelaxation X P` and `P ∩ intPoints ι = intCast '' X`. -/
theorem isPolyhedralRelaxation_iff_inter_intPoints {X : Set (ι → ℤ)} {P : Set (ι → ℝ)} :
    IsPolyhedralRelaxation X P ↔
      TauCeti.IsConvexPolyhedron P ∧ P ∩ intPoints ι = Pi.intCastAddMonoidHom ι '' X := by
  rw [isPolyhedralRelaxation_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x
    simp only [mem_inter_iff, intPoints_def, mem_range, mem_image]
    constructor
    · rintro ⟨hxP, z, rfl⟩
      exact ⟨z, by rw [← h]; exact hxP, rfl⟩
    · rintro ⟨z, hzX, rfl⟩
      exact ⟨by rw [← h] at hzX; exact hzX, z, rfl⟩
  · ext z
    simp only [mem_ofPred_eq]
    constructor
    · intro hzP
      have hmem : Pi.intCastAddMonoidHom ι z ∈ P ∩ intPoints ι := ⟨hzP, z, rfl⟩
      rw [h] at hmem
      obtain ⟨w, hwX, hw⟩ := hmem
      exact intCastAddMonoidHom_injective ι hw ▸ hwX
    · intro hzX
      have hmem : Pi.intCastAddMonoidHom ι z ∈ Pi.intCastAddMonoidHom ι '' X := ⟨z, hzX, rfl⟩
      rw [← h] at hmem
      exact hmem.1

/-- A subset `P ⊆ (ι → ℝ)` is a **polyhedral relaxation of `X` relative to `Y`**
(`X, Y ⊆ (ι → ℤ)`) if `P` is a convex polyhedron containing `X` and disjoint from `Y \ X`. -/
def IsRelativePolyhedralRelaxation (X Y : Set (ι → ℤ)) (P : Set (ι → ℝ)) : Prop :=
  TauCeti.IsConvexPolyhedron P ∧
    X ⊆ {z : ι → ℤ | Pi.intCastAddMonoidHom ι z ∈ P} ∧
    Disjoint (Y \ X) {z : ι → ℤ | Pi.intCastAddMonoidHom ι z ∈ P}

/-- Definitional unfolding of `IsRelativePolyhedralRelaxation`. -/
theorem isRelativePolyhedralRelaxation_def (X Y : Set (ι → ℤ)) (P : Set (ι → ℝ)) :
    IsRelativePolyhedralRelaxation X Y P =
      (TauCeti.IsConvexPolyhedron P ∧
        X ⊆ {z : ι → ℤ | Pi.intCastAddMonoidHom ι z ∈ P} ∧
        Disjoint (Y \ X) {z : ι → ℤ | Pi.intCastAddMonoidHom ι z ∈ P}) := by rfl

/-- Characterization of `IsRelativePolyhedralRelaxation`. -/
@[grind =]
theorem isRelativePolyhedralRelaxation_iff {X Y : Set (ι → ℤ)} {P : Set (ι → ℝ)} :
    IsRelativePolyhedralRelaxation X Y P ↔
      TauCeti.IsConvexPolyhedron P ∧
        X ⊆ {z : ι → ℤ | Pi.intCastAddMonoidHom ι z ∈ P} ∧
        Disjoint (Y \ X) {z : ι → ℤ | Pi.intCastAddMonoidHom ι z ∈ P} := by rfl

/-- Relative relaxation with respect to `Set.univ` coincides with `IsPolyhedralRelaxation`. -/
@[simp]
theorem isRelativePolyhedralRelaxation_univ_iff {X : Set (ι → ℤ)} {P : Set (ι → ℝ)} :
    IsRelativePolyhedralRelaxation X Set.univ P ↔ IsPolyhedralRelaxation X P := by
  rw [isRelativePolyhedralRelaxation_iff, isPolyhedralRelaxation_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hsub, hdisj⟩ ↦ Subset.antisymm (fun z hz ↦ ?_) hsub,
    fun heq ↦ ⟨heq.symm.subset, by rw [heq]; exact disjoint_sdiff_left⟩⟩
  by_contra hzX
  exact Set.disjoint_left.mp hdisj ⟨mem_univ z, hzX⟩ hz

/-- Every polyhedral relaxation of `X` is a relative relaxation of `X` with respect to any `Y`. -/
theorem IsPolyhedralRelaxation.isRelativePolyhedralRelaxation {X : Set (ι → ℤ)} {P : Set (ι → ℝ)}
    (h : IsPolyhedralRelaxation X P) (Y : Set (ι → ℤ)) :
    IsRelativePolyhedralRelaxation X Y P :=
  ⟨h.1, h.2.symm.subset, h.2 ▸ disjoint_sdiff_left⟩

/-- Shrinking the ambient reference set `Y` preserves `IsRelativePolyhedralRelaxation`. -/
theorem IsRelativePolyhedralRelaxation.anti_right {X Y₁ Y₂ : Set (ι → ℤ)} {P : Set (ι → ℝ)}
    (h : IsRelativePolyhedralRelaxation X Y₂ P) (hY : Y₁ ⊆ Y₂) :
    IsRelativePolyhedralRelaxation X Y₁ P :=
  ⟨h.1, h.2.1, h.2.2.mono_left (sdiff_le_sdiff_right hY)⟩

/-- The **relaxation complexity** $\mathrm{rc}(X) \in \mathbb{N}_\infty$ of `X ⊆ (ι → ℤ)` is the
infimum of `polyhedronFacetCount P` over all polyhedral relaxations `P` of `X` (equal to `⊤` when
no polyhedral relaxation exists). -/
noncomputable def relaxationComplexity (X : Set (ι → ℤ)) : ℕ∞ :=
  ⨅ (P : Set (ι → ℝ)) (_ : IsPolyhedralRelaxation X P), (polyhedronFacetCount P : ℕ∞)

/-- Definitional unfolding of `relaxationComplexity`. -/
theorem relaxationComplexity_def (X : Set (ι → ℤ)) :
    relaxationComplexity X =
      ⨅ (P : Set (ι → ℝ)) (_ : IsPolyhedralRelaxation X P), (polyhedronFacetCount P : ℕ∞) := by
  rfl

/-- The **relative relaxation complexity** $\mathrm{rc}(X, Y) \in \mathbb{N}_\infty$ of `X` with
respect to `Y` is the infimum of `polyhedronFacetCount P` over all polyhedra `P` containing `X`
and disjoint from `Y \ X`. -/
noncomputable def relRelaxationComplexity (X Y : Set (ι → ℤ)) : ℕ∞ :=
  ⨅ (P : Set (ι → ℝ)) (_ : IsRelativePolyhedralRelaxation X Y P), (polyhedronFacetCount P : ℕ∞)

/-- Definitional unfolding of `relRelaxationComplexity`. -/
theorem relRelaxationComplexity_def (X Y : Set (ι → ℤ)) :
    relRelaxationComplexity X Y =
      ⨅ (P : Set (ι → ℝ)) (_ : IsRelativePolyhedralRelaxation X Y P),
        (polyhedronFacetCount P : ℕ∞) := by rfl

/-- Upper-bound characterization: `relaxationComplexity X ≤ k` iff `X` admits a polyhedral
relaxation with at most `k` facets. -/
theorem relaxationComplexity_le_natCast_iff {X : Set (ι → ℤ)} {k : ℕ} :
    relaxationComplexity X ≤ (k : ℕ∞) ↔
      ∃ P : Set (ι → ℝ), IsPolyhedralRelaxation X P ∧ polyhedronFacetCount P ≤ k := by
  rw [relaxationComplexity_def]
  constructor
  · intro hle
    have hlt : (⨅ (P : Set (ι → ℝ)) (_ : IsPolyhedralRelaxation X P),
        (polyhedronFacetCount P : ℕ∞)) < ((k + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k))
    obtain ⟨P, hltP⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hP, hltP'⟩ := iInf_lt_iff.mp hltP
    exact ⟨P, hP, Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hltP')⟩
  · rintro ⟨P, hP, hk⟩
    exact iInf₂_le_of_le P hP (WithTop.coe_le_coe.mpr hk)

/-- `relaxationComplexity X = ⊤` if and only if `X` admits no polyhedral relaxation. -/
theorem relaxationComplexity_eq_top_iff {X : Set (ι → ℤ)} :
    relaxationComplexity X = ⊤ ↔ ¬ ∃ P : Set (ι → ℝ), IsPolyhedralRelaxation X P := by
  rw [relaxationComplexity_def]
  simp [iInf_eq_top]

/-- If `relaxationComplexity X ≠ ⊤`, there exists a polyhedral relaxation attaining it. -/
theorem exists_isPolyhedralRelaxation_eq_of_ne_top {X : Set (ι → ℤ)}
    (hne : relaxationComplexity X ≠ ⊤) :
    ∃ (m : ℕ) (P : Set (ι → ℝ)),
      IsPolyhedralRelaxation X P ∧ polyhedronFacetCount P = m ∧
        relaxationComplexity X = (m : ℕ∞) := by
  have hex : ∃ m : ℕ, relaxationComplexity X = (m : ℕ∞) :=
    WithTop.ne_top_iff_exists.mp hne |>.imp fun m hm ↦ hm.symm
  obtain ⟨m, hm⟩ := hex
  obtain ⟨P, hP, hle⟩ := relaxationComplexity_le_natCast_iff.mp hm.le
  have hge : (m : ℕ∞) ≤ (polyhedronFacetCount P : ℕ∞) :=
    hm ▸ (relaxationComplexity_def X ▸ iInf₂_le P hP)
  exact ⟨m, P, hP, le_antisymm hle (WithTop.coe_le_coe.mp hge), hm⟩

/-- $\mathrm{rc}(X, \mathbb{Z}^\iota) = \mathrm{rc}(X)$. -/
@[simp]
theorem relRelaxationComplexity_univ (X : Set (ι → ℤ)) :
    relRelaxationComplexity X Set.univ = relaxationComplexity X := by
  rw [relRelaxationComplexity_def, relaxationComplexity_def]
  exact iInf_congr fun P ↦ iInf_congr_Prop (isRelativePolyhedralRelaxation_univ_iff) fun _ ↦ rfl

/-- Monotonicity of `relRelaxationComplexity` in the second argument `Y`. -/
theorem relRelaxationComplexity_mono_right (X : Set (ι → ℤ)) {Y₁ Y₂ : Set (ι → ℤ)}
    (hY : Y₁ ⊆ Y₂) :
    relRelaxationComplexity X Y₁ ≤ relRelaxationComplexity X Y₂ := by
  rw [relRelaxationComplexity_def, relRelaxationComplexity_def]
  exact le_iInf₂ fun P hP ↦ iInf₂_le P (hP.anti_right hY)

/-- $\mathrm{rc}(X, Y) \le \mathrm{rc}(X)$ for all `X, Y ⊆ (ι → ℤ)`. -/
theorem relRelaxationComplexity_le_relaxationComplexity (X Y : Set (ι → ℤ)) :
    relRelaxationComplexity X Y ≤ relaxationComplexity X := by
  rw [← relRelaxationComplexity_univ X]
  exact relRelaxationComplexity_mono_right X (subset_univ Y)

/-- The empty integer set has relaxation complexity `0` (witnessed by `P = ∅`). -/
@[simp]
theorem relaxationComplexity_empty : relaxationComplexity (∅ : Set (ι → ℤ)) = 0 := by
  refine le_antisymm ?_ bot_le
  have hpoly_empty : TauCeti.IsConvexPolyhedron (∅ : Set (ι → ℝ)) := by
    rw [TauCeti.isConvexPolyhedron_iff]
    exact ⟨1, fun _ ↦ ContinuousAffineMap.const ℝ (ι → ℝ) 1, by ext x; simp⟩
  exact (relaxationComplexity_le_natCast_iff (k := 0)).mpr
    ⟨∅, isPolyhedralRelaxation_iff.mpr ⟨hpoly_empty, by ext z; simp⟩, by simp⟩

/-- The full integer lattice `Set.univ` has relaxation complexity `0` (witnessed by `Set.univ`). -/
@[simp]
theorem relaxationComplexity_univ : relaxationComplexity (Set.univ : Set (ι → ℤ)) = 0 := by
  refine le_antisymm ?_ bot_le
  exact (relaxationComplexity_le_natCast_iff (k := 0)).mpr
    ⟨Set.univ, isPolyhedralRelaxation_iff.mpr ⟨TauCeti.isConvexPolyhedron_univ, by ext z; simp⟩,
      by simp⟩

/-- Pullback monotonicity: if `A : (ι → ℝ) →ᴬ[ℝ] (κ → ℝ)` and `f : (ι → ℤ) → (κ → ℤ)` commute
with integer casting, then `relaxationComplexity (f ⁻¹' Y) ≤ relaxationComplexity Y`. -/
theorem relaxationComplexity_preimage_le [Finite ι] [Finite κ]
    (A : (ι → ℝ) →ᴬ[ℝ] (κ → ℝ)) (f : (ι → ℤ) → (κ → ℤ))
    (hcomm : ∀ z : ι → ℤ, A (Pi.intCastAddMonoidHom ι z) = Pi.intCastAddMonoidHom κ (f z))
    (Y : Set (κ → ℤ)) :
    relaxationComplexity (f ⁻¹' Y) ≤ relaxationComplexity Y := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  rw [relaxationComplexity_def, relaxationComplexity_def]
  refine le_iInf₂ fun P hP ↦ ?_
  have hPre : IsPolyhedralRelaxation (f ⁻¹' Y) (A ⁻¹' P) := by
    rw [isPolyhedralRelaxation_iff] at hP ⊢
    refine ⟨hP.1.preimage A, ?_⟩
    ext z
    simp only [mem_ofPred_eq, mem_preimage, hcomm z]
    exact Set.ext_iff.mp hP.2 (f z)
  exact (iInf₂_le (A ⁻¹' P) hPre).trans
    (WithTop.coe_le_coe.mpr (polyhedronFacetCount_preimage_le hP.1 A))

/-- Coordinate-reindexing invariance of `relaxationComplexity` along a bijection `e : ι ≃ κ`. -/
theorem relaxationComplexity_equiv [Finite ι] [Finite κ] (e : ι ≃ κ) (X : Set (κ → ℤ)) :
    relaxationComplexity ((fun z : ι → ℤ ↦ z ∘ e.symm) ⁻¹' X) = relaxationComplexity X := by
  let L₁ : (ι → ℝ) →L[ℝ] (κ → ℝ) := ContinuousLinearMap.pi fun k ↦
    ContinuousLinearMap.proj (e.symm k)
  let L₂ : (κ → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (e i)
  have h1 : relaxationComplexity ((fun z : ι → ℤ ↦ z ∘ e.symm) ⁻¹' X) ≤ relaxationComplexity X := by
    refine relaxationComplexity_preimage_le L₁.toContinuousAffineMap (fun z ↦ z ∘ e.symm)
      (fun z ↦ ?_) X
    ext k; simp [L₁]
  have h2 : relaxationComplexity X ≤ relaxationComplexity ((fun z : ι → ℤ ↦ z ∘ e.symm) ⁻¹' X) := by
    have heqX : X = (fun w : κ → ℤ ↦ w ∘ e) ⁻¹' ((fun z : ι → ℤ ↦ z ∘ e.symm) ⁻¹' X) := by
      ext w; simp [Function.comp_def]
    conv_lhs => rw [heqX]
    refine relaxationComplexity_preimage_le L₂.toContinuousAffineMap (fun w ↦ w ∘ e)
      (fun w ↦ ?_) _
    ext i; simp [L₂]
  exact le_antisymm h1 h2

/-- Non-convex integer hole witness: `{0, 2} ⊆ (Fin 1 → ℤ)` admits no polyhedral relaxation, so its
relaxation complexity equals `⊤`. -/
theorem relaxationComplexity_pair_zero_two_eq_top :
    relaxationComplexity ({0, (fun _ ↦ 2)} : Set (Fin 1 → ℤ)) = ⊤ := by
  rw [relaxationComplexity_eq_top_iff]
  rintro ⟨P, hP⟩
  obtain ⟨hPpoly, hPint⟩ := isPolyhedralRelaxation_iff.mp hP
  have h0 : Pi.intCastAddMonoidHom (Fin 1) 0 ∈ P := by
    have hmem : (0 : Fin 1 → ℤ) ∈ ({0, (fun _ ↦ 2)} : Set (Fin 1 → ℤ)) := by simp
    rw [← hPint] at hmem; exact hmem
  have h2 : Pi.intCastAddMonoidHom (Fin 1) (fun _ ↦ 2) ∈ P := by
    have hmem : (fun _ : Fin 1 ↦ (2 : ℤ)) ∈ ({0, (fun _ ↦ 2)} : Set (Fin 1 → ℤ)) := by simp
    rw [← hPint] at hmem; exact hmem
  have hmid : Pi.intCastAddMonoidHom (Fin 1) (fun _ ↦ 1) ∈ P := by
    have heq : Pi.intCastAddMonoidHom (Fin 1) (fun _ ↦ 1) =
        (1 / 2 : ℝ) • Pi.intCastAddMonoidHom (Fin 1) 0 +
          (1 / 2 : ℝ) • Pi.intCastAddMonoidHom (Fin 1) (fun _ ↦ 2) := by
      ext i; simp
    rw [heq]
    exact hPpoly.convex h0 h2 (by norm_num) (by norm_num) (by norm_num)
  have hmem : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ ({0, (fun _ ↦ 2)} : Set (Fin 1 → ℤ)) := by
    rw [← hPint]; exact hmid
  rcases hmem with h | h
  · have := congrFun h 0; norm_num at this
  · have := congrFun h 0; norm_num at this

end Relaxations

/-! ### 2. Discrete standard simplex $\Delta_\iota$ -/

section StdDiscreteSimplex

/-- The **discrete standard simplex**
$\Delta_\iota = \{\mathbf{0}\} \cup \{\mathbf{e}_i : i \in \iota\}$ in `ι → ℤ`, defined without
requiring `[DecidableEq ι]`. -/
def stdDiscreteSimplex (ι : Type*) : Set (ι → ℤ) :=
  {z : ι → ℤ | z = 0 ∨ ∃ i : ι, ∀ j : ι, (j = i → z j = 1) ∧ (j ≠ i → z j = 0)}

/-- Definitional unfolding of `stdDiscreteSimplex`. -/
theorem stdDiscreteSimplex_def (ι : Type*) :
    stdDiscreteSimplex ι =
      {z : ι → ℤ | z = 0 ∨ ∃ i : ι, ∀ j : ι, (j = i → z j = 1) ∧ (j ≠ i → z j = 0)} := by rfl

/-- The zero vector belongs to `stdDiscreteSimplex ι`. -/
@[simp]
theorem zero_mem_stdDiscreteSimplex (ι : Type*) : (0 : ι → ℤ) ∈ stdDiscreteSimplex ι :=
  Or.inl rfl

/-- Under `[DecidableEq ι]`, every coordinate unit vector `Pi.single i 1` belongs to
`stdDiscreteSimplex ι`. -/
@[simp]
theorem single_one_mem_stdDiscreteSimplex {ι : Type*} [DecidableEq ι] (i : ι) :
    Pi.single i (1 : ℤ) ∈ stdDiscreteSimplex ι :=
  Or.inr ⟨i, fun j ↦ ⟨fun h ↦ by subst h; simp, fun h ↦ Pi.single_eq_of_ne h 1⟩⟩

/-- Under `[DecidableEq ι]`, `stdDiscreteSimplex ι` equals
`insert 0 (Set.range fun i ↦ Pi.single i 1)`. -/
theorem stdDiscreteSimplex_eq_insert_range (ι : Type*) [DecidableEq ι] :
    stdDiscreteSimplex ι = insert 0 (Set.range fun i : ι ↦ Pi.single i (1 : ℤ)) := by
  ext z
  rw [stdDiscreteSimplex_def]
  simp only [mem_ofPred_eq, mem_insert_iff, mem_range]
  refine or_congr_right ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, h⟩ ↦ ⟨i, fun j ↦ ?_⟩⟩
  · ext j
    by_cases hj : j = i
    · subst hj; simp [(hi j).1 rfl]
    · rw [Pi.single_eq_of_ne hj, (hi j).2 hj]
  · subst h
    exact ⟨fun hj ↦ by subst hj; simp, fun hj ↦ Pi.single_eq_of_ne hj 1⟩

/-- Linear-inequality characterization of `stdDiscreteSimplex ι` on `ι → ℤ`:
$\Delta_\iota = \{z \in \mathbb{Z}^\iota \mid (\forall i,\, 0 \le z_i) \land \sum_i z_i \le 1\}$. -/
theorem mem_stdDiscreteSimplex_iff_nonneg_sum_le_one {ι : Type*} [Fintype ι] {z : ι → ℤ} :
    z ∈ stdDiscreteSimplex ι ↔ (∀ i : ι, 0 ≤ z i) ∧ ∑ i : ι, z i ≤ 1 := by
  classical
  rw [stdDiscreteSimplex_eq_insert_range]
  simp only [mem_insert_iff, mem_range]
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨fun _ ↦ le_rfl, by simp⟩
    · exact ⟨fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩
  · rintro ⟨hnn, hsum⟩
    by_cases hz : z = 0
    · exact Or.inl hz
    · right
      have hex : ∃ i : ι, z i ≠ 0 := by
        by_contra hall; push Not at hall; exact hz (funext hall)
      obtain ⟨i, hi_ne⟩ := hex
      have hi_pos : 1 ≤ z i := by have := hnn i; omega
      have hother : ∀ j ≠ i, z j = 0 := by
        intro j hji
        by_contra hj_ne
        have hj_pos : 1 ≤ z j := by have := hnn j; omega
        have hpair : z i + z j ≤ ∑ k : ι, z k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have : z j ≤ ∑ k ∈ Finset.univ.erase i, z k :=
            Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          linarith
        omega
      have hi_eq : z i = 1 := by
        have hsum_eq : ∑ k : ι, z k = z i :=
          Finset.sum_eq_single i (fun j _ hji ↦ hother j hji)
            (fun h ↦ False.elim (h (Finset.mem_univ i)))
        omega
      refine ⟨i, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp [hi_eq]
      · simp [Pi.single_eq_of_ne hji, hother j hji]

/-- For finite `ι`, `stdDiscreteSimplex ι` is a finite set. -/
theorem finite_stdDiscreteSimplex (ι : Type*) [Finite ι] : (stdDiscreteSimplex ι).Finite := by
  classical
  rw [stdDiscreteSimplex_eq_insert_range]
  exact (Set.finite_range _).insert 0

/-- The embedded discrete standard simplex in `ι → ℝ` has affine dimension `Fintype.card ι`. -/
theorem affineDim_stdDiscreteSimplex (ι : Type*) [Fintype ι] :
    Convex.affineDim (Pi.intCastAddMonoidHom ι '' stdDiscreteSimplex ι) = Fintype.card ι := by
  classical
  have htop : vectorSpan ℝ (Pi.intCastAddMonoidHom ι '' stdDiscreteSimplex ι) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have h0 : Pi.intCastAddMonoidHom ι 0 ∈ Pi.intCastAddMonoidHom ι '' stdDiscreteSimplex ι :=
      ⟨0, zero_mem_stdDiscreteSimplex ι, rfl⟩
    have hsingle (i : ι) :
        (Pi.single i (1 : ℝ) : ι → ℝ) ∈
          vectorSpan ℝ (Pi.intCastAddMonoidHom ι '' stdDiscreteSimplex ι) := by
      have hi : Pi.intCastAddMonoidHom ι (Pi.single i 1) ∈
          Pi.intCastAddMonoidHom ι '' stdDiscreteSimplex ι :=
        ⟨Pi.single i 1, single_one_mem_stdDiscreteSimplex i, rfl⟩
      have hsub := vsub_mem_vectorSpan ℝ hi h0
      convert hsub using 1
      ext j; by_cases h : j = i <;> simp [h]
    have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) (hsingle i)
  rw [Convex.affineDim_def, htop, finrank_top, Module.finrank_pi]

/-- The geometric coordinate simplex `TauCeti.coordinateSimplex ι` is a polyhedral relaxation of
`stdDiscreteSimplex ι`. -/
theorem isPolyhedralRelaxation_coordinateSimplex (ι : Type*) [Fintype ι] :
    IsPolyhedralRelaxation (stdDiscreteSimplex ι) (TauCeti.coordinateSimplex ι) := by
  let g : ι ⊕ Unit → ((ι → ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun i ↦ -(ContinuousLinearMap.proj i).toContinuousAffineMap)
      (fun _ ↦ (∑ i : ι, ContinuousLinearMap.proj i).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ (ι → ℝ) 1)
  have hpoly_eq : TauCeti.coordinateSimplex ι = {x : ι → ℝ | ∀ k, g k x ≤ 0} := by
    ext x
    simp [TauCeti.mem_coordinateSimplex, Sum.forall, g]
  rw [isPolyhedralRelaxation_iff]
  refine ⟨hpoly_eq ▸ TauCeti.isConvexPolyhedron_setOf_forall g, ?_⟩
  ext z
  rw [mem_ofPred_eq, TauCeti.mem_coordinateSimplex, mem_stdDiscreteSimplex_iff_nonneg_sum_le_one]
  refine and_congr (forall_congr' fun i ↦ ?_) ?_
  · simp
  · simp only [Pi.intCastAddMonoidHom_apply]
    exact_mod_cast Iff.rfl

/-- Trivial upper bound $\mathrm{rc}(\Delta_\iota) \le |\iota| + 1$. -/
theorem relaxationComplexity_stdDiscreteSimplex_le (ι : Type*) [Fintype ι] :
    relaxationComplexity (stdDiscreteSimplex ι) ≤ (Fintype.card ι + 1 : ℕ) := by
  let g : ι ⊕ Unit → ((ι → ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim (fun i ↦ -(ContinuousLinearMap.proj i).toContinuousAffineMap)
      (fun _ ↦ (∑ i : ι, ContinuousLinearMap.proj i).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ (ι → ℝ) 1)
  have hpoly_eq : TauCeti.coordinateSimplex ι = {x : ι → ℝ | ∀ k, g k x ≤ 0} := by
    ext x
    simp [TauCeti.mem_coordinateSimplex, Sum.forall, g]
  refine relaxationComplexity_le_natCast_iff.mpr
    ⟨TauCeti.coordinateSimplex ι, isPolyhedralRelaxation_coordinateSimplex ι, ?_⟩
  rw [hpoly_eq]
  simpa using polyhedronFacetCount_setOf_forall_le_card g

/-- `relaxationComplexity (stdDiscreteSimplex ι)` is always finite (`≠ ⊤`). -/
theorem relaxationComplexity_stdDiscreteSimplex_ne_top (ι : Type*) [Finite ι] :
    relaxationComplexity (stdDiscreteSimplex ι) ≠ ⊤ := by
  let _ := Fintype.ofFinite ι
  exact ne_top_of_le_ne_top WithTop.coe_ne_top (relaxationComplexity_stdDiscreteSimplex_le ι)

/-- Embedding `ι ↪ κ` induces $\mathrm{rc}(\Delta_\iota) \le \mathrm{rc}(\Delta_\kappa)$ via
coordinate zero-padding. -/
theorem relaxationComplexity_stdDiscreteSimplex_mono_of_embedding {ι κ : Type*}
    [Finite ι] [Finite κ] (f : ι ↪ κ) :
    relaxationComplexity (stdDiscreteSimplex ι) ≤ relaxationComplexity (stdDiscreteSimplex κ) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let padInt : (ι → ℤ) → (κ → ℤ) := fun z k ↦
    ∑ i ∈ Finset.univ.filter (fun i ↦ f i = k), z i
  let padCLM : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
    ContinuousLinearMap.pi fun k ↦
      ∑ i ∈ Finset.univ.filter (fun i ↦ f i = k), ContinuousLinearMap.proj i
  have hcomm : ∀ z : ι → ℤ,
      padCLM.toContinuousAffineMap (Pi.intCastAddMonoidHom ι z) =
        Pi.intCastAddMonoidHom κ (padInt z) := by
    intro z; ext k
    simp [padCLM, padInt]
  have hpre : padInt ⁻¹' stdDiscreteSimplex κ = stdDiscreteSimplex ι := by
    ext z
    rw [mem_preimage, mem_stdDiscreteSimplex_iff_nonneg_sum_le_one,
      mem_stdDiscreteSimplex_iff_nonneg_sum_le_one]
    have hval (i : ι) : padInt z (f i) = z i := by
      dsimp only [padInt]
      refine Finset.sum_eq_single i (fun j hj hji ↦ ?_) (fun hi ↦ ?_)
      · exact False.elim (hji (f.injective (Finset.mem_filter.mp hj).2))
      · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))
    have hsum : ∑ k : κ, padInt z k = ∑ i : ι, z i := by
      dsimp only [padInt]
      exact Finset.sum_fiberwise Finset.univ f z
    rw [hsum]
    refine and_congr_left fun _ ↦
      ⟨fun hk i ↦ hval i ▸ hk (f i), fun hi k ↦ Finset.sum_nonneg fun i _ ↦ hi i⟩
  rw [← hpre]
  exact relaxationComplexity_preimage_le padCLM.toContinuousAffineMap padInt hcomm _

/-- Monotonicity of $\mathrm{rc}(\Delta_d)$: for $d_1 \le d_2$,
$\mathrm{rc}(\Delta_{d_1}) \le \mathrm{rc}(\Delta_{d_2})$. -/
theorem monotone_relaxationComplexity_stdDiscreteSimplex :
    Monotone (fun d : ℕ ↦ relaxationComplexity (stdDiscreteSimplex (Fin d))) :=
  fun _ _ hd ↦ relaxationComplexity_stdDiscreteSimplex_mono_of_embedding (Fin.castLEEmb hd)

end StdDiscreteSimplex

end Optimization.IntegerProgramming
