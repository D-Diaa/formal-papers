module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ProjStationary
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyMeasure
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyMonodromy

/-!
# First-Return Fundamental Cocycle Operators and Backward Stationary Projective Family

This module instantiates the abstract projective stationary-measure machinery of `ProjStationary`
for the backward first-return induced Rauzy–Veech Markov chain on `closure (rvSimplexCyl π γ₀)`
and every fundamental symplectic representation `wedgeFund g k hkg` (`1 ≤ k ≤ g`):

1. **First-return symplectic operators (`rvWordMatSp`, `rvWordWedgeOp`, `rvWordWedgeOpAdj`)**:
   injectivity, exact word-composition formulas, generator-form strong irreducibility, and
   existence of strictly proximal finite words for both `rvWordWedgeOp` and `rvWordWedgeOpAdj`.
2. **Backward stationary projective family (`exists_rvBackProjFamily`)**: uniform Lipschitz
   contraction of `rvProjAction` in the oscillation metric on `closure Δ₀`, bounded distortion
   and multiplicative Lipschitzness of backward weights `rvBackWeight`, and existence of a
   backward stationary family `μ_y` charging no proper projective subspace. -/

@[expose] public section

open scoped InnerProductSpace BigOperators ENNReal NNReal BoundedContinuousFunction Matrix
open MeasureTheory Filter Topology ContinuousLinearMap InnerProductSpace Set Function

namespace Dynamics

/-! ### 1. First-Return Fundamental Cocycle Operators -/

section WedgeCocycleOps

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Every fundamental symplectic representation `wedgeFund g k hk` (`k ≤ g`) is nontrivial. -/
instance instNontrivialWedgeFund {g k : ℕ} {hk : k ≤ g} : Nontrivial (wedgeFund g k hk) := by
  let v : wedgeFund g k hk :=
    ⟨wedgeBasis g k (topWedgeIdx g k hk), topWedgeBasis_mem_wedgeFund hk⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : ‖wedgeBasis g k (topWedgeIdx g k hk)‖ = 1 := (wedgeBasis g k).orthonormal.1 _
    have h2 : wedgeBasis g k (topWedgeIdx g k hk) = 0 := congrArg Subtype.val h0
    rw [h2, norm_zero] at h1
    norm_num at h1
  exact ⟨⟨v, 0, hv_ne⟩⟩

lemma wedgeFundCLM_adjoint {g k : ℕ} (hk : k ≤ g)
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A) :
    (wedgeFundCLM hk A hA).adjoint = wedgeFundCLM hk Aᵀ (isSympMat_transpose hA) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (wedgeFundCLM hk Aᵀ (isSympMat_transpose hA))
    (wedgeFundCLM hk A hA)).mpr fun x y ↦ ?_).symm
  change ⟪wedgeFundOp hk Aᵀ (isSympMat_transpose hA) x, y⟫_ℝ =
    ⟪x, wedgeFundOp hk A hA y⟫_ℝ
  rw [← wedgeFundOp_adjoint hk hA, LinearMap.adjoint_inner_left]

lemma wedgeFundCLM_injective {g k : ℕ} (hk : k ≤ g)
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A) :
    Function.Injective (wedgeFundCLM hk A hA) := by
  intro x y hxy
  have h1 := congrArg (wedgeFundCLM hk (sympMatInv A) (isSympMat_sympMatInv hA)) hxy
  change (wedgeFundCLM hk (sympMatInv A) (isSympMat_sympMatInv hA) *
      wedgeFundCLM hk A hA) x =
    (wedgeFundCLM hk (sympMatInv A) (isSympMat_sympMatInv hA) *
      wedgeFundCLM hk A hA) y at h1
  rw [wedgeFundCLM_sympMatInv_mul hk hA] at h1
  exact h1

/-- Symplectic monodromy matrix in `Sp(2g, ℝ)` associated to a first-return word `η`. -/
noncomputable def rvWordMatSp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) {γ₀ : List Bool}
    (η : FirstReturnWord π γ₀) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
  rvLoopMatSp hπ hm e η.2.2.1

lemma rvWordMatSp_def {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) {γ₀ : List Bool}
    (η : FirstReturnWord π γ₀) :
    rvWordMatSp hπ hm e η = rvLoopMatSp hπ hm e η.2.2.1 := rfl

lemma isSympMat_rvWordMatSp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g : ℕ}
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v) {γ₀ : List Bool}
    (η : FirstReturnWord π γ₀) : IsSympMat g (rvWordMatSp hπ hm e η) :=
  isSympMat_rvLoopMatSp hπ hm e he η.2.2.1

/-- Fundamental representation operator `M_η` on `wedgeFund g k hkg` for a first-return word `η`. -/
noncomputable def rvWordWedgeOp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v) {γ₀ : List Bool}
    (η : FirstReturnWord π γ₀) :
    wedgeFund g k hkg →L[ℝ] wedgeFund g k hkg :=
  wedgeFundCLM hkg (rvWordMatSp hπ hm e η) (isSympMat_rvWordMatSp hπ hm e he η)

lemma rvWordWedgeOp_def {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v) {γ₀ : List Bool}
    (η : FirstReturnWord π γ₀) :
    rvWordWedgeOp hπ hm hkg e he η =
      wedgeFundCLM hkg (rvWordMatSp hπ hm e η) (isSympMat_rvWordMatSp hπ hm e he η) := rfl

/-- Adjoint fundamental representation operator `M_η^*` on `wedgeFund g k hkg`. -/
noncomputable def rvWordWedgeOpAdj {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v) {γ₀ : List Bool}
    (η : FirstReturnWord π γ₀) :
    wedgeFund g k hkg →L[ℝ] wedgeFund g k hkg :=
  (rvWordWedgeOp hπ hm hkg e he η).adjoint

lemma rvWordWedgeOpAdj_def {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v) {γ₀ : List Bool}
    (η : FirstReturnWord π γ₀) :
    rvWordWedgeOpAdj hπ hm hkg e he η = (rvWordWedgeOp hπ hm hkg e he η).adjoint := rfl

lemma rvWordWedgeOpAdj_eq_transpose {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v) {γ₀ : List Bool}
    (η : FirstReturnWord π γ₀) :
    rvWordWedgeOpAdj hπ hm hkg e he η =
      wedgeFundCLM hkg (rvWordMatSp hπ hm e η)ᵀ
        (isSympMat_transpose (isSympMat_rvWordMatSp hπ hm e he η)) := by
  rw [rvWordWedgeOpAdj_def, rvWordWedgeOp_def, wedgeFundCLM_adjoint]

lemma rvWordWedgeOp_injective {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v) {γ₀ : List Bool}
    (η : FirstReturnWord π γ₀) :
    Function.Injective (rvWordWedgeOp hπ hm hkg e he η) :=
  wedgeFundCLM_injective hkg (isSympMat_rvWordMatSp hπ hm e he η)

lemma rvWordWedgeOpAdj_injective {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v) {γ₀ : List Bool}
    (η : FirstReturnWord π γ₀) :
    Function.Injective (rvWordWedgeOpAdj hπ hm hkg e he η) := by
  rw [rvWordWedgeOpAdj_eq_transpose]
  exact wedgeFundCLM_injective hkg (isSympMat_transpose (isSympMat_rvWordMatSp hπ hm e he η))

lemma rvPathPerm_flatten_map_firstReturn {π : PermPair 𝒜} {γ₀ : List Bool}
    (l : List (FirstReturnWord π γ₀)) :
    fvPathPerm (l.map Subtype.val).flatten π = π :=
  rvPathPerm_flatten_firstReturnList fun w hw ↦ by
    obtain ⟨η, -, rfl⟩ := List.mem_map.mp hw
    exact η.2

lemma wordOp_rvWordWedgeOp {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v) {γ₀ : List Bool}
    (l : List (FirstReturnWord π γ₀)) :
    wordOp (rvWordWedgeOp hπ hm hkg e he) l =
      wedgeFundCLM hkg
        (rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn l.reverse))
        (isSympMat_rvLoopMatSp hπ hm e he (rvPathPerm_flatten_map_firstReturn l.reverse)) := by
  induction l with
  | nil =>
    simp only [wordOp_nil, List.reverse_nil]
    have h1 : rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn
        ([] : List (FirstReturnWord π γ₀))) = 1 := rvLoopMatSp_nil hπ hm e
    simp only [h1, wedgeFundCLM_one]
    rfl
  | cons η rest ih =>
    rw [wordOp_cons, ih, rvWordWedgeOp_def]
    change wedgeFundCLM hkg (rvLoopMatSp hπ hm e η.2.2.1)
        (isSympMat_rvLoopMatSp hπ hm e he η.2.2.1) *
        wedgeFundCLM hkg
          (rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn rest.reverse))
          (isSympMat_rvLoopMatSp hπ hm e he (rvPathPerm_flatten_map_firstReturn rest.reverse)) = _
    rw [← wedgeFundCLM_mul]
    have hloop : rvLoopMatSp hπ hm e η.2.2.1 *
        rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn rest.reverse) =
        rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn (η :: rest).reverse) := by
      have hfl : ((η :: rest).reverse.map Subtype.val).flatten =
          (rest.reverse.map Subtype.val).flatten ++ η.1 := by
        simp [List.reverse_cons, List.flatten_append]
      have h := (rvLoopMatSp_append hπ hm e
        (rvPathPerm_flatten_map_firstReturn rest.reverse) η.2.2.1).symm
      convert h using 1
      simp only [rvLoopMatSp_def, hfl]
    congr 1

lemma wordOp_rvWordWedgeOpAdj {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ} (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v) {γ₀ : List Bool}
    (l : List (FirstReturnWord π γ₀)) :
    wordOp (rvWordWedgeOpAdj hπ hm hkg e he) l =
      (wedgeFundCLM hkg
        (rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn l))
        (isSympMat_rvLoopMatSp hπ hm e he (rvPathPerm_flatten_map_firstReturn l))).adjoint := by
  induction l with
  | nil =>
    simp only [wordOp_nil]
    have h1 : rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn
        ([] : List (FirstReturnWord π γ₀))) = 1 := rvLoopMatSp_nil hπ hm e
    simp only [h1, wedgeFundCLM_one]
    exact ContinuousLinearMap.adjoint_id.symm
  | cons η rest ih =>
    rw [wordOp_cons, ih, rvWordWedgeOpAdj_def, rvWordWedgeOp_def]
    change (wedgeFundCLM hkg (rvLoopMatSp hπ hm e η.2.2.1)
          (isSympMat_rvLoopMatSp hπ hm e he η.2.2.1)).adjoint.comp
        (wedgeFundCLM hkg (rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn rest))
          (isSympMat_rvLoopMatSp hπ hm e he (rvPathPerm_flatten_map_firstReturn rest))).adjoint = _
    have hadj : (wedgeFundCLM hkg (rvLoopMatSp hπ hm e η.2.2.1)
          (isSympMat_rvLoopMatSp hπ hm e he η.2.2.1)).adjoint.comp
        (wedgeFundCLM hkg (rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn rest))
          (isSympMat_rvLoopMatSp hπ hm e he (rvPathPerm_flatten_map_firstReturn rest))).adjoint =
        ((wedgeFundCLM hkg (rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn rest))
          (isSympMat_rvLoopMatSp hπ hm e he (rvPathPerm_flatten_map_firstReturn rest))) *
          (wedgeFundCLM hkg (rvLoopMatSp hπ hm e η.2.2.1)
          (isSympMat_rvLoopMatSp hπ hm e he η.2.2.1))).adjoint :=
      (ContinuousLinearMap.adjoint_comp
        (wedgeFundCLM hkg (rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn rest))
          (isSympMat_rvLoopMatSp hπ hm e he (rvPathPerm_flatten_map_firstReturn rest)))
        (wedgeFundCLM hkg (rvLoopMatSp hπ hm e η.2.2.1)
          (isSympMat_rvLoopMatSp hπ hm e he η.2.2.1))).symm
    rw [hadj, ← wedgeFundCLM_mul]
    have hloop : rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn rest) *
        rvLoopMatSp hπ hm e η.2.2.1 =
        rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn (η :: rest)) :=
      (rvLoopMatSp_append hπ hm e η.2.2.1 (rvPathPerm_flatten_map_firstReturn rest)).symm
    congr 2

private lemma list_of_mem_rvFirstReturnWords {π : PermPair 𝒜} {γ₀ w : List Bool}
    (hw : w ∈ rvFirstReturnWords π γ₀) :
    ∃ l : List (FirstReturnWord π γ₀), l ≠ [] ∧ (l.map Subtype.val).flatten = w := by
  obtain ⟨ls, hls_ne, hls_mem, rfl⟩ := hw
  have hlift : ∀ (xs : List (List Bool)), (∀ η ∈ xs, IsFirstReturnWord π γ₀ η) →
      ∃ l : List (FirstReturnWord π γ₀), l.map Subtype.val = xs := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons a t ih =>
      intro hmem
      obtain ⟨lt, hlt⟩ := ih fun b hb ↦ hmem b (List.mem_cons_of_mem a hb)
      exact ⟨⟨a, hmem a List.mem_cons_self⟩ :: lt, by simp [hlt]⟩
  obtain ⟨l, hl⟩ := hlift ls hls_mem
  refine ⟨l, fun h0 ↦ hls_ne (by rw [← hl, h0, List.map_nil]), by rw [hl]⟩

/-- Generator-form strong irreducibility of `rvWordWedgeOp` on `wedgeFund g k hkg`. -/
theorem stronglyIrreducible_rvWordWedgeOp {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hunb : IsUnbordered γ₀) (hγ₀_loop : fvPathPerm γ₀ π = π)
    (s : Finset (Submodule ℝ (wedgeFund g k hkg)))
    (hs_top : ∀ U ∈ s, U ≠ ⊤)
    (hs_inv : ∀ (η : FirstReturnWord π γ₀), ∀ U ∈ s,
      Submodule.map (rvWordWedgeOp hπ hm hkg e he η).toLinearMap U ∈ s) :
    ∀ U ∈ s, U = ⊥ := by
  have hirred := (stronglyIrreducible_and_proximal_rvFirstReturnSemigroup
    hπ hm hk1 hkg e he hunb hγ₀_loop).1
  refine hirred s hs_top fun A hAS U hU ↦ ?_
  obtain ⟨w, hw, rfl⟩ := hAS
  obtain ⟨l, -, hlw⟩ := list_of_mem_rvFirstReturnWords hw
  have hword_inv : ∀ (xs : List (FirstReturnWord π γ₀)), ∀ V ∈ s,
      Submodule.map (wordOp (rvWordWedgeOp hπ hm hkg e he) xs).toLinearMap V ∈ s := by
    intro xs
    induction xs with
    | nil => intro V hV; simpa [wordOp_nil] using hV
    | cons η rest ih =>
      intro V hV
      rw [wordOp_cons]
      have hcomp : ((rvWordWedgeOp hπ hm hkg e he η).comp
          (wordOp (rvWordWedgeOp hπ hm hkg e he) rest)).toLinearMap =
          (rvWordWedgeOp hπ hm hkg e he η).toLinearMap.comp
          (wordOp (rvWordWedgeOp hπ hm hkg e he) rest).toLinearMap := rfl
      rw [hcomp, Submodule.map_comp]
      exact hs_inv η _ (ih V hV)
  have hmem := hword_inv l.reverse U hU
  rw [wordOp_rvWordWedgeOp hπ hm hkg e he l.reverse] at hmem
  have hfl : (l.reverse.reverse.map Subtype.val).flatten = w := by
    rw [List.reverse_reverse, hlw]
  convert hmem using 2
  congr 1
  simp only [rvLoopMatSp_def, hfl]

/-- Generator-form strong irreducibility of `rvWordWedgeOpAdj` on `wedgeFund g k hkg`. -/
theorem stronglyIrreducible_rvWordWedgeOpAdj {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hunb : IsUnbordered γ₀) (hγ₀_loop : fvPathPerm γ₀ π = π)
    (s : Finset (Submodule ℝ (wedgeFund g k hkg)))
    (hs_top : ∀ U ∈ s, U ≠ ⊤)
    (hs_inv : ∀ (η : FirstReturnWord π γ₀), ∀ U ∈ s,
      Submodule.map (rvWordWedgeOpAdj hπ hm hkg e he η).toLinearMap U ∈ s) :
    ∀ U ∈ s, U = ⊥ := by
  classical
  have hdenseT := isZariskiDenseInSp_transpose
    (isZariskiDenseInSp_rvFirstReturnSemigroup hπ hm e he hunb hγ₀_loop)
  have hword_inv : ∀ (xs : List (FirstReturnWord π γ₀)), ∀ V ∈ s,
      Submodule.map (wordOp (rvWordWedgeOpAdj hπ hm hkg e he) xs).toLinearMap V ∈ s := by
    intro xs
    induction xs with
    | nil => intro V hV; simpa [wordOp_nil] using hV
    | cons η rest ih =>
      intro V hV
      rw [wordOp_cons]
      have hcomp : ((rvWordWedgeOpAdj hπ hm hkg e he η).comp
          (wordOp (rvWordWedgeOpAdj hπ hm hkg e he) rest)).toLinearMap =
          (rvWordWedgeOpAdj hπ hm hkg e he η).toLinearMap.comp
          (wordOp (rvWordWedgeOpAdj hπ hm hkg e he) rest).toLinearMap := rfl
      rw [hcomp, Submodule.map_comp]
      exact hs_inv η _ (ih V hV)
  let eqv := s.equivFin
  let V : Fin s.card → Submodule ℝ (wedgeFund g k hkg) := fun j ↦ (eqv.symm j).1
  have hV_top : ∀ j, V j ≠ ⊤ := fun j ↦ hs_top (eqv.symm j).1 (eqv.symm j).2
  have hV_inv : ∀ A (hAS : A ∈ Matrix.transpose '' rvFirstReturnSemigroup hπ hm e γ₀)
      (j : Fin s.card), ∀ v ∈ V j, ∃ j', wedgeFundOp hkg A (hdenseT.1 A hAS) v ∈ V j' := by
    rintro _ ⟨B, ⟨w, hw, rfl⟩, rfl⟩ j v hv
    obtain ⟨l, -, hlw⟩ := list_of_mem_rvFirstReturnWords hw
    have hmem := hword_inv l (V j) (eqv.symm j).2
    rw [wordOp_rvWordWedgeOpAdj hπ hm hkg e he l, wedgeFundCLM_adjoint] at hmem
    have hmem' : Submodule.map (wedgeFundOp hkg
        (rvLoopMatSp hπ hm e (rvFirstReturnWords_loop hw))ᵀ
        (hdenseT.1 _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩)) (V j) ∈ s := by
      have hM : rvLoopMatSp hπ hm e (rvFirstReturnWords_loop hw) =
          rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn l) := by
        simp only [rvLoopMatSp_def, hlw]
      have hop : wedgeFundOp hkg
          (rvLoopMatSp hπ hm e (rvFirstReturnWords_loop hw))ᵀ
          (hdenseT.1 _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩) =
          (wedgeFundCLM hkg
            (rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn l))ᵀ
            (isSympMat_transpose
              (isSympMat_rvLoopMatSp hπ hm e he
                (rvPathPerm_flatten_map_firstReturn l)))).toLinearMap := by
        refine LinearMap.ext fun x ↦ ?_
        change wedgeFundOp hkg (rvLoopMatSp hπ hm e (rvFirstReturnWords_loop hw))ᵀ
            (hdenseT.1 _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩) x =
          wedgeFundOp hkg (rvLoopMatSp hπ hm e (rvPathPerm_flatten_map_firstReturn l))ᵀ
            (isSympMat_transpose
              (isSympMat_rvLoopMatSp hπ hm e he (rvPathPerm_flatten_map_firstReturn l))) x
        congr 2
        exact congrArg Matrix.transpose hM
      rwa [hop]
    refine ⟨eqv ⟨_, hmem'⟩, ?_⟩
    simp only [V, Equiv.symm_apply_apply]
    exact ⟨v, hv, rfl⟩
  intro U hU
  have hbot := stronglyIrreducible_wedgeFund hk1 hkg hdenseT V hV_top hV_inv (eqv ⟨U, hU⟩)
  simpa [V] using hbot

/-- Existence of a nonempty finite list of first-return words whose `wordOp` under
`rvWordWedgeOp` is strictly proximal on `wedgeFund g k hkg`. -/
theorem exists_strictlyProximal_rvWordWedgeOp {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hunb : IsUnbordered γ₀) (hγ₀_loop : fvPathPerm γ₀ π = π) :
    ∃ (l : List (FirstReturnWord π γ₀)) (μ : ℝ) (u w : wedgeFund g k hkg),
      l ≠ [] ∧ 0 < μ ∧ ‖u‖ = 1 ∧ ⟪w, u⟫_ℝ = 1 ∧
      wordOp (rvWordWedgeOp hπ hm hkg e he) l u = μ • u ∧
      (wordOp (rvWordWedgeOp hπ hm hkg e he) l).adjoint w = μ • w ∧
      (∀ x : wedgeFund g k hkg, ⟪w, x⟫_ℝ = 0 →
        ‖wordOp (rvWordWedgeOp hπ hm hkg e he) l x‖ ≤ (1 / 2) * μ * ‖x‖) := by
  obtain ⟨A, hAS, μ, u, w, hμ, hu, hwu, hAu, hAw, hAc⟩ :=
    (stronglyIrreducible_and_proximal_rvFirstReturnSemigroup hπ hm hk1 hkg e he hunb hγ₀_loop).2
  obtain ⟨word, hword, rfl⟩ := hAS
  obtain ⟨l₀, hl₀_ne, hl₀_fl⟩ := list_of_mem_rvFirstReturnWords hword
  refine ⟨l₀.reverse, μ, u, w, List.reverse_ne_nil_iff.mpr hl₀_ne, hμ, hu, hwu, ?_, ?_, ?_⟩
  · rw [wordOp_rvWordWedgeOp hπ hm hkg e he l₀.reverse]
    have hfl : (l₀.reverse.reverse.map Subtype.val).flatten = word := by
      rw [List.reverse_reverse, hl₀_fl]
    convert hAu using 2
    simp only [rvLoopMatSp_def, hfl]
  · rw [wordOp_rvWordWedgeOp hπ hm hkg e he l₀.reverse]
    have hfl : (l₀.reverse.reverse.map Subtype.val).flatten = word := by
      rw [List.reverse_reverse, hl₀_fl]
    convert hAw using 3
    simp only [rvLoopMatSp_def, hfl]
  · intro x hwx
    rw [wordOp_rvWordWedgeOp hπ hm hkg e he l₀.reverse]
    have hfl : (l₀.reverse.reverse.map Subtype.val).flatten = word := by
      rw [List.reverse_reverse, hl₀_fl]
    convert hAc x hwx using 3
    simp only [rvLoopMatSp_def, hfl]

/-- Existence of a nonempty finite list of first-return words whose `wordOp` under
`rvWordWedgeOpAdj` is strictly proximal on `wedgeFund g k hkg`. -/
theorem exists_strictlyProximal_rvWordWedgeOpAdj {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hunb : IsUnbordered γ₀) (hγ₀_loop : fvPathPerm γ₀ π = π) :
    ∃ (l : List (FirstReturnWord π γ₀)) (μ : ℝ) (u w : wedgeFund g k hkg),
      l ≠ [] ∧ 0 < μ ∧ ‖u‖ = 1 ∧ ⟪w, u⟫_ℝ = 1 ∧
      wordOp (rvWordWedgeOpAdj hπ hm hkg e he) l u = μ • u ∧
      (wordOp (rvWordWedgeOpAdj hπ hm hkg e he) l).adjoint w = μ • w ∧
      (∀ x : wedgeFund g k hkg, ⟪w, x⟫_ℝ = 0 →
        ‖wordOp (rvWordWedgeOpAdj hπ hm hkg e he) l x‖ ≤ (1 / 2) * μ * ‖x‖) := by
  have hdenseT := isZariskiDenseInSp_transpose
    (isZariskiDenseInSp_rvFirstReturnSemigroup hπ hm e he hunb hγ₀_loop)
  have hmulT : ∀ A ∈ Matrix.transpose '' rvFirstReturnSemigroup hπ hm e γ₀,
      ∀ B ∈ Matrix.transpose '' rvFirstReturnSemigroup hπ hm e γ₀,
      A * B ∈ Matrix.transpose '' rvFirstReturnSemigroup hπ hm e γ₀ := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨B * A, rvFirstReturnSemigroup_mul hπ hm e γ₀ hB hA, Matrix.transpose_mul B A⟩
  obtain ⟨A, hAS, μ, u, w, hμ, hu, hwu, hAu, hAw, hAc⟩ :=
    exists_strictlyProximal_wedgeFund hk1 hkg hdenseT hmulT
  obtain ⟨B, ⟨word, hword, rfl⟩, rfl⟩ := hAS
  obtain ⟨l, hl_ne, hl_fl⟩ := list_of_mem_rvFirstReturnWords hword
  refine ⟨l, μ, u, w, hl_ne, hμ, hu, hwu, ?_, ?_, ?_⟩
  · rw [wordOp_rvWordWedgeOpAdj hπ hm hkg e he l, wedgeFundCLM_adjoint]
    convert hAu using 2
    congr 1
    simp only [rvLoopMatSp_def, hl_fl]
  · rw [wordOp_rvWordWedgeOpAdj hπ hm hkg e he l, wedgeFundCLM_adjoint]
    convert hAw using 3
    congr 1
    simp only [rvLoopMatSp_def, hl_fl]
  · intro x hwx
    rw [wordOp_rvWordWedgeOpAdj hπ hm hkg e he l, wedgeFundCLM_adjoint]
    convert hAc x hwx using 3
    congr 1
    simp only [rvLoopMatSp_def, hl_fl]

end WedgeCocycleOps

/-! ### 2. Backward Projective Stationary Family on `closure (rvSimplexCyl π γ₀)` -/

section BackProjFamily

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Compact subtype `closure (rvSimplexCyl π γ₀)` carrying the backward projective Markov chain. -/
abbrev RvCylCompact (π : PermPair 𝒜) (γ₀ : List Bool) : Type _ :=
  ↥(closure (rvSimplexCyl π γ₀))

lemma nonempty_rvCylCompact {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ₀ : List Bool) :
    Nonempty (RvCylCompact π γ₀) := by
  have hpos : 0 < rvSimplexMeasure 𝒜 (rvSimplexCyl π γ₀) := by
    rw [rvSimplexMeasure_rvSimplexCyl hπ hm γ₀]
    exact ENNReal.ofReal_pos.mpr (rvCylWeight_pos hπ hm γ₀)
  have hne : (rvSimplexCyl π γ₀).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, hx⟩ := hne
  exact ⟨⟨x, subset_closure hx⟩⟩

/-- Upper bound on the oscillation metric `rvOsc` in terms of the sup norm on `closure Δ₀`. -/
lemma rvOsc_le_mul_norm_sub {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    {x y : 𝒜 → ℝ} (hx : x ∈ closure (rvSimplexCyl π γ₀))
    (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    rvOsc x y ≤ 2 * (fvMaxCS π γ₀ : ℝ) ^ 2 * ‖x - y‖ := by
  have hxS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hx
  have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hy
  have hM_pos : (0 : ℝ) < (fvMaxCS π γ₀ : ℝ) := Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm γ₀)
  set c₀ : ℝ := (fvMaxCS π γ₀ : ℝ)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hM_pos
  have hx_ge : ∀ α, c₀ ≤ x α := mem_closure_rvSimplexCyl_coord_ge hγ₀_pos hx
  have hy_ge : ∀ α, c₀ ≤ y α := mem_closure_rvSimplexCyl_coord_ge hγ₀_pos hy
  have hy_le1 : ∀ α, y α ≤ 1 := fun α ↦ by
    have hsum : ∑ β : 𝒜, y β = 1 := hyS.2
    rw [← hsum]
    exact Finset.single_le_sum (fun β _ ↦ (hyS.1 β).le) (Finset.mem_univ α)
  have hmax_le : rvRatioMax x y ≤ 1 + ‖x - y‖ / c₀ := by
    rw [rvRatioMax_def]
    refine Finset.sup'_le _ _ fun α _ ↦ ?_
    have hdiff : x α / y α - 1 = (x α - y α) / y α := by
      have hy0 : y α ≠ 0 := (hyS.1 α).ne'
      field_simp [hy0]
    have hle_diff : (x α - y α) / y α ≤ ‖x - y‖ / c₀ := by
      calc (x α - y α) / y α ≤ |x α - y α| / y α :=
            div_le_div_of_nonneg_right (le_abs_self _) (hyS.1 α).le
        _ ≤ ‖x - y‖ / y α := by
            refine div_le_div_of_nonneg_right ?_ (hyS.1 α).le
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) α
        _ ≤ ‖x - y‖ / c₀ :=
            div_le_div_of_nonneg_left (norm_nonneg _) hc₀_pos (hy_ge α)
    linarith
  have hmin_ge_sub : 1 - ‖x - y‖ / c₀ ≤ rvRatioMin x y := by
    rw [rvRatioMin_def]
    refine Finset.le_inf' _ _ fun α _ ↦ ?_
    have hdiff : 1 - x α / y α = (y α - x α) / y α := by
      have hy0 : y α ≠ 0 := (hyS.1 α).ne'
      field_simp [hy0]
    have hle_diff : (y α - x α) / y α ≤ ‖x - y‖ / c₀ := by
      calc (y α - x α) / y α ≤ |x α - y α| / y α := by
            refine div_le_div_of_nonneg_right ?_ (hyS.1 α).le
            rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ ‖x - y‖ / y α := by
            refine div_le_div_of_nonneg_right ?_ (hyS.1 α).le
            simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) α
        _ ≤ ‖x - y‖ / c₀ :=
            div_le_div_of_nonneg_left (norm_nonneg _) hc₀_pos (hy_ge α)
    linarith
  have hmin_ge_c0 : c₀ ≤ rvRatioMin x y := by
    rw [rvRatioMin_def]
    refine Finset.le_inf' _ _ fun α _ ↦ ?_
    calc c₀ = c₀ / 1 := (div_one c₀).symm
      _ ≤ x α / 1 := div_le_div_of_nonneg_right (hx_ge α) zero_le_one
      _ ≤ x α / y α := div_le_div_of_nonneg_left (hxS.1 α).le (hyS.1 α) (hy_le1 α)
  have hmin_pos : 0 < rvRatioMin x y := rvRatioMin_pos hxS.1 hyS.1
  rw [rvOsc_def]
  have hsub : rvRatioMax x y / rvRatioMin x y - 1 =
      (rvRatioMax x y - rvRatioMin x y) / rvRatioMin x y := by
    field_simp [hmin_pos.ne']
  rw [hsub]
  have hnum_le : rvRatioMax x y - rvRatioMin x y ≤ 2 * (‖x - y‖ / c₀) := by linarith
  have hnum_nn : 0 ≤ 2 * (‖x - y‖ / c₀) := by positivity
  calc (rvRatioMax x y - rvRatioMin x y) / rvRatioMin x y
      ≤ (2 * (‖x - y‖ / c₀)) / rvRatioMin x y :=
        div_le_div_of_nonneg_right hnum_le hmin_pos.le
    _ ≤ (2 * (‖x - y‖ / c₀)) / c₀ :=
        div_le_div_of_nonneg_left hnum_nn hc₀_pos hmin_ge_c0
    _ = 2 * (fvMaxCS π γ₀ : ℝ) ^ 2 * ‖x - y‖ := by
        simp only [c₀, div_eq_mul_inv, inv_inv]
        ring

/-- Uniform Lipschitz bound for `rvProjAction (rvPathMatReal ω π)` on `closure Δ₀`, independent of
the Rauzy path `ω`. -/
lemma norm_rvProjAction_sub_le {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (ω : List Bool)
    {x y : 𝒜 → ℝ} (hx : x ∈ closure (rvSimplexCyl π γ₀))
    (hy : y ∈ closure (rvSimplexCyl π γ₀)) :
    ‖rvProjAction (rvPathMatReal ω π) x - rvProjAction (rvPathMatReal ω π) y‖ ≤
      2 * (fvMaxCS π γ₀ : ℝ) ^ 2 * ‖x - y‖ := by
  classical
  have hxS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hx
  have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos hy
  have hdet : (rvPathMatReal ω π).det ≠ 0 := by
    rw [det_rvPathMatReal hπ hm ω]; exact one_ne_zero
  have hBx_pos : IsPosLengthVec (rvPathMatReal ω π *ᵥ x) := by
    intro α
    have h1 : ∃ β, 1 ≤ fvPathMat ω π α β := by
      by_contra hall; push Not at hall
      have hrow : ∀ β, fvPathMat ω π α β = 0 := fun β ↦ by
        have hnn := rvPathMat_entry_nonneg ω π α β
        have hlt := hall β
        omega
      have hdet0 : (fvPathMat ω π).det = 0 := Matrix.det_eq_zero_of_row_eq_zero α hrow
      rw [det_fvPathMat hπ hm ω] at hdet0
      exact one_ne_zero hdet0
    obtain ⟨β, hβ⟩ := h1
    have hβR : (1 : ℝ) ≤ rvPathMatReal ω π α β := by
      rw [rvPathMatReal_def, Matrix.map_apply]; exact_mod_cast hβ
    have hterm : 0 < rvPathMatReal ω π α β * x β := mul_pos (by linarith) (hxS.1 β)
    calc (0 : ℝ) < rvPathMatReal ω π α β * x β := hterm
      _ ≤ ∑ δ : 𝒜, rvPathMatReal ω π α δ * x δ :=
          Finset.single_le_sum (fun δ _ ↦ mul_nonneg (rvPathMatReal_entry_nonneg ω π α δ)
            (hxS.1 δ).le) (Finset.mem_univ β)
  have hBy_pos : IsPosLengthVec (rvPathMatReal ω π *ᵥ y) := by
    intro α
    have h1 : ∃ β, 1 ≤ fvPathMat ω π α β := by
      by_contra hall; push Not at hall
      have hrow : ∀ β, fvPathMat ω π α β = 0 := fun β ↦ by
        have hnn := rvPathMat_entry_nonneg ω π α β
        have hlt := hall β
        omega
      have hdet0 : (fvPathMat ω π).det = 0 := Matrix.det_eq_zero_of_row_eq_zero α hrow
      rw [det_fvPathMat hπ hm ω] at hdet0
      exact one_ne_zero hdet0
    obtain ⟨β, hβ⟩ := h1
    have hβR : (1 : ℝ) ≤ rvPathMatReal ω π α β := by
      rw [rvPathMatReal_def, Matrix.map_apply]; exact_mod_cast hβ
    have hterm : 0 < rvPathMatReal ω π α β * y β := mul_pos (by linarith) (hyS.1 β)
    calc (0 : ℝ) < rvPathMatReal ω π α β * y β := hterm
      _ ≤ ∑ δ : 𝒜, rvPathMatReal ω π α δ * y δ :=
          Finset.single_le_sum (fun δ _ ↦ mul_nonneg (rvPathMatReal_entry_nonneg ω π α δ)
            (hyS.1 δ).le) (Finset.mem_univ β)
  have hTxS : rvProjAction (rvPathMatReal ω π) x ∈ rvSimplex 𝒜 := by
    rw [rvProjAction_def]; exact rvProj_mem_rvSimplex hBx_pos
  have hTyS : rvProjAction (rvPathMatReal ω π) y ∈ rvSimplex 𝒜 := by
    rw [rvProjAction_def]; exact rvProj_mem_rvSimplex hBy_pos
  calc ‖rvProjAction (rvPathMatReal ω π) x - rvProjAction (rvPathMatReal ω π) y‖
      ≤ rvOsc (rvProjAction (rvPathMatReal ω π) x) (rvProjAction (rvPathMatReal ω π) y) :=
        norm_sub_le_rvOsc hTxS hTyS
    _ ≤ rvOsc x y :=
        rvOsc_projAction_le (rvPathMatReal_entry_nonneg ω π) hdet hxS.1 hyS.1
    _ ≤ 2 * (fvMaxCS π γ₀ : ℝ) ^ 2 * ‖x - y‖ :=
        rvOsc_le_mul_norm_sub hπ hm hγ₀_pos hx hy

/-- Backward inverse branch map `T_η : closure Δ₀ → closure Δ₀` for a first-return word `η`. -/
noncomputable def rvBackMap {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (η : FirstReturnWord π γ₀) (y : RvCylCompact π γ₀) : RvCylCompact π γ₀ :=
  ⟨rvProjAction (rvPathMatReal η.1 π) y.1,
    rvProjAction_mapsTo_closure_rvSimplexCyl hπ hm hγ₀_pos η.2.1 η.2.2.1 y.2⟩

@[simp]
lemma rvBackMap_val {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (η : FirstReturnWord π γ₀) (y : RvCylCompact π γ₀) :
    (rvBackMap hπ hm hγ₀_pos η y).1 = rvProjAction (rvPathMatReal η.1 π) y.1 := rfl

/-- Backward transition weight `w_η(y) = rvJac π η y * ρ(T_η y) / ρ(y)` on `closure Δ₀`. -/
noncomputable def rvBackWeight (π : PermPair 𝒜) (γ₀ : List Bool)
    (η : FirstReturnWord π γ₀) (y : RvCylCompact π γ₀) : ℝ :=
  rvJac π η.1 y.1 * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal η.1 π) y.1) /
    rvInvDensity π γ₀ y.1

lemma rvBackWeight_def (π : PermPair 𝒜) (γ₀ : List Bool)
    (η : FirstReturnWord π γ₀) (y : RvCylCompact π γ₀) :
    rvBackWeight π γ₀ η y =
      rvJac π η.1 y.1 * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal η.1 π) y.1) /
        rvInvDensity π γ₀ y.1 := rfl

lemma rvBackWeight_pos {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (η : FirstReturnWord π γ₀) (y : RvCylCompact π γ₀) :
    0 < rvBackWeight π γ₀ η y := by
  have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos y.2
  have hspec := rvInvDensity_spec hπ hm hγ₀_pos hunb
  have hD_pos := rvDistConst_pos hπ hm γ₀
  have hρy_pos : 0 < rvInvDensity π γ₀ y.1 :=
    lt_of_lt_of_le (inv_pos.mpr hD_pos) (hspec.2.1 y.1 y.2).1
  have hTy_mem := rvProjAction_mapsTo_closure_rvSimplexCyl hπ hm hγ₀_pos η.2.1 η.2.2.1 y.2
  have hρTy_pos : 0 < rvInvDensity π γ₀ (rvProjAction (rvPathMatReal η.1 π) y.1) :=
    lt_of_lt_of_le (inv_pos.mpr hD_pos) (hspec.2.1 _ hTy_mem).1
  rw [rvBackWeight_def]
  exact div_pos (mul_pos (rvJac_pos hπ hm η.1 hyS.1) hρTy_pos) hρy_pos

lemma rvBackWeight_hasSum {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (y : RvCylCompact π γ₀) :
    HasSum (fun η : FirstReturnWord π γ₀ ↦ rvBackWeight π γ₀ η y) 1 := by
  have hspec := rvInvDensity_spec hπ hm hγ₀_pos hunb
  have hD_pos := rvDistConst_pos hπ hm γ₀
  have hρy_pos : 0 < rvInvDensity π γ₀ y.1 :=
    lt_of_lt_of_le (inv_pos.mpr hD_pos) (hspec.2.1 y.1 y.2).1
  have hsumm : Summable (fun η : FirstReturnWord π γ₀ ↦
      rvJac π η.1 y.1 * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal η.1 π) y.1)) :=
    rvTransferOp_summable_of_bounded hπ hm hγ₀_pos hunb hD_pos.le
      (fun z hz ↦ by
        have hb := hspec.2.1 z hz
        rw [abs_of_nonneg (le_trans (inv_nonneg.mpr hD_pos.le) hb.1)]
        exact hb.2) y.2
  have hfix : ∑' η : FirstReturnWord π γ₀,
      rvJac π η.1 y.1 * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal η.1 π) y.1) =
      rvInvDensity π γ₀ y.1 := by
    rw [← rvTransferOp_def]; exact hspec.2.2.2.2.1 y.1 y.2
  have hhs : HasSum (fun η : FirstReturnWord π γ₀ ↦
      rvJac π η.1 y.1 * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal η.1 π) y.1))
      (rvInvDensity π γ₀ y.1) := hfix ▸ hsumm.hasSum
  simpa only [rvBackWeight_def, div_eq_mul_inv, mul_inv_cancel₀ hρy_pos.ne'] using
    hhs.mul_right (rvInvDensity π γ₀ y.1)⁻¹

lemma wordMap_rvBackMap_val {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β)
    (l : List (FirstReturnWord π γ₀)) (y : RvCylCompact π γ₀) :
    (wordMap (rvBackMap hπ hm hγ₀_pos) l y).1 =
      rvProjAction (rvPathMatReal (l.reverse.map Subtype.val).flatten π) y.1 := by
  classical
  induction l generalizing y with
  | nil =>
    have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos y.2
    simp only [wordMap_nil, List.reverse_nil, List.map_nil, List.flatten_nil,
      rvPathMatReal_nil, rvProjAction_def, Matrix.one_mulVec]
    exact (rvProj_eq_self hyS).symm
  | cons η rest ih =>
    have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos y.2
    rw [wordMap_cons, ih (rvBackMap hπ hm hγ₀_pos η y), rvBackMap_val]
    have hfl : ((η :: rest).reverse.map Subtype.val).flatten =
        (rest.reverse.map Subtype.val).flatten ++ η.1 := by
      simp [List.reverse_cons, List.flatten_append]
    have hperm := rvPathPerm_flatten_map_firstReturn rest.reverse
    have hmat : rvPathMatReal ((η :: rest).reverse.map Subtype.val).flatten π =
        rvPathMatReal (rest.reverse.map Subtype.val).flatten π * rvPathMatReal η.1 π := by
      rw [hfl, rvPathMatReal_append, hperm]
    have hdet : (rvPathMatReal η.1 π).det ≠ 0 := by
      rw [det_rvPathMatReal hπ hm η.1]; exact one_ne_zero
    rw [hmat, rvProjAction_mul (rvPathMatReal_entry_nonneg η.1 π) hdet hyS.1]

lemma wordWeight_rvBackWeight_eq {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₀ : List Bool}
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀)
    (l : List (FirstReturnWord π γ₀)) (y : RvCylCompact π γ₀) :
    wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) l y =
      rvJac π (l.reverse.map Subtype.val).flatten y.1 *
        rvInvDensity π γ₀ (rvProjAction
          (rvPathMatReal (l.reverse.map Subtype.val).flatten π) y.1) /
        rvInvDensity π γ₀ y.1 := by
  classical
  have hspec := rvInvDensity_spec hπ hm hγ₀_pos hunb
  have hD_pos := rvDistConst_pos hπ hm γ₀
  induction l generalizing y with
  | nil =>
    have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos y.2
    have hρy_pos : 0 < rvInvDensity π γ₀ y.1 :=
      lt_of_lt_of_le (inv_pos.mpr hD_pos) (hspec.2.1 y.1 y.2).1
    simp only [wordWeight_nil, List.reverse_nil, List.map_nil, List.flatten_nil,
      rvPathMatReal_nil, rvProjAction_def, Matrix.one_mulVec, rvProj_eq_self hyS,
      rvJac_nil hyS, one_mul, div_self hρy_pos.ne']
  | cons η rest ih =>
    have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos y.2
    let Ty := rvBackMap hπ hm hγ₀_pos η y
    have hρTy_pos : 0 < rvInvDensity π γ₀ Ty.1 :=
      lt_of_lt_of_le (inv_pos.mpr hD_pos) (hspec.2.1 Ty.1 Ty.2).1
    have hfl : ((η :: rest).reverse.map Subtype.val).flatten =
        (rest.reverse.map Subtype.val).flatten ++ η.1 := by
      simp [List.reverse_cons, List.flatten_append]
    have hperm := rvPathPerm_flatten_map_firstReturn rest.reverse
    have hjac : rvJac π ((η :: rest).reverse.map Subtype.val).flatten y.1 =
        rvJac π η.1 y.1 * rvJac π (rest.reverse.map Subtype.val).flatten Ty.1 := by
      rw [hfl, rvJac_append hπ hm hperm hyS.1]
      rfl
    have hT : rvProjAction (rvPathMatReal ((η :: rest).reverse.map Subtype.val).flatten π) y.1 =
        rvProjAction (rvPathMatReal (rest.reverse.map Subtype.val).flatten π) Ty.1 := by
      have h1 := wordMap_rvBackMap_val hπ hm hγ₀_pos (η :: rest) y
      rw [wordMap_cons, wordMap_rvBackMap_val hπ hm hγ₀_pos rest Ty] at h1
      exact h1.symm
    rw [wordWeight_cons, ih Ty, rvBackWeight_def, hjac, hT]
    change (rvJac π η.1 y.1 * rvInvDensity π γ₀ Ty.1 / rvInvDensity π γ₀ y.1) *
        (rvJac π (rest.reverse.map Subtype.val).flatten Ty.1 *
          rvInvDensity π γ₀ (rvProjAction
            (rvPathMatReal (rest.reverse.map Subtype.val).flatten π) Ty.1) /
          rvInvDensity π γ₀ Ty.1) = _
    have hρy_pos : 0 < rvInvDensity π γ₀ y.1 :=
      lt_of_lt_of_le (inv_pos.mpr hD_pos) (hspec.2.1 y.1 y.2).1
    field_simp [hρTy_pos.ne', hρy_pos.ne']

/-- **Existence of Backward Stationary Projective Family**: for every `1 ≤ k ≤ g`, there exists a
stationary family `μ : RvCylCompact π γ₀ → ProbabilityMeasure (Proj1 (wedgeFund g k hkg))` for
`(rvBackMap, rvBackWeight, rvWordWedgeOp)` with uniform bounded distortion, TV-Lipschitzness, and
zero mass on every proper projective subspace. -/
theorem exists_rvBackProjFamily {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {g k : ℕ}
    (hk1 : 1 ≤ k) (hkg : k ≤ g)
    (e : ietSymplecticSpace π ≃ₗ[ℝ] (Fin (2 * g) → ℝ))
    (he : ∀ u v, stdSympForm g (e u) (e v) = ietSymplecticForm π u v)
    {γ₀ : List Bool} (hγ₀_loop : fvPathPerm γ₀ π = π)
    (hγ₀_pos : ∀ α β : 𝒜, 0 < fvPathMat γ₀ π α β) (hunb : IsUnbordered γ₀) :
    ∃ (μ : RvCylCompact π γ₀ → ProbabilityMeasure (Proj1 (wedgeFund g k hkg))) (D L : ℝ),
      0 < D ∧ 0 ≤ L ∧
      (∀ y : RvCylCompact π γ₀,
        (μ y : Measure (Proj1 (wedgeFund g k hkg))) =
          projStepMeasure (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀)
            (rvWordWedgeOp hπ hm hkg e he) (rvWordWedgeOp_injective hπ hm hkg e he) μ y) ∧
      (∀ (x y : RvCylCompact π γ₀) (A : Set (Proj1 (wedgeFund g k hkg))), MeasurableSet A →
        (μ x : Measure (Proj1 (wedgeFund g k hkg))).real A ≤
          D * (μ y : Measure (Proj1 (wedgeFund g k hkg))).real A) ∧
      (∀ (x y : RvCylCompact π γ₀) (A : Set (Proj1 (wedgeFund g k hkg))), MeasurableSet A →
        |(μ x : Measure (Proj1 (wedgeFund g k hkg))).real A -
          (μ y : Measure (Proj1 (wedgeFund g k hkg))).real A| ≤ L * dist x y) ∧
      (∀ (V : Submodule ℝ (wedgeFund g k hkg)), V ≠ ⊤ → ∀ y : RvCylCompact π γ₀,
        (μ y : Measure (Proj1 (wedgeFund g k hkg))) (fvProjSub V) = 0) := by
  have _ : CompactSpace (RvCylCompact π γ₀) :=
    isCompact_iff_compactSpace.mp (isCompact_closure_rvSimplexCyl hπ hm hγ₀_pos)
  have _ : Nonempty (RvCylCompact π γ₀) := nonempty_rvCylCompact hπ hm γ₀
  have hspec := rvInvDensity_spec hπ hm hγ₀_pos hunb
  set D₀ : ℝ := rvDistConst π γ₀
  set Ljac : ℝ := rvJacLipConst π γ₀
  set Lρ : ℝ := Ljac * D₀
  set Lmap : ℝ := 2 * (fvMaxCS π γ₀ : ℝ) ^ 2
  have hD₀_pos : 0 < D₀ := rvDistConst_pos hπ hm γ₀
  have hLjac_pos : 0 < Ljac := rvJacLipConst_pos hπ hm γ₀
  have hLρ_pos : 0 < Lρ := mul_pos hLjac_pos hD₀_pos
  have hLmap_pos : 0 < Lmap := by
    have hM : (0 : ℝ) < (fvMaxCS π γ₀ : ℝ) := Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm γ₀)
    positivity
  set D : ℝ := D₀ ^ 5
  set L : ℝ := Ljac * D₀ ^ 4 + Lρ * Lmap * D₀ ^ 4 + Lρ * D₀ ^ 6
  have hD_pos : 0 < D := pow_pos hD₀_pos 5
  have hL_nn : 0 ≤ L := by positivity
  have hdist : ∀ (l : List (FirstReturnWord π γ₀)) (x y : RvCylCompact π γ₀),
      wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) l x ≤
        D * wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) l y := by
    intro l x y
    rw [wordWeight_rvBackWeight_eq hπ hm hγ₀_pos hunb l x,
      wordWeight_rvBackWeight_eq hπ hm hγ₀_pos hunb l y]
    set ω := (l.reverse.map Subtype.val).flatten
    have hTx : rvProjAction (rvPathMatReal ω π) x.1 ∈ closure (rvSimplexCyl π γ₀) := by
      rw [← wordMap_rvBackMap_val hπ hm hγ₀_pos l x]
      exact (wordMap (rvBackMap hπ hm hγ₀_pos) l x).2
    have hTy : rvProjAction (rvPathMatReal ω π) y.1 ∈ closure (rvSimplexCyl π γ₀) := by
      rw [← wordMap_rvBackMap_val hπ hm hγ₀_pos l y]
      exact (wordMap (rvBackMap hπ hm hγ₀_pos) l y).2
    have hxS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos x.2
    have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos y.2
    have hj_le := rvJac_le_dist_mul hπ hm hγ₀_pos ω x.2 y.2
    have hjy_nn : 0 ≤ rvJac π ω y.1 := rvJac_nonneg ω hyS.1
    have hρx := hspec.2.1 x.1 x.2
    have hρy := hspec.2.1 y.1 y.2
    have hρTx := hspec.2.1 _ hTx
    have hρTy := hspec.2.1 _ hTy
    have hρx_pos : 0 < rvInvDensity π γ₀ x.1 := lt_of_lt_of_le (inv_pos.mpr hD₀_pos) hρx.1
    have hρy_pos : 0 < rvInvDensity π γ₀ y.1 := lt_of_lt_of_le (inv_pos.mpr hD₀_pos) hρy.1
    have hρTx_pos : 0 < rvInvDensity π γ₀ (rvProjAction (rvPathMatReal ω π) x.1) :=
      lt_of_lt_of_le (inv_pos.mpr hD₀_pos) hρTx.1
    have h1 : rvJac π ω x.1 * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal ω π) x.1) /
        rvInvDensity π γ₀ x.1 ≤ D₀ ^ 3 * rvJac π ω y.1 := by
      rw [div_le_iff₀ hρx_pos]
      calc rvJac π ω x.1 * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal ω π) x.1)
          ≤ (D₀ * rvJac π ω y.1) * D₀ :=
            mul_le_mul hj_le hρTx.2 hρTx_pos.le (mul_nonneg hD₀_pos.le hjy_nn)
        _ = D₀ ^ 3 * rvJac π ω y.1 * D₀⁻¹ := by field_simp [hD₀_pos.ne']
        _ ≤ D₀ ^ 3 * rvJac π ω y.1 * rvInvDensity π γ₀ x.1 :=
            mul_le_mul_of_nonneg_left hρx.1 (by positivity)
    have h2 : rvJac π ω y.1 ≤ D₀ ^ 2 *
        (rvJac π ω y.1 * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal ω π) y.1) /
          rvInvDensity π γ₀ y.1) := by
      rw [mul_div_assoc', le_div_iff₀ hρy_pos]
      calc rvJac π ω y.1 * rvInvDensity π γ₀ y.1
          ≤ rvJac π ω y.1 * D₀ := mul_le_mul_of_nonneg_left hρy.2 hjy_nn
        _ = D₀ ^ 2 * (rvJac π ω y.1 * D₀⁻¹) := by field_simp [hD₀_pos.ne']
        _ ≤ D₀ ^ 2 * (rvJac π ω y.1 *
              rvInvDensity π γ₀ (rvProjAction (rvPathMatReal ω π) y.1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρTy.1 hjy_nn) (by positivity)
    calc rvJac π ω x.1 * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal ω π) x.1) /
            rvInvDensity π γ₀ x.1
        ≤ D₀ ^ 3 * rvJac π ω y.1 := h1
      _ ≤ D₀ ^ 3 * (D₀ ^ 2 *
            (rvJac π ω y.1 * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal ω π) y.1) /
              rvInvDensity π γ₀ y.1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = D * (rvJac π ω y.1 * rvInvDensity π γ₀ (rvProjAction (rvPathMatReal ω π) y.1) /
            rvInvDensity π γ₀ y.1) := by simp only [D]; ring
  have hlip : ∀ (l : List (FirstReturnWord π γ₀)) (x y : RvCylCompact π γ₀),
      |wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) l x -
        wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) l y| ≤
        L * dist x y * wordWeight (rvBackMap hπ hm hγ₀_pos) (rvBackWeight π γ₀) l x := by
    intro l x y
    rw [wordWeight_rvBackWeight_eq hπ hm hγ₀_pos hunb l x,
      wordWeight_rvBackWeight_eq hπ hm hγ₀_pos hunb l y]
    set ω := (l.reverse.map Subtype.val).flatten
    set a1 := rvJac π ω x.1
    set a2 := rvJac π ω y.1
    set b1 := rvInvDensity π γ₀ (rvProjAction (rvPathMatReal ω π) x.1)
    set b2 := rvInvDensity π γ₀ (rvProjAction (rvPathMatReal ω π) y.1)
    set c1 := rvInvDensity π γ₀ x.1
    set c2 := rvInvDensity π γ₀ y.1
    have hTx : rvProjAction (rvPathMatReal ω π) x.1 ∈ closure (rvSimplexCyl π γ₀) := by
      rw [← wordMap_rvBackMap_val hπ hm hγ₀_pos l x]
      exact (wordMap (rvBackMap hπ hm hγ₀_pos) l x).2
    have hTy : rvProjAction (rvPathMatReal ω π) y.1 ∈ closure (rvSimplexCyl π γ₀) := by
      rw [← wordMap_rvBackMap_val hπ hm hγ₀_pos l y]
      exact (wordMap (rvBackMap hπ hm hγ₀_pos) l y).2
    have hxS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos x.2
    have hyS := closure_rvSimplexCyl_subset_rvSimplex hπ hm hγ₀_pos y.2
    have ha1_pos : 0 < a1 := rvJac_pos hπ hm ω hxS.1
    have ha2_pos : 0 < a2 := rvJac_pos hπ hm ω hyS.1
    have hb1 := hspec.2.1 _ hTx
    have hb2 := hspec.2.1 _ hTy
    have hc1 := hspec.2.1 x.1 x.2
    have hc2 := hspec.2.1 y.1 y.2
    have hb1_pos : 0 < b1 := lt_of_lt_of_le (inv_pos.mpr hD₀_pos) hb1.1
    have hb2_pos : 0 < b2 := lt_of_lt_of_le (inv_pos.mpr hD₀_pos) hb2.1
    have hc1_pos : 0 < c1 := lt_of_lt_of_le (inv_pos.mpr hD₀_pos) hc1.1
    have hc2_pos : 0 < c2 := lt_of_lt_of_le (inv_pos.mpr hD₀_pos) hc2.1
    have hdist_eq : dist x y = ‖x.1 - y.1‖ := by rw [Subtype.dist_eq, dist_eq_norm]
    rw [hdist_eq]
    have ha_diff : |a1 - a2| ≤ Ljac * a1 * ‖x.1 - y.1‖ := by
      rw [abs_sub_comm]
      have h := abs_rvJac_sub_le hπ hm hγ₀_pos ω y.2 x.2
      rwa [norm_sub_rev] at h
    have ha2_le : a2 ≤ D₀ * a1 := rvJac_le_dist_mul hπ hm hγ₀_pos ω y.2 x.2
    have hb_diff : |b1 - b2| ≤ Lρ * Lmap * ‖x.1 - y.1‖ := by
      calc |b1 - b2| ≤ Lρ * ‖rvProjAction (rvPathMatReal ω π) x.1 -
            rvProjAction (rvPathMatReal ω π) y.1‖ := hspec.2.2.2.1 _ hTx _ hTy
        _ ≤ Lρ * (Lmap * ‖x.1 - y.1‖) :=
            mul_le_mul_of_nonneg_left (norm_rvProjAction_sub_le hπ hm hγ₀_pos ω x.2 y.2)
              hLρ_pos.le
        _ = Lρ * Lmap * ‖x.1 - y.1‖ := by ring
    have hc_diff : |c1 - c2| ≤ Lρ * ‖x.1 - y.1‖ := hspec.2.2.2.1 x.1 x.2 y.1 y.2
    have hinv_diff : |c1⁻¹ - c2⁻¹| ≤ D₀ ^ 2 * Lρ * ‖x.1 - y.1‖ := by
      have heq : c1⁻¹ - c2⁻¹ = (c2 - c1) / (c1 * c2) := by field_simp [hc1_pos.ne', hc2_pos.ne']
      rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hc1_pos hc2_pos)]
      have hprod_ge : (D₀ ^ 2)⁻¹ ≤ c1 * c2 := by
        calc (D₀ ^ 2)⁻¹ = D₀⁻¹ * D₀⁻¹ := by field_simp [hD₀_pos.ne']
          _ ≤ c1 * c2 := mul_le_mul hc1.1 hc2.1 (inv_nonneg.mpr hD₀_pos.le) hc1_pos.le
      calc |c1 - c2| / (c1 * c2)
          ≤ (Lρ * ‖x.1 - y.1‖) / (c1 * c2) :=
            div_le_div_of_nonneg_right hc_diff (mul_pos hc1_pos hc2_pos).le
        _ ≤ (Lρ * ‖x.1 - y.1‖) / (D₀ ^ 2)⁻¹ :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge
        _ = D₀ ^ 2 * Lρ * ‖x.1 - y.1‖ := by field_simp [hD₀_pos.ne']
    have hsplit : a1 * b1 / c1 - a2 * b2 / c2 =
        (a1 - a2) * (b1 / c1) + a2 * (b1 - b2) / c1 + a2 * b2 * (c1⁻¹ - c2⁻¹) := by
      field_simp [hc1_pos.ne', hc2_pos.ne']; ring
    have ha1_le_W : a1 ≤ D₀ ^ 2 * (a1 * b1 / c1) := by
      rw [mul_div_assoc', le_div_iff₀ hc1_pos]
      calc a1 * c1 ≤ a1 * D₀ := mul_le_mul_of_nonneg_left hc1.2 ha1_pos.le
        _ = D₀ ^ 2 * (a1 * D₀⁻¹) := by field_simp [hD₀_pos.ne']
        _ ≤ D₀ ^ 2 * (a1 * b1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb1.1 ha1_pos.le) (by positivity)
    have ht1 : |(a1 - a2) * (b1 / c1)| ≤
        Ljac * D₀ ^ 4 * ‖x.1 - y.1‖ * (a1 * b1 / c1) := by
      rw [abs_mul, abs_of_pos (div_pos hb1_pos hc1_pos)]
      have hbc : b1 / c1 ≤ D₀ ^ 2 := by
        rw [div_le_iff₀ hc1_pos]
        calc b1 ≤ D₀ := hb1.2
          _ = D₀ ^ 2 * D₀⁻¹ := by field_simp [hD₀_pos.ne']
          _ ≤ D₀ ^ 2 * c1 := mul_le_mul_of_nonneg_left hc1.1 (by positivity)
      calc |a1 - a2| * (b1 / c1)
          ≤ (Ljac * a1 * ‖x.1 - y.1‖) * D₀ ^ 2 :=
            mul_le_mul ha_diff hbc (div_pos hb1_pos hc1_pos).le (by positivity)
        _ = Ljac * D₀ ^ 2 * ‖x.1 - y.1‖ * a1 := by ring
        _ ≤ Ljac * D₀ ^ 2 * ‖x.1 - y.1‖ * (D₀ ^ 2 * (a1 * b1 / c1)) :=
            mul_le_mul_of_nonneg_left ha1_le_W (by positivity)
        _ = Ljac * D₀ ^ 4 * ‖x.1 - y.1‖ * (a1 * b1 / c1) := by ring
    have ht2 : |a2 * (b1 - b2) / c1| ≤
        Lρ * Lmap * D₀ ^ 4 * ‖x.1 - y.1‖ * (a1 * b1 / c1) := by
      rw [abs_div, abs_mul, abs_of_pos ha2_pos, abs_of_pos hc1_pos]
      have hinv1 : c1⁻¹ ≤ D₀ := by
        rw [inv_le_comm₀ hc1_pos hD₀_pos]; exact hc1.1
      calc a2 * |b1 - b2| / c1
          = a2 * |b1 - b2| * c1⁻¹ := div_eq_mul_inv _ _
        _ ≤ (D₀ * a1) * (Lρ * Lmap * ‖x.1 - y.1‖) * D₀ := by
            have h12 : a2 * |b1 - b2| ≤ (D₀ * a1) * (Lρ * Lmap * ‖x.1 - y.1‖) :=
              mul_le_mul ha2_le hb_diff (abs_nonneg _) (by positivity)
            exact mul_le_mul h12 hinv1 (inv_nonneg.mpr hc1_pos.le) (by positivity)
        _ = Lρ * Lmap * D₀ ^ 2 * ‖x.1 - y.1‖ * a1 := by ring
        _ ≤ Lρ * Lmap * D₀ ^ 2 * ‖x.1 - y.1‖ * (D₀ ^ 2 * (a1 * b1 / c1)) :=
            mul_le_mul_of_nonneg_left ha1_le_W (by positivity)
        _ = Lρ * Lmap * D₀ ^ 4 * ‖x.1 - y.1‖ * (a1 * b1 / c1) := by ring
    have ht3 : |a2 * b2 * (c1⁻¹ - c2⁻¹)| ≤
        Lρ * D₀ ^ 6 * ‖x.1 - y.1‖ * (a1 * b1 / c1) := by
      rw [abs_mul, abs_mul, abs_of_pos ha2_pos, abs_of_pos hb2_pos]
      calc a2 * b2 * |c1⁻¹ - c2⁻¹|
          ≤ (D₀ * a1) * D₀ * (D₀ ^ 2 * Lρ * ‖x.1 - y.1‖) := by
            have h12 : a2 * b2 ≤ (D₀ * a1) * D₀ :=
              mul_le_mul ha2_le hb2.2 hb2_pos.le (by positivity)
            exact mul_le_mul h12 hinv_diff (abs_nonneg _) (by positivity)
        _ = Lρ * D₀ ^ 4 * ‖x.1 - y.1‖ * a1 := by ring
        _ ≤ Lρ * D₀ ^ 4 * ‖x.1 - y.1‖ * (D₀ ^ 2 * (a1 * b1 / c1)) :=
            mul_le_mul_of_nonneg_left ha1_le_W (by positivity)
        _ = Lρ * D₀ ^ 6 * ‖x.1 - y.1‖ * (a1 * b1 / c1) := by ring
    rw [hsplit]
    calc |(a1 - a2) * (b1 / c1) + a2 * (b1 - b2) / c1 + a2 * b2 * (c1⁻¹ - c2⁻¹)|
        ≤ |(a1 - a2) * (b1 / c1) + a2 * (b1 - b2) / c1| + |a2 * b2 * (c1⁻¹ - c2⁻¹)| :=
          abs_add_le _ _
      _ ≤ |(a1 - a2) * (b1 / c1)| + |a2 * (b1 - b2) / c1| + |a2 * b2 * (c1⁻¹ - c2⁻¹)| := by
          linarith [abs_add_le ((a1 - a2) * (b1 / c1)) (a2 * (b1 - b2) / c1)]
      _ ≤ Ljac * D₀ ^ 4 * ‖x.1 - y.1‖ * (a1 * b1 / c1) +
            Lρ * Lmap * D₀ ^ 4 * ‖x.1 - y.1‖ * (a1 * b1 / c1) +
            Lρ * D₀ ^ 6 * ‖x.1 - y.1‖ * (a1 * b1 / c1) := by linarith
      _ = L * ‖x.1 - y.1‖ * (a1 * b1 / c1) := by simp only [L]; ring
  have hw_pos : ∀ η y, 0 < rvBackWeight π γ₀ η y :=
    fun η y ↦ rvBackWeight_pos hπ hm hγ₀_pos hunb η y
  have hw_nn : ∀ η y, 0 ≤ rvBackWeight π γ₀ η y := fun η y ↦ (hw_pos η y).le
  have hw_sum : ∀ y, HasSum (fun η ↦ rvBackWeight π γ₀ η y) 1 :=
    fun y ↦ rvBackWeight_hasSum hπ hm hγ₀_pos hunb y
  obtain ⟨μ, hstat, hμ_dist, hμ_lip, -⟩ :=
    exists_stationary_projFamily hw_nn hw_sum (rvWordWedgeOp_injective hπ hm hkg e he)
      hD_pos.le hL_nn hdist hlip
  refine ⟨μ, D, L, hD_pos, hL_nn, hstat, hμ_dist, hμ_lip, fun V hV y ↦ ?_⟩
  exact stationary_projFamily_null_of_stronglyIrreducible hw_pos hw_sum
    (rvWordWedgeOp_injective hπ hm hkg e he)
    (stronglyIrreducible_rvWordWedgeOp hπ hm hk1 hkg e he hunb hγ₀_loop)
    hD_pos hstat hμ_dist hμ_lip hV y

end BackProjFamily

end Dynamics
