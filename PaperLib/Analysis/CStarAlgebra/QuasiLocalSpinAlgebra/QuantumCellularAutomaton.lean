module

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.Blocking
public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.TensorStack
public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.VonNeumannAut
public import PaperLib.Analysis.VonNeumannAlgebra.NearInclusion
public import PaperLib.InformationTheory.Quantum.RelativeEntropy

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Basic.Real.Basic

/-!
# Quantum Cellular Automata and Approximately Locality-Preserving Unitaries

This module defines strict quantum cellular automata (`CStarAlgebra.IsQCA`), one-dimensional
approximately locality-preserving unitaries (`CStarAlgebra.IsALPU`, `CStarAlgebra.IsVNLocalALPU`),
$\varepsilon$-nearest-neighbor automorphisms (`CStarAlgebra.IsEpsNearestNeighbor`,
`CStarAlgebra.IsVNEpsNearestNeighbor`), and reproducing decay functions
(`CStarAlgebra.IsReproducing`).

It proves closure under inversion (`CStarAlgebra.IsQCA.symm`), radius monotonicity
(`CStarAlgebra.IsQCA.mono_radius`), coarse-grained blocking (`CStarAlgebra.IsQCA.blockSpinEquiv`),
strict locality of lattice shifts (`CStarAlgebra.isQCA_spinShiftEquiv`,
`CStarAlgebra.isALPU_spinShiftEquiv`), and a non-vacuity witness on a 1D qubit chain.

All declarations in this module are proved under standard Lean axioms.
-/

public section
noncomputable section

open Filter Topology
open scoped BigOperators ComplexOrder Kronecker

namespace CStarAlgebra

/-! ### 1. Integer Intervals and Metric Balls -/

section IntIntervals

/-- Predicate asserting that `X : Set ℤ` is an order interval (`OrdConnected`). -/
def IsSpinIntInterval (X : Set ℤ) : Prop :=
  X.OrdConnected

/-- Definitional unfolding of `CStarAlgebra.IsSpinIntInterval`. -/
theorem isSpinIntInterval_def (X : Set ℤ) :
    IsSpinIntInterval X = X.OrdConnected := (rfl)

/-- Simplification characterization of `CStarAlgebra.IsSpinIntInterval`. -/
@[simp]
theorem isSpinIntInterval_iff {X : Set ℤ} :
    IsSpinIntInterval X ↔ X.OrdConnected := Iff.rfl

/-- Every singleton `{n}` is an integer interval. -/
theorem isSpinIntInterval_singleton (n : ℤ) : IsSpinIntInterval ({n} : Set ℤ) :=
  Set.ordConnected_singleton

/-- Every closed integer interval `Set.Icc a b` is an integer interval. -/
theorem isSpinIntInterval_Icc (a b : ℤ) : IsSpinIntInterval (Set.Icc a b) :=
  Set.ordConnected_Icc

/-- Every left half-infinite ray `Set.Iic n` is an integer interval. -/
theorem isSpinIntInterval_Iic (n : ℤ) : IsSpinIntInterval (Set.Iic n) :=
  Set.ordConnected_Iic

/-- Every right half-infinite ray `Set.Ici n` is an integer interval. -/
theorem isSpinIntInterval_Ici (n : ℤ) : IsSpinIntInterval (Set.Ici n) :=
  Set.ordConnected_Ici

/-- `Set.univ : Set ℤ` is an integer interval. -/
theorem isSpinIntInterval_univ : IsSpinIntInterval (Set.univ : Set ℤ) :=
  Set.ordConnected_univ

/-- Preimage of an integer interval under `(· - k : ℤ → ℤ)` is an integer interval. -/
theorem isSpinIntInterval_preimage_sub_right (k : ℤ) {X : Set ℤ} (hX : IsSpinIntInterval X) :
    IsSpinIntInterval ((fun n : ℤ ↦ n - k) ⁻¹' X) := by
  rw [isSpinIntInterval_iff, Set.ordConnected_def] at hX ⊢
  intro a ha b hb z hz
  change z - k ∈ X
  change a - k ∈ X at ha
  change b - k ∈ X at hb
  change z ∈ Set.Icc a b at hz
  rw [Set.mem_Icc] at hz
  exact hX ha hb (Set.mem_Icc.mpr ⟨by omega, by omega⟩)

end IntIntervals

/-! ### 2. Quantum Cellular Automata (QCAs) -/

section QCA

/-- A `C*`-algebra automorphism `α` of `QuasiLocalSiteAlgebra d` is a quantum cellular automaton
(QCA) with radius `R : ℝ` if `0 ≤ R` and for every finite subset `J : Finset Γ`, `α` maps
`localSubalgebra d (J : Set Γ)` into `localSubalgebra d (ballNeighborhood (J : Set Γ) R)`. -/
def IsQCA {Γ : Type*} [PseudoMetricSpace Γ] (d : Γ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ J : Finset Γ,
    (localSubalgebra d (J : Set Γ)).map α.toStarAlgHom ≤
      localSubalgebra d (ballNeighborhood (J : Set Γ) R)

/-- Definitional unfolding of `CStarAlgebra.IsQCA`. -/
theorem isQCA_def {Γ : Type*} [PseudoMetricSpace Γ] (d : Γ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (R : ℝ) :
    IsQCA d α R = (0 ≤ R ∧ ∀ J : Finset Γ,
      (localSubalgebra d (J : Set Γ)).map α.toStarAlgHom ≤
        localSubalgebra d (ballNeighborhood (J : Set Γ) R)) := (rfl)

/-- Simplification characterization of `CStarAlgebra.IsQCA`. -/
@[simp]
theorem isQCA_iff {Γ : Type*} [PseudoMetricSpace Γ] {d : Γ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {R : ℝ} :
    IsQCA d α R ↔ 0 ≤ R ∧ ∀ J : Finset Γ,
      (localSubalgebra d (J : Set Γ)).map α.toStarAlgHom ≤
        localSubalgebra d (ballNeighborhood (J : Set Γ) R) := Iff.rfl

/-- Applying a QCA `α` of radius `R` to an element supported on a finite set `J` yields an
element supported on `ballNeighborhood (J : Set Γ) R`. -/
theorem IsQCA.apply_mem {Γ : Type*} [PseudoMetricSpace Γ] {d : Γ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {R : ℝ}
    (hα : IsQCA d α R) {J : Finset Γ} {x : QuasiLocalSiteAlgebra d}
    (hx : x ∈ localSubalgebra d (J : Set Γ)) :
    α x ∈ localSubalgebra d (ballNeighborhood (J : Set Γ) R) :=
  hα.2 J ⟨x, hx, rfl⟩

/-- Monotonicity of `CStarAlgebra.IsQCA` in the radius `R`. -/
theorem IsQCA.mono_radius {Γ : Type*} [PseudoMetricSpace Γ] {d : Γ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {R₁ R₂ : ℝ}
    (hα : IsQCA d α R₁) (hR : R₁ ≤ R₂) : IsQCA d α R₂ := by
  refine ⟨hα.1.trans hR, fun J ↦ ?_⟩
  exact (hα.2 J).trans (localSubalgebra_mono d (ballNeighborhood_mono_right _ hR))

/-- A QCA of radius `R` maps every arbitrary local subalgebra `localSubalgebra d X` into
`localSubalgebra d (ballNeighborhood X R)`. -/
theorem IsQCA.map_localSubalgebra {Γ : Type*} [PseudoMetricSpace Γ] {d : Γ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {R : ℝ}
    (hα : IsQCA d α R) (X : Set Γ) :
    (localSubalgebra d X).map α.toStarAlgHom ≤
      localSubalgebra d (ballNeighborhood X R) := by
  rintro y ⟨x, hx, rfl⟩
  let S : StarSubalgebra ℂ (QuasiLocalSiteAlgebra d) :=
    { carrier := {z | α z ∈ localSubalgebra d (ballNeighborhood X R)}
      mul_mem' := fun {a b} ha hb ↦ by
        change α (a * b) ∈ localSubalgebra d (ballNeighborhood X R)
        rw [map_mul]
        exact mul_mem ha hb
      one_mem' := by
        change α 1 ∈ localSubalgebra d (ballNeighborhood X R)
        rw [map_one]
        exact one_mem _
      add_mem' := fun {a b} ha hb ↦ by
        change α (a + b) ∈ localSubalgebra d (ballNeighborhood X R)
        rw [map_add]
        exact add_mem ha hb
      zero_mem' := by
        change α 0 ∈ localSubalgebra d (ballNeighborhood X R)
        rw [map_zero]
        exact zero_mem _
      algebraMap_mem' := fun c ↦ by
        change α (algebraMap ℂ (QuasiLocalSiteAlgebra d) c) ∈
          localSubalgebra d (ballNeighborhood X R)
        rw [AlgHomClass.commutes]
        exact algebraMap_mem _ c
      star_mem' := fun {a} ha ↦ by
        change α (star a) ∈ localSubalgebra d (ballNeighborhood X R)
        rw [map_star]
        exact star_mem ha }
  have hle : localSubalgebra d X ≤ S := by
    rw [localSubalgebra_def]
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le fun z hz ↦ ?_)
      ((isClosed_localSubalgebra d (ballNeighborhood X R)).preimage
        (map_continuous α.toStarAlgHom))
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop] at hz
    obtain ⟨i, hi, a, rfl⟩ := hz
    change α (siteEmbed d i a) ∈ localSubalgebra d (ballNeighborhood X R)
    have hball : ballNeighborhood (({i} : Finset Γ) : Set Γ) R ⊆ ballNeighborhood X R := by
      simpa using ballNeighborhood_mono_left (Set.singleton_subset_iff.mpr hi) R
    exact localSubalgebra_mono d hball
      (hα.apply_mem (J := {i}) (by
        simpa using siteEmbed_mem_localSubalgebra d (Set.mem_singleton i) a))
  exact hle hx

/-- Composition of two QCAs with radii `R₁` and `R₂` is a QCA with radius `R₁ + R₂`. -/
theorem IsQCA.trans {Γ : Type*} [PseudoMetricSpace Γ] {d : Γ → ℕ+}
    {α₁ α₂ : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {R₁ R₂ : ℝ}
    (h₁ : IsQCA d α₁ R₁) (h₂ : IsQCA d α₂ R₂) :
    IsQCA d (α₁.trans α₂) (R₁ + R₂) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun J y ⟨x, hx, hy⟩ ↦ ?_⟩
  subst hy
  have hx₁ : α₁ x ∈ localSubalgebra d (ballNeighborhood (J : Set Γ) R₁) := h₁.apply_mem hx
  have hx₂ : α₂ (α₁ x) ∈
      localSubalgebra d (ballNeighborhood (ballNeighborhood (J : Set Γ) R₁) R₂) :=
    h₂.map_localSubalgebra (ballNeighborhood (J : Set Γ) R₁) ⟨α₁ x, hx₁, rfl⟩
  exact localSubalgebra_mono d (ballNeighborhood_ballNeighborhood (J : Set Γ) R₁ R₂) hx₂

/-- For any QCA `α` of radius `R` on a metric lattice `Γ`, the inverse automorphism `α.symm` is
also a QCA with radius `R`. -/
theorem IsQCA.symm {Γ : Type*} [PseudoMetricSpace Γ] {d : Γ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {R : ℝ}
    (hα : IsQCA d α R) : IsQCA d α.symm R := by
  refine ⟨hα.1, fun J y ⟨x, hx, hy⟩ ↦ ?_⟩
  subst hy
  rw [← mem_localVN_quasiLocalGNSHom_iff]
  have hcomm_gen : ∀ z ∈ localSubalgebra d (ballNeighborhood (J : Set Γ) R)ᶜ,
      Commute (quasiLocalGNSHom d (α.symm x)) (quasiLocalGNSHom d z) := by
    intro z hz
    have hdisj : Disjoint (J : Set Γ) (ballNeighborhood (ballNeighborhood (J : Set Γ) R)ᶜ R) := by
      rw [Set.disjoint_left]
      intro j hj hmem
      rw [mem_ballNeighborhood] at hmem
      rcases hmem with ⟨m, hm, hdist⟩
      apply hm
      rw [mem_ballNeighborhood]
      exact ⟨j, hj, dist_comm j m ▸ hdist⟩
    have hαz : α z ∈ localSubalgebra d (ballNeighborhood (ballNeighborhood (J : Set Γ) R)ᶜ R) :=
      hα.map_localSubalgebra (ballNeighborhood (J : Set Γ) R)ᶜ ⟨z, hz, rfl⟩
    have hcomm_α : Commute x (α z) :=
      commute_localSubalgebra_of_disjoint d hdisj hx hαz
    have hcomm_symm := hcomm_α.map α.symm
    rw [StarAlgEquiv.symm_apply_apply] at hcomm_symm
    exact hcomm_symm.map (quasiLocalGNSHom d)
  have hcomm_vn :
      quasiLocalGNSHom d (α.symm x) ∈ (localVN d (ballNeighborhood (J : Set Γ) R)ᶜ).commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro T hT
    open scoped Pointwise in
    have hstar : star (quasiLocalGNSHom d '' (localSubalgebra d (ballNeighborhood (J : Set Γ) R)ᶜ :
        Set (QuasiLocalSiteAlgebra d))) ⊆
        quasiLocalGNSHom d '' (localSubalgebra d (ballNeighborhood (J : Set Γ) R)ᶜ :
          Set (QuasiLocalSiteAlgebra d)) := by
      rintro _ ⟨z, hz, hzx⟩
      exact ⟨star z, star_mem hz, by rw [map_star, hzx, star_star]⟩
    have hT' : T ∈ (quasiLocalGNSHom d '' (localSubalgebra d (ballNeighborhood (J : Set Γ) R)ᶜ :
        Set (QuasiLocalSiteAlgebra d))).centralizer.centralizer := by
      have hT_adjoin : T ∈ VonNeumannAlgebra.adjoin
          (quasiLocalGNSHom d '' (localSubalgebra d (ballNeighborhood (J : Set Γ) R)ᶜ :
            Set (QuasiLocalSiteAlgebra d))) := by
        simpa [localVN_def] using hT
      change T ∈ (VonNeumannAlgebra.adjoin
        (quasiLocalGNSHom d '' (localSubalgebra d (ballNeighborhood (J : Set Γ) R)ᶜ :
          Set (QuasiLocalSiteAlgebra d))) :
          Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d)) at hT_adjoin
      rwa [VonNeumannAlgebra.coe_adjoin_of_star_subset hstar] at hT_adjoin
    exact (hT' _ (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hcomm_gen z hz).symm.eq)).symm
  have hmem_inf :
      quasiLocalGNSHom d (α.symm x) ∈
        (localVN d (ballNeighborhood (J : Set Γ) R)ᶜ).commutant ⊓ quasiLocalVN d :=
    VonNeumannAlgebra.mem_inf.mpr ⟨hcomm_vn, apply_mem_quasiLocalVN d (α.symm x)⟩
  rw [localVN_commutant_inf_quasiLocalVN, compl_compl] at hmem_inf
  exact hmem_inf

/-- Coarse-graining a 1D QCA of radius `R` by grouping blocks of `b` consecutive sites (`R ≤ b`)
produces a nearest-neighbor QCA (`radius = 1`) on the blocked chain `spinBlockDim d b`. -/
theorem IsQCA.blockSpinEquiv {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {R : ℝ}
    (hα : IsQCA d α R) {b : ℕ+} (hb : R ≤ (b : ℝ)) :
    IsQCA (CStarAlgebra.spinBlockDim d b)
      ((CStarAlgebra.blockSpinEquiv d b).trans
        (α.trans (CStarAlgebra.blockSpinEquiv d b).symm)) 1 := by
  refine ⟨zero_le_one, fun J y ⟨x, hx, hy⟩ ↦ ?_⟩
  subst hy
  have hx1 : CStarAlgebra.blockSpinEquiv d b x ∈
      (localSubalgebra (CStarAlgebra.spinBlockDim d b) (J : Set ℤ)).map
        (CStarAlgebra.blockSpinEquiv d b).toStarAlgHom :=
    ⟨x, hx, rfl⟩
  rw [CStarAlgebra.blockSpinEquiv_localSubalgebra] at hx1
  have hx2 : α (CStarAlgebra.blockSpinEquiv d b x) ∈
      localSubalgebra d (ballNeighborhood (CStarAlgebra.blockSiteSet b (J : Set ℤ)) R) :=
    hα.map_localSubalgebra (CStarAlgebra.blockSiteSet b (J : Set ℤ))
      ⟨CStarAlgebra.blockSpinEquiv d b x, hx1, rfl⟩
  have hx3 : (CStarAlgebra.blockSpinEquiv d b).symm (α (CStarAlgebra.blockSpinEquiv d b x)) ∈
      (localSubalgebra d (ballNeighborhood (CStarAlgebra.blockSiteSet b (J : Set ℤ)) R)).map
        (CStarAlgebra.blockSpinEquiv d b).symm.toStarAlgHom :=
    ⟨α (CStarAlgebra.blockSpinEquiv d b x), hx2, rfl⟩
  exact CStarAlgebra.blockSpinEquiv_symm_localSubalgebra_ballNeighborhood_le
    d b (J : Set ℤ) hα.1 hb hx3

end QCA

/-! ### 3. Reproducing Functions, ALPUs, and ε-Nearest-Neighbor Automorphisms -/

section ALPUAndReproducing

/-- A monotonically decreasing function `F : ℝ → ℝ` on `ℝ≥0` is reproducing on a metric lattice
`Γ` if `∑' l, F (dist n l) * F (dist l m) ≤ C * F (dist n m)` and
`sup_y ∑' x, F (dist x y) < ∞`. -/
def IsReproducing (Γ : Type*) [PseudoMetricSpace Γ] (F : ℝ → ℝ) : Prop :=
  (∀ r, 0 ≤ F r) ∧ AntitoneOn F (Set.Ici 0) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n m : Γ,
      Summable (fun l : Γ ↦ F (dist n l) * F (dist l m)) ∧
      ∑' l : Γ, F (dist n l) * F (dist l m) ≤ C * F (dist n m)) ∧
    (∃ M : ℝ, ∀ y : Γ, Summable (fun x : Γ ↦ F (dist x y)) ∧
      ∑' x : Γ, F (dist x y) ≤ M)

/-- Definitional unfolding of `CStarAlgebra.IsReproducing`. -/
theorem isReproducing_def (Γ : Type*) [PseudoMetricSpace Γ] (F : ℝ → ℝ) :
    IsReproducing Γ F =
      ((∀ r, 0 ≤ F r) ∧ AntitoneOn F (Set.Ici 0) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ n m : Γ,
          Summable (fun l : Γ ↦ F (dist n l) * F (dist l m)) ∧
          ∑' l : Γ, F (dist n l) * F (dist l m) ≤ C * F (dist n m)) ∧
        (∃ M : ℝ, ∀ y : Γ, Summable (fun x : Γ ↦ F (dist x y)) ∧
          ∑' x : Γ, F (dist x y) ≤ M)) := (rfl)

/-- Simplification characterization of `CStarAlgebra.IsReproducing`. -/
@[simp]
theorem isReproducing_iff {Γ : Type*} [PseudoMetricSpace Γ] {F : ℝ → ℝ} :
    IsReproducing Γ F ↔
      (∀ r, 0 ≤ F r) ∧ AntitoneOn F (Set.Ici 0) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ n m : Γ,
          Summable (fun l : Γ ↦ F (dist n l) * F (dist l m)) ∧
          ∑' l : Γ, F (dist n l) * F (dist l m) ≤ C * F (dist n m)) ∧
        (∃ M : ℝ, ∀ y : Γ, Summable (fun x : Γ ↦ F (dist x y)) ∧
          ∑' x : Γ, F (dist x y) ≤ M) := Iff.rfl

/-- A 1D automorphism `α` of `QuasiLocalSiteAlgebra d` is an approximately locality-preserving
unitary (ALPU) with tails `f : ℝ → ℝ` if `f` is positive and non-increasing on `[0, ∞)` with
`Tendsto f atTop (𝓝 0)`, and for every integer interval `X` and `r ≥ 0`,
`α(localSubalgebra d X)` is `f r`-nearly contained in `localSubalgebra d (ballNeighborhood X r)`. -/
def IsALPU (d : ℤ → ℕ+) (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d)
    (f : ℝ → ℝ) : Prop :=
  (∀ r ≥ 0, 0 < f r) ∧ AntitoneOn f (Set.Ici 0) ∧ Tendsto f atTop (𝓝 0) ∧
    ∀ ⦃X : Set ℤ⦄, IsSpinIntInterval X → ∀ r ≥ 0,
      VonNeumannAlgebra.IsNearSubset
        ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image α)
        (localSubalgebra d (ballNeighborhood X r) : Set (QuasiLocalSiteAlgebra d))
        (f r)

/-- Definitional unfolding of `CStarAlgebra.IsALPU`. -/
theorem isALPU_def (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (f : ℝ → ℝ) :
    IsALPU d α f =
      ((∀ r ≥ 0, 0 < f r) ∧ AntitoneOn f (Set.Ici 0) ∧ Tendsto f atTop (𝓝 0) ∧
        ∀ ⦃X : Set ℤ⦄, IsSpinIntInterval X → ∀ r ≥ 0,
          VonNeumannAlgebra.IsNearSubset
            ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image α)
            (localSubalgebra d (ballNeighborhood X r) : Set (QuasiLocalSiteAlgebra d))
            (f r)) := (rfl)

/-- Simplification characterization of `CStarAlgebra.IsALPU`. -/
@[simp]
theorem isALPU_iff {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {f : ℝ → ℝ} :
    IsALPU d α f ↔
      (∀ r ≥ 0, 0 < f r) ∧ AntitoneOn f (Set.Ici 0) ∧ Tendsto f atTop (𝓝 0) ∧
        ∀ ⦃X : Set ℤ⦄, IsSpinIntInterval X → ∀ r ≥ 0,
          VonNeumannAlgebra.IsNearSubset
            ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image α)
            (localSubalgebra d (ballNeighborhood X r) : Set (QuasiLocalSiteAlgebra d))
            (f r) := Iff.rfl

/-- Von Neumann algebra formulation of `CStarAlgebra.IsALPU` for an automorphism `α` of the
global GNS von Neumann algebra `(quasiLocalVN d).toStarSubalgebra`. -/
def IsVNLocalALPU (d : ℤ → ℕ+)
    (α : (quasiLocalVN d).toStarSubalgebra ≃⋆ₐ[ℂ] (quasiLocalVN d).toStarSubalgebra)
    (f : ℝ → ℝ) : Prop :=
  (∀ r ≥ 0, 0 < f r) ∧ AntitoneOn f (Set.Ici 0) ∧ Tendsto f atTop (𝓝 0) ∧
    ∀ ⦃X : Set ℤ⦄, IsSpinIntInterval X → ∀ r ≥ 0,
      VonNeumannAlgebra.IsNearSubset
        ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image fun x ↦
          (α ⟨quasiLocalGNSHom d x, apply_mem_quasiLocalVN d x⟩ :
            QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))
        (localVN d (ballNeighborhood X r) : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))
        (f r)

/-- Definitional unfolding of `CStarAlgebra.IsVNLocalALPU`. -/
theorem isVNLocalALPU_def (d : ℤ → ℕ+)
    (α : (quasiLocalVN d).toStarSubalgebra ≃⋆ₐ[ℂ] (quasiLocalVN d).toStarSubalgebra)
    (f : ℝ → ℝ) :
    IsVNLocalALPU d α f =
      ((∀ r ≥ 0, 0 < f r) ∧ AntitoneOn f (Set.Ici 0) ∧ Tendsto f atTop (𝓝 0) ∧
        ∀ ⦃X : Set ℤ⦄, IsSpinIntInterval X → ∀ r ≥ 0,
          VonNeumannAlgebra.IsNearSubset
            ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image fun x ↦
              (α ⟨quasiLocalGNSHom d x, apply_mem_quasiLocalVN d x⟩ :
                QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))
            (localVN d (ballNeighborhood X r) : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))
            (f r)) := (rfl)

/-- Simplification characterization of `CStarAlgebra.IsVNLocalALPU`. -/
@[simp]
theorem isVNLocalALPU_iff {d : ℤ → ℕ+}
    {α : (quasiLocalVN d).toStarSubalgebra ≃⋆ₐ[ℂ] (quasiLocalVN d).toStarSubalgebra}
    {f : ℝ → ℝ} :
    IsVNLocalALPU d α f ↔
      (∀ r ≥ 0, 0 < f r) ∧ AntitoneOn f (Set.Ici 0) ∧ Tendsto f atTop (𝓝 0) ∧
        ∀ ⦃X : Set ℤ⦄, IsSpinIntInterval X → ∀ r ≥ 0,
          VonNeumannAlgebra.IsNearSubset
            ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image fun x ↦
              (α ⟨quasiLocalGNSHom d x, apply_mem_quasiLocalVN d x⟩ :
                QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))
            (localVN d (ballNeighborhood X r) : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))
            (f r) := Iff.rfl

/-- An automorphism `α` of the quasi-local algebra `QuasiLocalSiteAlgebra d` is `ε`-nearest
neighbor if `0 ≤ ε` and `α(localSubalgebra d X)` is `ε`-nearly contained in
`localSubalgebra d (ballNeighborhood X 1)` for every integer interval `X`. -/
def IsEpsNearestNeighbor (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ ⦃X : Set ℤ⦄, IsSpinIntInterval X →
    VonNeumannAlgebra.IsNearSubset
      ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image α)
      (localSubalgebra d (ballNeighborhood X 1) : Set (QuasiLocalSiteAlgebra d))
      ε

/-- Definitional unfolding of `CStarAlgebra.IsEpsNearestNeighbor`. -/
theorem isEpsNearestNeighbor_def (d : ℤ → ℕ+)
    (α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d) (ε : ℝ) :
    IsEpsNearestNeighbor d α ε =
      (0 ≤ ε ∧ ∀ ⦃X : Set ℤ⦄, IsSpinIntInterval X →
        VonNeumannAlgebra.IsNearSubset
          ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image α)
          (localSubalgebra d (ballNeighborhood X 1) : Set (QuasiLocalSiteAlgebra d))
          ε) := (rfl)

/-- Simplification characterization of `CStarAlgebra.IsEpsNearestNeighbor`. -/
@[simp]
theorem isEpsNearestNeighbor_iff {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {ε : ℝ} :
    IsEpsNearestNeighbor d α ε ↔
      0 ≤ ε ∧ ∀ ⦃X : Set ℤ⦄, IsSpinIntInterval X →
        VonNeumannAlgebra.IsNearSubset
          ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image α)
          (localSubalgebra d (ballNeighborhood X 1) : Set (QuasiLocalSiteAlgebra d))
          ε := Iff.rfl

/-- Von Neumann algebra formulation of `ε`-nearest neighbor automorphism on
`(quasiLocalVN d).toStarSubalgebra`. -/
def IsVNEpsNearestNeighbor (d : ℤ → ℕ+)
    (α : (quasiLocalVN d).toStarSubalgebra ≃⋆ₐ[ℂ] (quasiLocalVN d).toStarSubalgebra)
    (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ ⦃X : Set ℤ⦄, IsSpinIntInterval X →
    VonNeumannAlgebra.IsNearSubset
      ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image fun x ↦
        (α ⟨quasiLocalGNSHom d x, apply_mem_quasiLocalVN d x⟩ :
          QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))
      (localVN d (ballNeighborhood X 1) : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))
      ε

/-- Definitional unfolding of `CStarAlgebra.IsVNEpsNearestNeighbor`. -/
theorem isVNEpsNearestNeighbor_def (d : ℤ → ℕ+)
    (α : (quasiLocalVN d).toStarSubalgebra ≃⋆ₐ[ℂ] (quasiLocalVN d).toStarSubalgebra)
    (ε : ℝ) :
    IsVNEpsNearestNeighbor d α ε =
      (0 ≤ ε ∧ ∀ ⦃X : Set ℤ⦄, IsSpinIntInterval X →
        VonNeumannAlgebra.IsNearSubset
          ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image fun x ↦
            (α ⟨quasiLocalGNSHom d x, apply_mem_quasiLocalVN d x⟩ :
              QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))
          (localVN d (ballNeighborhood X 1) : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))
          ε) := (rfl)

/-- Simplification characterization of `CStarAlgebra.IsVNEpsNearestNeighbor`. -/
@[simp]
theorem isVNEpsNearestNeighbor_iff {d : ℤ → ℕ+}
    {α : (quasiLocalVN d).toStarSubalgebra ≃⋆ₐ[ℂ] (quasiLocalVN d).toStarSubalgebra}
    {ε : ℝ} :
    IsVNEpsNearestNeighbor d α ε ↔
      0 ≤ ε ∧ ∀ ⦃X : Set ℤ⦄, IsSpinIntInterval X →
        VonNeumannAlgebra.IsNearSubset
          ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image fun x ↦
            (α ⟨quasiLocalGNSHom d x, apply_mem_quasiLocalVN d x⟩ :
              QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))
          (localVN d (ballNeighborhood X 1) : Set (QuasiLocalGNS d →L[ℂ] QuasiLocalGNS d))
          ε := Iff.rfl

/-- Upper bound monotonicity for ALPU tails: if `α` is an ALPU with `f`-tails and `f ≤ h` on
`[0, ∞)` where `h` is non-increasing and tends to `0` at `∞`, then `α` also has `h`-tails. -/
theorem IsALPU.mono_tails {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {f h : ℝ → ℝ}
    (hα : IsALPU d α f) (hfh : ∀ r ≥ 0, f r ≤ h r)
    (hh_anti : AntitoneOn h (Set.Ici 0)) (hh_lim : Tendsto h atTop (𝓝 0)) :
    IsALPU d α h := by
  refine ⟨fun r hr ↦ (hα.1 r hr).trans_le (hfh r hr), hh_anti, hh_lim, fun X hX r hr ↦ ?_⟩
  exact (hα.2.2.2 hX r hr).mono_eps (hfh r hr)

/-- Every 1D QCA of radius `R` is an ALPU with tails `r ↦ min 1 (exp (-(r - R)))`. -/
theorem IsQCA.isALPU {d : ℤ → ℕ+}
    {α : QuasiLocalSiteAlgebra d ≃⋆ₐ[ℂ] QuasiLocalSiteAlgebra d} {R : ℝ}
    (hα : IsQCA d α R) :
    IsALPU d α (fun r ↦ min 1 (Real.exp (-(r - R)))) := by
  refine ⟨fun r _ ↦ lt_min zero_lt_one (Real.exp_pos _), ?_, ?_, fun X _ r hr ↦ ?_⟩
  · intro r₁ _ r₂ _ h12
    exact min_le_min le_rfl (Real.exp_le_exp.mpr (by linarith))
  · have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-(r - R))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop (-R) tendsto_id))
    have hmin : Tendsto (fun r : ℝ ↦ min 1 (Real.exp (-(r - R)))) atTop (𝓝 (min 1 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).min hexp
    simpa [show min (1 : ℝ) 0 = 0 by norm_num] using hmin
  · by_cases hrR : R ≤ r
    · have hsub :
          ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image α) ⊆
            (localSubalgebra d (ballNeighborhood X r) : Set (QuasiLocalSiteAlgebra d)) := by
        rintro y ⟨x, hx, rfl⟩
        exact localSubalgebra_mono d (ballNeighborhood_mono_right X hrR)
          (hα.map_localSubalgebra X ⟨x, hx, rfl⟩)
      exact VonNeumannAlgebra.IsNearSubset.of_subset hsub
        (le_min zero_le_one (Real.exp_pos _).le)
    · have hle1 : min 1 (Real.exp (-(r - R))) = 1 :=
        min_eq_left (Real.one_le_exp (by linarith))
      change VonNeumannAlgebra.IsNearSubset
        ((localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)).image α)
        (localSubalgebra d (ballNeighborhood X r) : Set (QuasiLocalSiteAlgebra d))
        (min 1 (Real.exp (-(r - R))))
      rw [hle1]
      exact VonNeumannAlgebra.IsNearSubset.one_of_zero_mem _ (zero_mem _)

/-- The shift automorphism `spinShiftEquiv d₀ k` on a uniform 1D spin chain is a QCA of radius
`|(k : ℝ)|`. -/
theorem isQCA_spinShiftEquiv (d₀ : ℕ+) (k : ℤ) :
    IsQCA (fun _ : ℤ ↦ d₀) (spinShiftEquiv d₀ k) |(k : ℝ)| := by
  refine ⟨abs_nonneg _, fun J y ⟨x, hx, hy⟩ ↦ ?_⟩
  subst hy
  have hx' : spinShiftEquiv d₀ k x ∈
      (localSubalgebra (fun _ : ℤ ↦ d₀) (J : Set ℤ)).map (spinShiftEquiv d₀ k).toStarAlgHom :=
    ⟨x, hx, rfl⟩
  rw [spinShiftEquiv_localSubalgebra] at hx'
  refine localSubalgebra_mono _ ?_ hx'
  rintro n ⟨m, hm, rfl⟩
  rw [mem_ballNeighborhood]
  refine ⟨m, hm, ?_⟩
  rw [Int.dist_eq, abs_sub_comm]
  have hle : |(m - k) - m| ≤ |k| :=
    le_of_eq ((congrArg abs (by ring : (m - k) - m = -k)).trans (abs_neg k))
  exact_mod_cast hle

/-- The shift automorphism `spinShiftEquiv d₀ k` is an ALPU with explicit exponential tails. -/
theorem isALPU_spinShiftEquiv (d₀ : ℕ+) (k : ℤ) :
    IsALPU (fun _ : ℤ ↦ d₀) (spinShiftEquiv d₀ k) (fun r ↦ min 1 (Real.exp (-(r - |(k : ℝ)|)))) :=
  (isQCA_spinShiftEquiv d₀ k).isALPU

end ALPUAndReproducing

/-! ### 4. Non-Vacuity Witness -/

section NonVacuity

/-- Unconditional non-vacuity witness on a uniform 1D qubit chain `d₀ = 2`: the lattice shift
`spinShiftEquiv 2 1` is simultaneously a QCA of radius `1` and an ALPU with positive decreasing
tails tending to `0`, while moving a single-site Pauli-$Z$ operator at site `1` strictly out of
`{1}`. -/
theorem nonVacuity_spinShiftEquiv_isQCA_isALPU :
    let d : ℤ → ℕ+ := fun _ ↦ (2 : ℕ+)
    let α := spinShiftEquiv 2 1
    let a : LocalSpinMat d 1 := CStarMatrix.ofMatrix (Matrix.diagonal ![(1 : ℂ), -1])
    IsQCA d α 1 ∧
      IsALPU d α (fun r ↦ min 1 (Real.exp (-(r - 1)))) ∧
      α (siteEmbed d 1 a) = siteEmbed d 0 a := by
  intro d α a
  refine ⟨?_, ?_, ?_⟩
  · simpa using isQCA_spinShiftEquiv 2 1
  · simpa using isALPU_spinShiftEquiv 2 1
  · rw [spinShiftEquiv_siteEmbed, show (1 : ℤ) - 1 = 0 by norm_num]

end NonVacuity

end CStarAlgebra
