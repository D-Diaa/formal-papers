module

public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import Mathlib.Analysis.LocallyConvex.Basic

import PaperLib.Topology.Compactness.MooreSmithNet
import PaperLib.Topology.Semicontinuity.MaximumTheorem
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Topology

/-!
# Composition of Correspondences, Cellina Selections, and Lassonde's Fixed-Point Theorem

This module develops finite chains of set-valued correspondences, Minkowski-gauge partitions of
unity, the Schauder finite-dimensional approximate projection and Cellina continuous approximate
selection theorem in locally convex real topological vector spaces, Lassonde's fixed-point theorem
for Kakutani factorizable correspondences, and sharpness and non-vacuity witnesses.

## Main declarations

- `CompositionalKakutani.composeCorrespondence`,
  `CompositionalKakutani.composeCorrespondence_def`,
  `CompositionalKakutani.mem_composeCorrespondence_iff`,
  `CompositionalKakutani.composeCorrespondence_nonempty`,
  `CompositionalKakutani.composeCorrespondence_mapsTo`,
  `UpperHemicontinuousOn.compose`, `UpperHemicontinuous.compose`,
  `UpperHemicontinuousOn.isCompact_compose`: composition of set-valued correspondences and
  preservation of nonemptiness, range inclusion, upper hemicontinuity, and compact images.
- `CompositionalKakutani.composeChain`, `CompositionalKakutani.composeChain_zero`,
  `CompositionalKakutani.composeChain_one`, `CompositionalKakutani.composeChain_succ`,
  `CompositionalKakutani.composeChain_two`,
  `CompositionalKakutani.mem_composeChain_iff_exists_seq`,
  `CompositionalKakutani.composeChain_mapsTo`, `CompositionalKakutani.composeChain_nonempty`,
  `CompositionalKakutani.isCompact_composeChain`, `UpperHemicontinuousOn.composeChain`: finite
  compositional chains of correspondences and their nonemptiness, compactness, and upper
  hemicontinuity API.
- `CompositionalKakutani.exists_convex_open_symm_half`,
  `CompositionalKakutani.exists_schauderApproxProj_of_isCompact`,
  `CompositionalKakutani.exists_cellinaApprox_of_isCompact`: convex open half-neighborhoods,
  Schauder approximate projections onto finite polytopes, and Cellina continuous approximate
  selections on compact sets in locally convex real topological vector spaces.
- `CompositionalKakutani.exists_isKakutaniFixedPtOn_composeChain_of_compact_subset`,
  `CompositionalKakutani.exists_isKakutaniFixedPtOn_composeChain`,
  `CompositionalKakutani.exists_isKakutaniFixedPtOn_composeChain_of_isClosed`,
  `CompositionalKakutani.exists_isKakutaniFixedPtOn_compose_of_isClosed`: Lassonde's fixed-point
  theorem for finite compositions of compact-valued convex upper hemicontinuous correspondences.
- `CompositionalKakutani.isCompact_closure_half_Ioo`,
  `CompositionalKakutani.not_isCompact_closure_subspace_half_Ioo`,
  `CompositionalKakutani.not_exists_fixedPt_half_Ioo`,
  `CompositionalKakutani.lassondeWitnessMap₀`, `CompositionalKakutani.lassondeWitnessMap₁`,
  `CompositionalKakutani.composeCorrespondence_lassondeWitness_eq`,
  `CompositionalKakutani.exists_isKakutaniFixedPtOn_lassondeWitness`:
  sharpness counterexample on `(0, 1)` and concrete nontrivial two-step fixed-point witness.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

section CorrespondenceComposition

namespace CompositionalKakutani

/-- Composition of set-valued correspondences:
$(\Psi \circ \Phi)(x) := \bigcup_{y \in \Phi(x)} \Psi(y)$. -/
def composeCorrespondence {X Y Z : Type*} (Ψ : Y → Set Z) (Φ : X → Set Y) (x : X) : Set Z :=
  ⋃ y ∈ Φ x, Ψ y

/-- Definitional unfolding of `composeCorrespondence`. -/
lemma composeCorrespondence_def {X Y Z : Type*} (Ψ : Y → Set Z) (Φ : X → Set Y) (x : X) :
    composeCorrespondence Ψ Φ x = ⋃ y ∈ Φ x, Ψ y :=
  rfl

/-- Membership characterization of `composeCorrespondence`. -/
@[simp, grind =]
lemma mem_composeCorrespondence_iff {X Y Z : Type*} {Ψ : Y → Set Z} {Φ : X → Set Y}
    {x : X} {z : Z} :
    z ∈ composeCorrespondence Ψ Φ x ↔ ∃ y ∈ Φ x, z ∈ Ψ y := by
  simp only [composeCorrespondence, Set.mem_iUnion, exists_prop]

/-- If $\Phi(x)$ is nonempty and $\Psi(y)$ is nonempty for every $y \in \Phi(x)$, then
$(\Psi \circ \Phi)(x)$ is nonempty. -/
lemma composeCorrespondence_nonempty {X Y Z : Type*} {Ψ : Y → Set Z} {Φ : X → Set Y} {x : X}
    (hΦ : (Φ x).Nonempty) (hΨ : ∀ y ∈ Φ x, (Ψ y).Nonempty) :
    (composeCorrespondence Ψ Φ x).Nonempty := by
  rcases hΦ with ⟨y, hy⟩
  rcases hΨ y hy with ⟨z, hz⟩
  exact ⟨z, mem_composeCorrespondence_iff.mpr ⟨y, hy, hz⟩⟩

/-- If $\Phi(x) \subseteq t$ for all $x \in s$ and $\Psi(y) \subseteq u$ for all $y \in t$, then
$(\Psi \circ \Phi)(x) \subseteq u$ for all $x \in s$. -/
lemma composeCorrespondence_mapsTo {X Y Z : Type*} {Ψ : Y → Set Z} {Φ : X → Set Y}
    {s : Set X} {t : Set Y} {u : Set Z} (hΦ : ∀ x ∈ s, Φ x ⊆ t) (hΨ : ∀ y ∈ t, Ψ y ⊆ u) :
    ∀ x ∈ s, composeCorrespondence Ψ Φ x ⊆ u := by
  intro x hx z hz
  rcases mem_composeCorrespondence_iff.mp hz with ⟨y, hyΦ, hzΨ⟩
  exact hΨ y (hΦ x hx hyΦ) hzΨ

end CompositionalKakutani

open CompositionalKakutani

/-- Composition of upper hemicontinuous correspondences on subsets: if $\Phi$ is upper
hemicontinuous on $s$ with $\Phi(x) \subseteq t$ for all $x \in s$ and $\Psi$ is upper
hemicontinuous on $t$, then $\Psi \circ \Phi$ is upper hemicontinuous on $s$. -/
theorem UpperHemicontinuousOn.compose {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {s : Set X} {t : Set Y} {Ψ : Y → Set Z} {Φ : X → Set Y}
    (hΨ : UpperHemicontinuousOn Ψ t) (hΦ : UpperHemicontinuousOn Φ s)
    (hΦt : ∀ x ∈ s, Φ x ⊆ t) :
    UpperHemicontinuousOn (composeCorrespondence Ψ Φ) s := by
  classical
  rw [upperHemicontinuousOn_iff_exists_open]
  intro x hx W hWo hsub
  have hΨ_loc : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧
      (y ∈ Φ x → y ∈ V ∧ ∀ y' ∈ t, y' ∈ V → Ψ y' ⊆ W) := by
    intro y
    by_cases hy : y ∈ Φ x
    · have hΨyW : Ψ y ⊆ W := fun z hz ↦ hsub (mem_composeCorrespondence_iff.mpr ⟨y, hy, hz⟩)
      obtain ⟨V, hVo, hyV, hVsub⟩ :=
        (upperHemicontinuousOn_iff_exists_open.mp hΨ) y (hΦt x hx hy) W hWo hΨyW
      exact ⟨V, hVo, fun _ ↦ ⟨hyV, hVsub⟩⟩
    · exact ⟨∅, isOpen_empty, fun h ↦ (hy h).elim⟩
  choose V hVo hVspec using hΨ_loc
  let O : Set Y := ⋃ y ∈ Φ x, V y
  have hOo : IsOpen O := isOpen_biUnion fun y _ ↦ hVo y
  have hΦO : Φ x ⊆ O := fun y hy ↦ Set.mem_biUnion hy (hVspec y hy).1
  obtain ⟨U, hUo, hxU, hUsub⟩ := (upperHemicontinuousOn_iff_exists_open.mp hΦ) x hx O hOo hΦO
  refine ⟨U, hUo, hxU, fun x' hx's hx'U z hz ↦ ?_⟩
  rcases mem_composeCorrespondence_iff.mp hz with ⟨y', hy'Φ, hzΨ⟩
  rcases Set.mem_iUnion₂.mp (hUsub x' hx's hx'U hy'Φ) with ⟨y, hyΦ, hy'V⟩
  exact (hVspec y hyΦ).2 y' (hΦt x' hx's hy'Φ) hy'V hzΨ

/-- Global composition of upper hemicontinuous correspondences: if $\Phi : X \to \mathcal{P}(Y)$
and $\Psi : Y \to \mathcal{P}(Z)$ are upper hemicontinuous, then $\Psi \circ \Phi$ is upper
hemicontinuous. -/
theorem UpperHemicontinuous.compose {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {Ψ : Y → Set Z} {Φ : X → Set Y} (hΨ : UpperHemicontinuous Ψ)
    (hΦ : UpperHemicontinuous Φ) :
    UpperHemicontinuous (composeCorrespondence Ψ Φ) :=
  upperHemicontinuousOn_univ_iff.mp
    ((hΨ.upperHemicontinuousOn Set.univ).compose (hΦ.upperHemicontinuousOn Set.univ)
      (fun _ _ ↦ Set.subset_univ _))

/-- If $\Phi(x) \subseteq t$ is compact and $\Psi$ is upper hemicontinuous on $t$ with compact
values on $\Phi(x)$, then $(\Psi \circ \Phi)(x)$ is compact. -/
theorem UpperHemicontinuousOn.isCompact_compose {X Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {Ψ : Y → Set Z} {Φ : X → Set Y} {t : Set Y} {x : X}
    (hΨ : UpperHemicontinuousOn Ψ t) (hΦt : Φ x ⊆ t) (hΦ_cpt : IsCompact (Φ x))
    (hΨ_cpt : ∀ y ∈ Φ x, IsCompact (Ψ y)) :
    IsCompact (composeCorrespondence Ψ Φ x) :=
  (hΨ.mono hΦt).isCompact_biUnion hΦ_cpt hΨ_cpt

namespace CompositionalKakutani

/-- Finite composition chain of correspondences $\Gamma_0, \dots, \Gamma_{n-1}$ on $V$, with
the $0$-step chain given by $x \mapsto \{x\}$. -/
def composeChain {V : Type*} : (n : ℕ) → (Fin n → V → Set V) → V → Set V
  | 0, _ => fun x ↦ {x}
  | n + 1, Γ => composeCorrespondence (Γ (Fin.last n)) (composeChain n (fun r ↦ Γ r.castSucc))

/-- Zero-step chain evaluation: `composeChain 0 Γ x = {x}`. -/
@[simp]
lemma composeChain_zero {V : Type*} (Γ : Fin 0 → V → Set V) (x : V) :
    composeChain 0 Γ x = {x} :=
  rfl

/-- One-step chain evaluation: `composeChain 1 Γ x = Γ 0 x`. -/
@[simp]
lemma composeChain_one {V : Type*} (Γ : Fin 1 → V → Set V) (x : V) :
    composeChain 1 Γ x = Γ 0 x := by
  ext z
  simp [composeChain]

/-- Recursive unfolding formula for `composeChain (n + 1)`. -/
lemma composeChain_succ {V : Type*} (n : ℕ) (Γ : Fin (n + 1) → V → Set V) :
    composeChain (n + 1) Γ =
      composeCorrespondence (Γ (Fin.last n)) (composeChain n (fun r ↦ Γ r.castSucc)) :=
  rfl

/-- Two-step chain evaluation: `composeChain 2 Γ = composeCorrespondence (Γ 1) (Γ 0)`. -/
lemma composeChain_two {V : Type*} (Γ : Fin 2 → V → Set V) :
    composeChain 2 Γ = composeCorrespondence (Γ 1) (Γ 0) := by
  ext x z
  simp [composeChain_succ]

/-- Membership in `composeChain n Γ x` holds if and only if there exists a finite trajectory
$u : \mathrm{Fin}(n + 1) \to V$ starting at $u_0 = x$, ending at $u_n = z$, and satisfying
$u_{r+1} \in \Gamma_r(u_r)$ for every $r : \mathrm{Fin}\,n$. -/
lemma mem_composeChain_iff_exists_seq {V : Type*} :
    ∀ {n : ℕ} {Γ : Fin n → V → Set V} {x z : V},
      z ∈ composeChain n Γ x ↔
        ∃ u : Fin (n + 1) → V, u 0 = x ∧ u (Fin.last n) = z ∧
          ∀ r : Fin n, u r.succ ∈ Γ r (u r.castSucc)
  | 0, Γ, x, z => by
    simp only [composeChain_zero, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨fun _ ↦ z, rfl, rfl, fun r ↦ r.elim0⟩
    · rintro ⟨u, h0, hlast, -⟩
      exact hlast.symm.trans h0
  | n + 1, Γ, x, z => by
    rw [composeChain_succ, mem_composeCorrespondence_iff]
    constructor
    · rintro ⟨y, hy, hz⟩
      rcases (@mem_composeChain_iff_exists_seq V n (fun r ↦ Γ r.castSucc) x y).mp hy with
        ⟨v, hv0, hvlast, hvstep⟩
      refine ⟨Fin.snoc v z, ?_, by simp, ?_⟩
      · rw [Fin.snoc_apply_zero, hv0]
      · refine Fin.lastCases ?_ (fun r ↦ ?_)
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hvlast]
          exact hz
        · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hvstep r
    · rintro ⟨u, hu0, hulast, hustep⟩
      refine ⟨u (Fin.last n).castSucc, ?_, ?_⟩
      · refine (@mem_composeChain_iff_exists_seq V n (fun r ↦ Γ r.castSucc) x
            (u (Fin.last n).castSucc)).mpr ⟨fun i ↦ u i.castSucc, hu0, rfl, fun r ↦ ?_⟩
        dsimp only
        rw [Fin.castSucc_succ]
        exact hustep r.castSucc
      · have hlast := hustep (Fin.last n)
        rwa [Fin.succ_last, hulast] at hlast

/-- Range inclusion for `composeChain`: if $\Gamma_r$ maps $U_r$ into $U_{r+1}$ for each
$r : \mathrm{Fin}\,n$, then `composeChain n Γ` maps $U_0$ into $U_n$. -/
lemma composeChain_mapsTo {V : Type*} :
    ∀ {n : ℕ} {Γ : Fin n → V → Set V} {U : Fin (n + 1) → Set V},
      (∀ r : Fin n, ∀ x ∈ U r.castSucc, Γ r x ⊆ U r.succ) →
      ∀ x ∈ U 0, composeChain n Γ x ⊆ U (Fin.last n)
  | 0, _, _, _, x, hx => by
    intro z hz
    simp only [composeChain_zero, Set.mem_singleton_iff] at hz
    subst hz
    exact hx
  | n + 1, Γ, U, hmaps, x, hx => by
    rw [composeChain_succ]
    refine composeCorrespondence_mapsTo
      (composeChain_mapsTo (U := fun i ↦ U i.castSucc) (fun r ↦ hmaps r.castSucc))
      (hmaps (Fin.last n)) x hx

/-- Nonemptiness of `composeChain`: if $\Gamma_r(x)$ is nonempty and contained in $U_{r+1}$ for
each $r : \mathrm{Fin}\,n$ and $x \in U_r$, then `composeChain n Γ x` is nonempty for all
$x \in U_0$. -/
lemma composeChain_nonempty {V : Type*} :
    ∀ {n : ℕ} {Γ : Fin n → V → Set V} {U : Fin (n + 1) → Set V},
      (∀ r : Fin n, ∀ x ∈ U r.castSucc, Γ r x ⊆ U r.succ) →
      (∀ r : Fin n, ∀ x ∈ U r.castSucc, (Γ r x).Nonempty) →
      ∀ x ∈ U 0, (composeChain n Γ x).Nonempty
  | 0, _, _, _, _, x, _ => by
    simp [composeChain_zero]
  | n + 1, Γ, U, hmaps, hne, x, hx => by
    rw [composeChain_succ]
    refine composeCorrespondence_nonempty
      (composeChain_nonempty (U := fun i ↦ U i.castSucc) (fun r ↦ hmaps r.castSucc)
        (fun r ↦ hne r.castSucc) x hx)
      (fun y hy ↦ hne (Fin.last n) y (composeChain_mapsTo (U := fun i ↦ U i.castSucc)
        (fun r ↦ hmaps r.castSucc) x hx hy))

/-- Compactness of values of `composeChain`: if each $\Gamma_r$ is upper hemicontinuous on $U_r$
with compact values contained in $U_{r+1}$, then `composeChain n Γ x` is compact for every
$x \in U_0$. -/
lemma isCompact_composeChain {V : Type*} [TopologicalSpace V] :
    ∀ {n : ℕ} {Γ : Fin n → V → Set V} {U : Fin (n + 1) → Set V},
      (∀ r : Fin n, UpperHemicontinuousOn (Γ r) (U r.castSucc)) →
      (∀ r : Fin n, ∀ x ∈ U r.castSucc, Γ r x ⊆ U r.succ) →
      (∀ r : Fin n, ∀ x ∈ U r.castSucc, IsCompact (Γ r x)) →
      ∀ x ∈ U 0, IsCompact (composeChain n Γ x)
  | 0, _, _, _, _, _, _, _ => by
    simp [composeChain_zero]
  | n + 1, Γ, U, huhc, hmaps, hcpt, x, hx => by
    rw [composeChain_succ]
    have hpre_maps := composeChain_mapsTo (U := fun i ↦ U i.castSucc) (fun r ↦ hmaps r.castSucc)
    have hpre_cpt := isCompact_composeChain (U := fun i ↦ U i.castSucc)
      (fun r ↦ huhc r.castSucc) (fun r ↦ hmaps r.castSucc) (fun r ↦ hcpt r.castSucc) x hx
    exact (huhc (Fin.last n)).isCompact_compose (hpre_maps x hx) hpre_cpt
      (fun y hy ↦ hcpt (Fin.last n) y (hpre_maps x hx hy))

end CompositionalKakutani

/-- Upper hemicontinuity of `composeChain n Γ` on $U_0$: if each $\Gamma_r$ is upper
hemicontinuous on $U_r$ and maps $U_r$ into $U_{r+1}$, then `composeChain n Γ` is upper
hemicontinuous on $U_0$. -/
theorem UpperHemicontinuousOn.composeChain {V : Type*} [TopologicalSpace V] :
    ∀ {n : ℕ} {Γ : Fin n → V → Set V} {U : Fin (n + 1) → Set V},
      (∀ r : Fin n, UpperHemicontinuousOn (Γ r) (U r.castSucc)) →
      (∀ r : Fin n, ∀ x ∈ U r.castSucc, Γ r x ⊆ U r.succ) →
      UpperHemicontinuousOn (composeChain n Γ) (U 0)
  | 0, _, U, _, _ => by
    change UpperHemicontinuousOn (fun x : V ↦ {x}) (U 0)
    exact continuous_id.upperHemicontinuous.upperHemicontinuousOn (U 0)
  | n + 1, Γ, U, huhc, hmaps => by
    rw [composeChain_succ]
    exact (huhc (Fin.last n)).compose
      (UpperHemicontinuousOn.composeChain (U := fun i ↦ U i.castSucc)
        (fun r ↦ huhc r.castSucc) (fun r ↦ hmaps r.castSucc))
      (composeChain_mapsTo (U := fun i ↦ U i.castSucc) (fun r ↦ hmaps r.castSucc))

end CorrespondenceComposition

namespace CompositionalKakutani

section PartitionOfUnityAndApproximation

private lemma half_smul_isOpen_convex_symm_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousSMul ℝ V] {W : Set V}
    (hW_open : IsOpen W) (h0W : (0 : V) ∈ W) (hW_conv : Convex ℝ W)
    (hW_symm : ∀ w ∈ W, -w ∈ W) :
    IsOpen ((1 / 2 : ℝ) • W) ∧ (0 : V) ∈ (1 / 2 : ℝ) • W ∧ Convex ℝ ((1 / 2 : ℝ) • W) ∧
      (∀ v ∈ (1 / 2 : ℝ) • W, -v ∈ (1 / 2 : ℝ) • W) ∧
      (1 / 2 : ℝ) • W + (1 / 2 : ℝ) • W ⊆ W := by
  refine ⟨hW_open.smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), ?_, hW_conv.smul (1 / 2), ?_, ?_⟩
  · exact ⟨0, h0W, smul_zero _⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨-w, hW_symm w hw, smul_neg (1 / 2 : ℝ) w⟩
  · rintro _ ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    exact hW_conv hw₁ hw₂ (by norm_num) (by norm_num) (by norm_num)

private lemma half_smul_isOpen_convex_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousSMul ℝ V] {W : Set V}
    (hW_open : IsOpen W) (h0W : (0 : V) ∈ W) (hW_conv : Convex ℝ W) :
    IsOpen ((1 / 2 : ℝ) • W) ∧ (0 : V) ∈ (1 / 2 : ℝ) • W ∧ Convex ℝ ((1 / 2 : ℝ) • W) ∧
      (1 / 2 : ℝ) • W + (1 / 2 : ℝ) • W ⊆ W := by
  refine ⟨hW_open.smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), ?_, hW_conv.smul (1 / 2), ?_⟩
  · exact ⟨0, h0W, smul_zero _⟩
  · rintro _ ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
    exact hW_conv hw₁ hw₂ (by norm_num) (by norm_num) (by norm_num)

/-- In a real topological vector space $V$, every symmetric convex open neighborhood $W$ of $0$
admits a symmetric convex open neighborhood $M$ of $0$ (specifically $M = \frac{1}{2} W$)
satisfying $M + M \subseteq W$. -/
lemma exists_convex_open_symm_half {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousSMul ℝ V] {W : Set V}
    (hW_open : IsOpen W) (h0W : (0 : V) ∈ W) (hW_conv : Convex ℝ W)
    (hW_symm : ∀ w ∈ W, -w ∈ W) :
    ∃ M : Set V, IsOpen M ∧ (0 : V) ∈ M ∧ Convex ℝ M ∧ (∀ v ∈ M, -v ∈ M) ∧ M + M ⊆ W :=
  ⟨(1 / 2 : ℝ) • W, half_smul_isOpen_convex_symm_add hW_open h0W hW_conv hW_symm⟩

private noncomputable def gaugeWeight {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : Set V) (w u : V) : ℝ :=
  max 0 (1 - gauge M (u - w))

private lemma gaugeWeight_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : Set V) (w u : V) : 0 ≤ gaugeWeight M w u :=
  le_max_left 0 _

private lemma continuous_gaugeWeight {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {M : Set V} (hM_conv : Convex ℝ M) (hM_open : IsOpen M) (h0M : (0 : V) ∈ M) (w : V) :
    Continuous (gaugeWeight M w) := by
  have hg : Continuous (gauge M) := continuous_gauge hM_conv (hM_open.mem_nhds h0M)
  exact continuous_const.max (continuous_const.sub (hg.comp (continuous_id.sub continuous_const)))

private lemma gaugeWeight_pos_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousSMul ℝ V] {M : Set V}
    (hM_conv : Convex ℝ M) (h0M : (0 : V) ∈ M) (hM_open : IsOpen M) {w u : V} :
    0 < gaugeWeight M w u ↔ u - w ∈ M := by
  rw [gaugeWeight, lt_max_iff]
  simp only [lt_self_iff_false, false_or, sub_pos]
  rw [← Set.mem_ofPred_eq (p := fun x ↦ gauge M x < 1),
    setOfPred_gauge_lt_one_eq_self_of_isOpen hM_conv h0M hM_open]

private noncomputable def gaugePartitionMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : Set V) (s : Finset V) (z : V → V) (u : V) : V :=
  ∑ w ∈ s, (gaugeWeight M w u / ∑ w' ∈ s, gaugeWeight M w' u) • z w

private lemma continuousOn_gaugePartitionMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {M : Set V} {s : Finset V} {z : V → V} {A : Set V}
    (hM_conv : Convex ℝ M) (hM_open : IsOpen M) (h0M : (0 : V) ∈ M)
    (hcov : A ⊆ ⋃ w ∈ s, {u : V | u - w ∈ M}) :
    ContinuousOn (gaugePartitionMap M s z) A := by
  refine continuousOn_finsetSum s fun w _ ↦ ContinuousOn.smul ?_ continuousOn_const
  refine ContinuousOn.div (continuous_gaugeWeight hM_conv hM_open h0M w).continuousOn
    (continuousOn_finsetSum s fun w' _ ↦
      (continuous_gaugeWeight hM_conv hM_open h0M w').continuousOn)
    fun u hu ↦ ne_of_gt ?_
  rcases Set.mem_iUnion₂.mp (hcov hu) with ⟨w₀, hw₀, huw₀⟩
  have hpos : 0 < gaugeWeight M w₀ u :=
    (gaugeWeight_pos_iff hM_conv h0M hM_open).mpr huw₀
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun w' _ ↦ gaugeWeight_nonneg M w' u) hw₀)

private lemma gaugePartitionMap_weights {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousSMul ℝ V] {M : Set V} {s : Finset V} (z : V → V)
    {A : Set V} (hM_conv : Convex ℝ M) (h0M : (0 : V) ∈ M) (hM_open : IsOpen M)
    (hcov : A ⊆ ⋃ w ∈ s, {u : V | u - w ∈ M}) {u : V} (hu : u ∈ A) :
    let T : Finset V := @Finset.filter V (fun w ↦ u - w ∈ M) (Classical.decPred _) s
    (∀ w ∈ T, 0 ≤ gaugeWeight M w u / ∑ w' ∈ s, gaugeWeight M w' u) ∧
    (∑ w ∈ T, gaugeWeight M w u / ∑ w' ∈ s, gaugeWeight M w' u = 1) ∧
    gaugePartitionMap M s z u =
      ∑ w ∈ T, (gaugeWeight M w u / ∑ w' ∈ s, gaugeWeight M w' u) • z w := by
  classical
  intro T
  rcases Set.mem_iUnion₂.mp (hcov hu) with ⟨w₀, hw₀, huw₀⟩
  have hD_pos : 0 < ∑ w' ∈ s, gaugeWeight M w' u :=
    lt_of_lt_of_le ((gaugeWeight_pos_iff hM_conv h0M hM_open).mpr huw₀)
      (Finset.single_le_sum (fun w' _ ↦ gaugeWeight_nonneg M w' u) hw₀)
  have hzero : ∀ w ∈ s, w ∉ T → gaugeWeight M w u / ∑ w' ∈ s, gaugeWeight M w' u = 0 := by
    intro w hws hwT
    have hnot : ¬ (u - w ∈ M) := fun hmem ↦ hwT (Finset.mem_filter.mpr ⟨hws, hmem⟩)
    have hle : gaugeWeight M w u ≤ 0 :=
      not_lt.mp (fun hlt ↦ hnot ((gaugeWeight_pos_iff hM_conv h0M hM_open).mp hlt))
    have heq : gaugeWeight M w u = 0 := le_antisymm hle (gaugeWeight_nonneg M w u)
    simp [heq]
  have hsum_sub : ∑ w ∈ T, gaugeWeight M w u / ∑ w' ∈ s, gaugeWeight M w' u =
      ∑ w ∈ s, gaugeWeight M w u / ∑ w' ∈ s, gaugeWeight M w' u :=
    Finset.sum_subset (Finset.filter_subset _ s) hzero
  refine ⟨fun w _ ↦ div_nonneg (gaugeWeight_nonneg M w u) hD_pos.le, ?_, ?_⟩
  · rw [hsum_sub, ← Finset.sum_div, div_self hD_pos.ne']
  · exact (Finset.sum_subset (Finset.filter_subset _ s)
      (fun w hws hwT ↦ by simp [hzero w hws hwT])).symm

/-- **Schauder Approximate Projection**: in a real topological vector space $V$, given a compact
set $K \subseteq U \subseteq V$ with $U$ convex and a convex open neighborhood $W_0$ of $0$, there
exist a finite subset $S_0 \subseteq K$ (nonempty whenever $K$ is nonempty) and a map
$\pi : V \to V$ that is continuous on $K + \frac{1}{2} W_0$, maps $K + \frac{1}{2} W_0$ into
$\mathrm{conv}(S_0) \subseteq U$, and satisfies $v - \pi(v) \in W_0$ for all
$v \in K + \frac{1}{2} W_0$. -/
theorem exists_schauderApproxProj_of_isCompact {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {K U W₀ : Set V} (hK_cpt : IsCompact K) (hU_conv : Convex ℝ U) (hKU : K ⊆ U)
    (hW₀_open : IsOpen W₀) (h0W₀ : (0 : V) ∈ W₀) (hW₀_conv : Convex ℝ W₀) :
    ∃ (S₀ : Finset V) (π : V → V),
      (S₀ : Set V) ⊆ K ∧ (K.Nonempty → S₀.Nonempty) ∧
      ContinuousOn π (K + (1 / 2 : ℝ) • W₀) ∧
      Set.MapsTo π (K + (1 / 2 : ℝ) • W₀) (convexHull ℝ (S₀ : Set V)) ∧
      convexHull ℝ (S₀ : Set V) ⊆ U ∧
      ∀ v ∈ K + (1 / 2 : ℝ) • W₀, v - π v ∈ W₀ := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · refine ⟨∅, id, by simp, fun h ↦ (Set.not_nonempty_empty h).elim, ?_, ?_, ?_, ?_⟩
    · simp [Set.empty_add]
    · simp [Set.empty_add, Set.MapsTo]
    · simp
    · simp [Set.empty_add]
  · obtain ⟨hW₁_open, h0W₁, _, hW₁_add⟩ := half_smul_isOpen_convex_add hW₀_open h0W₀ hW₀_conv
    have hnhds : ∀ s ∈ K, {x : V | x - s ∈ (1 / 2 : ℝ) • W₀} ∈ 𝓝 s := fun s _ ↦
      (hW₁_open.preimage (continuous_id.sub continuous_const)).mem_nhds (by simpa using h0W₁)
    obtain ⟨S₀, hS₀K, hS₀_cov⟩ := hK_cpt.elim_nhds_subcover _ hnhds
    have hS₀_ne : S₀.Nonempty := by
      rcases hK_ne with ⟨k, hk⟩
      rcases Set.mem_iUnion₂.mp (hS₀_cov hk) with ⟨s, hs, -⟩
      exact ⟨s, hs⟩
    have hcov_ext : K + (1 / 2 : ℝ) • W₀ ⊆ ⋃ s ∈ S₀, {v : V | v - s ∈ W₀} := by
      rintro v ⟨k, hkK, w₁, hw₁, rfl⟩
      rcases Set.mem_iUnion₂.mp (hS₀_cov hkK) with ⟨s, hs, hks⟩
      refine Set.mem_iUnion₂.mpr ⟨s, hs, ?_⟩
      change k + w₁ - s ∈ W₀
      have hks' : k - s ∈ (1 / 2 : ℝ) • W₀ := hks
      have heq : k + w₁ - s = (k - s) + w₁ := by abel
      rw [heq]
      exact hW₁_add (Set.add_mem_add hks' hw₁)
    let π : V → V := gaugePartitionMap W₀ S₀ id
    refine ⟨S₀, π, hS₀K, fun _ ↦ hS₀_ne,
      continuousOn_gaugePartitionMap hW₀_conv hW₀_open h0W₀ hcov_ext, ?_,
      convexHull_min (Set.Subset.trans hS₀K hKU) hU_conv, ?_⟩
    · intro v hv
      obtain ⟨hnn, hsum, hπ⟩ := gaugePartitionMap_weights id hW₀_conv h0W₀ hW₀_open hcov_ext hv
      change gaugePartitionMap W₀ S₀ id v ∈ convexHull ℝ (S₀ : Set V)
      rw [hπ]
      exact (convex_convexHull ℝ (S₀ : Set V)).sum_mem (fun s hs ↦ hnn s hs) hsum
        fun s hs ↦ subset_convexHull ℝ _ (Finset.mem_filter.mp hs).1
    · intro v hv
      obtain ⟨hnn, hsum, hπ⟩ := gaugePartitionMap_weights id hW₀_conv h0W₀ hW₀_open hcov_ext hv
      let T := S₀.filter (fun s ↦ v - s ∈ W₀)
      have heq : v - π v = ∑ s ∈ T, (gaugeWeight W₀ s v / ∑ s' ∈ S₀, gaugeWeight W₀ s' v) •
          (v - s) := by
        change v - gaugePartitionMap W₀ S₀ id v = _
        rw [hπ]
        calc
          v - ∑ s ∈ T, (gaugeWeight W₀ s v / ∑ s' ∈ S₀, gaugeWeight W₀ s' v) • s
            = (∑ s ∈ T, gaugeWeight W₀ s v / ∑ s' ∈ S₀, gaugeWeight W₀ s' v) • v -
                ∑ s ∈ T, (gaugeWeight W₀ s v / ∑ s' ∈ S₀, gaugeWeight W₀ s' v) • s := by
              rw [hsum, one_smul]
          _ = ∑ s ∈ T, ((gaugeWeight W₀ s v / ∑ s' ∈ S₀, gaugeWeight W₀ s' v) • v -
                (gaugeWeight W₀ s v / ∑ s' ∈ S₀, gaugeWeight W₀ s' v) • s) := by
              rw [Finset.sum_smul, Finset.sum_sub_distrib]
          _ = ∑ s ∈ T, (gaugeWeight W₀ s v / ∑ s' ∈ S₀, gaugeWeight W₀ s' v) • (v - s) := by
              refine Finset.sum_congr rfl fun s _ ↦ (smul_sub _ _ _).symm
      rw [heq]
      exact hW₀_conv.sum_mem (fun s hs ↦ hnn s hs) hsum fun s hs ↦ (Finset.mem_filter.mp hs).2

/-- **Cellina Continuous Approximate Selection**: in a locally convex real topological vector
space $V$, let $K \subseteq V$ be compact, let $C \subseteq V$ be convex, let $\Psi : V \to
\mathcal{P}(V)$ be upper hemicontinuous on $K$ with nonempty convex values contained in $C$, let
$V_0 \in \mathcal{N}(0)$, and let $W_0 \subseteq V$ be a convex open neighborhood of $0$. Then
there exists a map $g : V \to V$ continuous on $K$ mapping $K$ into $C$ such that for every
$u \in K$, there exist $x \in K$ with $u - x \in V_0$ and $y \in \Psi(x)$ with
$g(u) - y \in W_0$. -/
theorem exists_cellinaApprox_of_isCompact {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {K C : Set V} {Ψ : V → Set V} (hK_cpt : IsCompact K) (hC_conv : Convex ℝ C)
    (hΨ_uhc : UpperHemicontinuousOn Ψ K) (hΨ_ne : ∀ x ∈ K, (Ψ x).Nonempty)
    (hΨ_conv : ∀ x ∈ K, Convex ℝ (Ψ x)) (hΨ_sub : ∀ x ∈ K, Ψ x ⊆ C)
    {V₀ W₀ : Set V} (hV₀ : V₀ ∈ 𝓝 (0 : V))
    (hW₀_open : IsOpen W₀) (h0W₀ : (0 : V) ∈ W₀) (hW₀_conv : Convex ℝ W₀) :
    ∃ g : V → V, ContinuousOn g K ∧ Set.MapsTo g K C ∧
      ∀ u ∈ K, ∃ x ∈ K, u - x ∈ V₀ ∧ ∃ y ∈ Ψ x, g u - y ∈ W₀ := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨id, continuousOn_empty id, Set.mapsTo_empty id C, fun _ h ↦ h.elim⟩
  · have hloc : ∀ p : V, ∃ M : Set V, IsOpen M ∧ (0 : V) ∈ M ∧ Convex ℝ M ∧ (∀ v ∈ M, -v ∈ M) ∧
        (p ∈ K → M + M ⊆ V₀ ∧ ∀ z ∈ K, z - p ∈ M + M → Ψ z ⊆ Ψ p + W₀) := by
      intro p
      by_cases hp : p ∈ K
      · have hopen_p : IsOpen (Ψ p + W₀) := hW₀_open.add_left
        have hsub_p : Ψ p ⊆ Ψ p + W₀ := fun y hy ↦ ⟨y, hy, 0, h0W₀, add_zero y⟩
        obtain ⟨O, hO, hOsub⟩ :=
          (upperHemicontinuousOn_iff_exists_nhds.mp hΨ_uhc) p hp (Ψ p + W₀) hopen_p hsub_p
        have hO0 : (fun v : V ↦ p + v) ⁻¹' O ∈ 𝓝 (0 : V) :=
          (continuous_const.add continuous_id).continuousAt (by simpa using hO)
        obtain ⟨N, ⟨h0N, hN_open, hN_conv⟩, hN_sub⟩ :=
          (LocallyConvexSpace.convex_open_basis_zero ℝ V).mem_iff.mp (Filter.inter_mem hO0 hV₀)
        let Nsym : Set V := N ∩ (Neg.neg ⁻¹' N)
        have hNsym_open : IsOpen Nsym := hN_open.inter (hN_open.preimage continuous_neg)
        have h0Nsym : (0 : V) ∈ Nsym := ⟨h0N, by simpa using h0N⟩
        have hNsym_conv : Convex ℝ Nsym := hN_conv.inter (by
          intro x hx y hy a b ha hb hab
          rw [Set.mem_preimage]
          have heq : -(a • x + b • y) = a • (-x) + b • (-y) := by
            rw [neg_add, smul_neg, smul_neg]
          rw [heq]
          exact hN_conv hx hy ha hb hab)
        have hNsym_symm : ∀ v ∈ Nsym, -v ∈ Nsym := fun v hv ↦ ⟨hv.2, by simpa using hv.1⟩
        obtain ⟨hM_open, h0M, hM_conv, hM_symm, hM_add⟩ :=
          half_smul_isOpen_convex_symm_add hNsym_open h0Nsym hNsym_conv hNsym_symm
        refine ⟨(1 / 2 : ℝ) • Nsym, hM_open, h0M, hM_conv, hM_symm, fun _ ↦ ⟨?_, ?_⟩⟩
        · exact hM_add.trans (Set.inter_subset_left.trans (hN_sub.trans Set.inter_subset_right))
        · intro z hzK hzM
          have hzN : z - p ∈ N := (hM_add hzM).1
          have hzO : z ∈ O := by
            have hz_pre := (hN_sub hzN).1
            simpa [add_sub_cancel] using hz_pre
          exact hOsub z hzK hzO
      · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, convex_univ, fun _ _ ↦ Set.mem_univ _,
          fun h ↦ (hp h).elim⟩
    choose Mp hMp_open h0Mp hMp_conv hMp_symm hMp_spec using hloc
    have hcov_t_nhds : ∀ p ∈ K, {u : V | u - p ∈ Mp p} ∈ 𝓝 p := fun p _ ↦
      ((hMp_open p).preimage (continuous_id.sub continuous_const)).mem_nhds (by simpa using h0Mp p)
    obtain ⟨t, htK, ht_cov⟩ := hK_cpt.elim_nhds_subcover _ hcov_t_nhds
    let M : Set V := ⋂ p ∈ t, Mp p
    have hM_open : IsOpen M := isOpen_biInter_finset fun p _ ↦ hMp_open p
    have h0M : (0 : V) ∈ M := Set.mem_iInter₂.mpr fun p _ ↦ h0Mp p
    have hM_conv : Convex ℝ M := convex_iInter₂ fun p _ ↦ hMp_conv p
    have hM_symm : ∀ v ∈ M, -v ∈ M := fun v hv ↦
      Set.mem_iInter₂.mpr fun p hp ↦ hMp_symm p v (Set.mem_iInter₂.mp hv p hp)
    have hcov_r_nhds : ∀ w ∈ K, {u : V | u - w ∈ M} ∈ 𝓝 w := fun w _ ↦
      (hM_open.preimage (continuous_id.sub continuous_const)).mem_nhds (by simpa using h0M)
    obtain ⟨r, hrK, hr_cov⟩ := hK_cpt.elim_nhds_subcover _ hcov_r_nhds
    let y : V → V := fun w ↦ if hw : w ∈ K then (hΨ_ne w hw).some else 0
    have hy_mem : ∀ w ∈ r, y w ∈ Ψ w := fun w hw ↦ by
      simp only [y, dite_eq_left (hrK w hw)]
      exact (hΨ_ne w (hrK w hw)).some_mem
    let g : V → V := gaugePartitionMap M r y
    refine ⟨g, continuousOn_gaugePartitionMap hM_conv hM_open h0M hr_cov, ?_, ?_⟩
    · intro u hu
      obtain ⟨hnn, hsum, hg⟩ := gaugePartitionMap_weights y hM_conv h0M hM_open hr_cov hu
      change gaugePartitionMap M r y u ∈ C
      rw [hg]
      exact hC_conv.sum_mem (fun w hw ↦ hnn w hw) hsum
        fun w hw ↦ hΨ_sub w (hrK w (Finset.mem_filter.mp hw).1)
          (hy_mem w (Finset.mem_filter.mp hw).1)
    · intro u hu
      rcases Set.mem_iUnion₂.mp (ht_cov hu) with ⟨p, hpt, hup⟩
      have hup' : u - p ∈ Mp p := hup
      have hpK : p ∈ K := htK p hpt
      have hspec := hMp_spec p hpK
      have hup_V₀ : u - p ∈ V₀ := hspec.1 (by simpa using Set.add_mem_add hup' (h0Mp p))
      obtain ⟨hnn, hsum, hg⟩ := gaugePartitionMap_weights y hM_conv h0M hM_open hr_cov hu
      have hg_mem : g u ∈ Ψ p + W₀ := by
        change gaugePartitionMap M r y u ∈ Ψ p + W₀
        rw [hg]
        refine ((hΨ_conv p hpK).add hW₀_conv).sum_mem (fun w hw ↦ hnn w hw) hsum fun w hw ↦ ?_
        rcases Finset.mem_filter.mp hw with ⟨hwr, huw⟩
        have hwu_Mp : w - u ∈ Mp p := by
          rw [← neg_sub u w]
          exact Set.mem_iInter₂.mp (hM_symm (u - w) huw) p hpt
        have hwp_Mp : w - p ∈ Mp p + Mp p := by
          have heq : w - p = (w - u) + (u - p) := by abel
          rw [heq]
          exact Set.add_mem_add hwu_Mp hup'
        exact hspec.2 w (hrK w hwr) hwp_Mp (hy_mem w hwr)
      rcases hg_mem with ⟨yp, hyp, z, hzW₀, hgz⟩
      refine ⟨p, hpK, hup_V₀, yp, hyp, ?_⟩
      rw [← hgz, add_sub_cancel_left]
      exact hzW₀

end PartitionOfUnityAndApproximation

section LassondeFixedPoint

private lemma exists_convex_open_zero_add_subset_of_isCompact_of_isOpen {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] {B Ω W₀ : Set V}
    (hB_cpt : IsCompact B) (hΩ_open : IsOpen Ω) (hBΩ : B ⊆ Ω)
    (hW₀_open : IsOpen W₀) (h0W₀ : (0 : V) ∈ W₀) :
    ∃ V' : Set V, IsOpen V' ∧ (0 : V) ∈ V' ∧ Convex ℝ V' ∧ V' ⊆ W₀ ∧ B + V' ⊆ Ω := by
  classical
  have hloc : ∀ b : V, ∃ O A : Set V, IsOpen O ∧ IsOpen A ∧ (0 : V) ∈ A ∧
      (b ∈ B → b ∈ O ∧ O + A ⊆ Ω) := by
    intro b
    by_cases hb : b ∈ B
    · have hpre : (fun p : V × V ↦ p.1 + p.2) ⁻¹' Ω ∈ 𝓝 (b, (0 : V)) :=
        continuous_add.continuousAt.preimage_mem_nhds
          (hΩ_open.mem_nhds (by simpa using hBΩ hb))
      rcases mem_nhds_prod_iff.mp hpre with ⟨O', hO', A', hA', hprod⟩
      rcases mem_nhds_iff.mp hO' with ⟨O, hOO', hOo, hbO⟩
      rcases mem_nhds_iff.mp hA' with ⟨A, hAA', hAo, h0A⟩
      refine ⟨O, A, hOo, hAo, h0A, fun _ ↦ ⟨hbO, ?_⟩⟩
      rintro _ ⟨x, hxO, a, haA, rfl⟩
      exact hprod (Set.mk_mem_prod (hOO' hxO) (hAA' haA))
    · exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, Set.mem_univ _, fun h ↦ (hb h).elim⟩
  choose O A hOo hAo h0A hspec using hloc
  have hnhds : ∀ b ∈ B, O b ∈ 𝓝 b := fun b hb ↦ (hOo b).mem_nhds (hspec b hb).1
  obtain ⟨s, hsB, hs_cov⟩ := hB_cpt.elim_nhds_subcover O hnhds
  let U : Set V := W₀ ∩ ⋂ b ∈ s, A b
  have hUo : IsOpen U := hW₀_open.inter (isOpen_biInter_finset fun b _ ↦ hAo b)
  have h0U : (0 : V) ∈ U := ⟨h0W₀, Set.mem_iInter₂.mpr fun b _ ↦ h0A b⟩
  obtain ⟨V', ⟨h0V', hV'o, hV'c⟩, hV'U⟩ :=
    (LocallyConvexSpace.convex_open_basis_zero ℝ V).mem_iff.mp (hUo.mem_nhds h0U)
  refine ⟨V', hV'o, h0V', hV'c, hV'U.trans Set.inter_subset_left, ?_⟩
  rintro _ ⟨b, hbB, v, hvV', rfl⟩
  rcases Set.mem_iUnion₂.mp (hs_cov hbB) with ⟨b₀, hb₀s, hbb₀⟩
  have hvA : v ∈ A b₀ := Set.mem_iInter₂.mp (hV'U hvV').2 b₀ hb₀s
  exact (hspec b₀ (hsB b₀ hb₀s)).2 (Set.add_mem_add hbb₀ hvA)

private lemma ultrafilter_exists_tendsto_of_upperHemicontinuousOn {X Y ι : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {U : Set X} {Φ : X → Set Y}
    (hΦ : UpperHemicontinuousOn Φ U) {x₀ : X} (hx₀ : x₀ ∈ U) (hcpt : IsCompact (Φ x₀))
    {𝒰 : Ultrafilter ι} {x : ι → X} {y : ι → Y} (hxU : ∀ i, x i ∈ U) (hyΦ : ∀ i, y i ∈ Φ (x i))
    (htx : Tendsto x (𝒰 : Filter ι) (𝓝 x₀)) :
    ∃ y₀ ∈ Φ x₀, Tendsto y (𝒰 : Filter ι) (𝓝 y₀) := by
  classical
  by_contra! hnot
  have hbad : ∀ y₀ : Y, ∃ G : Set Y, IsOpen G ∧ y₀ ∈ G ∧
      (y₀ ∈ Φ x₀ → y ⁻¹' Gᶜ ∈ (𝒰 : Filter ι)) := by
    intro y₀
    by_cases hy₀ : y₀ ∈ Φ x₀
    · have hnot_le : ¬ ((𝒰.map y : Filter Y) ≤ 𝓝 y₀) := hnot y₀ hy₀
      rw [Filter.not_le] at hnot_le
      rcases hnot_le with ⟨S, hS, hSnot⟩
      rcases mem_nhds_iff.mp hS with ⟨G, hGS, hGo, hy₀G⟩
      have hGnot : y ⁻¹' G ∉ (𝒰 : Filter ι) := fun hmem ↦
        hSnot (Filter.mem_of_superset (by simpa using hmem) hGS)
      refine ⟨G, hGo, hy₀G, fun _ ↦ ?_⟩
      rcases Ultrafilter.mem_or_compl_mem 𝒰 (y ⁻¹' G) with hmem | hcompl
      · exact (hGnot hmem).elim
      · exact Ultrafilter.mem_coe.mpr hcompl
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun h ↦ (hy₀ h).elim⟩
  choose G hGo hyG hGc using hbad
  obtain ⟨b, hb_sub, hb_fin, hb_cov⟩ :=
    hcpt.elim_finite_subcover_image (fun y₀ _ ↦ hGo y₀)
      (fun y₀ hy₀ ↦ Set.mem_biUnion hy₀ (hyG y₀))
  let O : Set Y := ⋃ y₀ ∈ b, G y₀
  have hOo : IsOpen O := isOpen_biUnion fun y₀ _ ↦ hGo y₀
  obtain ⟨N, hN, hNsub⟩ :=
    (upperHemicontinuousOn_iff_exists_nhds.mp hΦ) x₀ hx₀ O hOo hb_cov
  have hyO : y ⁻¹' O ∈ (𝒰 : Filter ι) := by
    filter_upwards [htx hN] with i hi
    exact hNsub (x i) (hxU i) hi (hyΦ i)
  have hyOc : y ⁻¹' Oᶜ ∈ (𝒰 : Filter ι) := by
    have heq : y ⁻¹' Oᶜ = ⋂ y₀ ∈ b, y ⁻¹' (G y₀)ᶜ := by
      ext i
      simp [O]
    rw [heq]
    exact (Filter.biInter_mem hb_fin).mpr fun y₀ hy₀b ↦ hGc y₀ (hb_sub hy₀b)
  have hempty : (∅ : Set ι) ∈ (𝒰 : Filter ι) := by
    have hsub : y ⁻¹' O ∩ y ⁻¹' Oᶜ ⊆ ∅ := fun i ⟨h1, h2⟩ ↦ h2 h1
    exact Filter.mem_of_superset (Filter.inter_mem hyO hyOc) hsub
  exact Filter.empty_notMem _ hempty

private lemma composeChain_congr {V : Type*} {n m : ℕ} (hnm : n = m)
    {Γ₁ : Fin n → V → Set V} {Γ₂ : Fin m → V → Set V}
    (hΓ : ∀ i : Fin n, Γ₁ i = Γ₂ ⟨i.1, hnm ▸ i.2⟩) (x : V) :
    composeChain n Γ₁ x = composeChain m Γ₂ x := by
  subst hnm
  congr 1
  funext i
  exact hΓ i

private lemma exists_backward_open_chain {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] {N : ℕ} {U : Fin (N + 2) → Set V} {Γ : Fin (N + 1) → V → Set V}
    {K W₁ : Set V}
    (hΓ_uhc : ∀ r : Fin (N + 1), UpperHemicontinuousOn (Γ r) (U r.castSucc))
    (hΓ_maps : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, Γ r x ⊆ U r.succ)
    (hchain_sub : ∀ x ∈ U 0, composeChain (N + 1) Γ x ⊆ K)
    (hW₁_open : IsOpen W₁) (h0W₁ : (0 : V) ∈ W₁) :
    ∃ Ω : Fin (N + 2) → Set V,
      (∀ r : Fin (N + 2), IsOpen (Ω r)) ∧
      Ω (Fin.last (N + 1)) = K + W₁ ∧
      (∀ r : Fin (N + 1),
        U r.castSucc ∩ Ω r.castSucc = {z ∈ U r.castSucc | Γ r z ⊆ Ω r.succ}) ∧
      (∀ x ∈ U 0, x ∈ Ω 0) := by
  classical
  have hstep : ∀ (r : Fin (N + 1)) (T : Set V), IsOpen T →
      ∃ O : Set V, IsOpen O ∧ U r.castSucc ∩ O = {z ∈ U r.castSucc | Γ r z ⊆ T} := by
    intro r T hTo
    let A : Set V := {z ∈ U r.castSucc | Γ r z ⊆ T}
    have hloc : ∀ z : V, ∃ O : Set V, IsOpen O ∧
        (z ∈ A → z ∈ O ∧ ∀ z' ∈ U r.castSucc, z' ∈ O → Γ r z' ⊆ T) := by
      intro z
      by_cases hz : z ∈ A
      · obtain ⟨O, hOo, hzO, hOsub⟩ :=
          (upperHemicontinuousOn_iff_exists_open.mp (hΓ_uhc r)) z hz.1 T hTo hz.2
        exact ⟨O, hOo, fun _ ↦ ⟨hzO, hOsub⟩⟩
      · exact ⟨∅, isOpen_empty, fun h ↦ (hz h).elim⟩
    choose Oz hOzo hOz_spec using hloc
    refine ⟨⋃ z ∈ A, Oz z, isOpen_biUnion fun z _ ↦ hOzo z, ?_⟩
    ext z'
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hz'U, z, hzA, hz'O⟩ ↦ ⟨hz'U, (hOz_spec z hzA).2 z' hz'U hz'O⟩,
      fun ⟨hz'U, hΓT⟩ ↦ ⟨hz'U, z', ⟨hz'U, hΓT⟩, (hOz_spec z' ⟨hz'U, hΓT⟩).1⟩⟩
  let stepPre : Fin (N + 1) → Set V → Set V := fun r T ↦
    if h : IsOpen T then (hstep r T h).choose else Set.univ
  let Ω_back : ℕ → Set V := Nat.rec (K + W₁) fun d prev ↦
    if h : d ≤ N then stepPre ⟨N - d, Nat.lt_succ_of_le (Nat.sub_le N d)⟩ prev else Set.univ
  have hΩ_back_open : ∀ d, IsOpen (Ω_back d) := by
    intro d
    induction d with
    | zero => exact hW₁_open.add_left
    | succ d ih =>
      dsimp only [Ω_back]
      split_ifs with h
      · simp only [stepPre]
        rw [dite_eq_left ih]
        exact (hstep _ _ ih).choose_spec.1
      · exact isOpen_univ
  let Ω : Fin (N + 2) → Set V := fun r ↦ Ω_back (N + 1 - r.1)
  have hΩ_open : ∀ r : Fin (N + 2), IsOpen (Ω r) := fun r ↦ hΩ_back_open _
  have hΩ_last : Ω (Fin.last (N + 1)) = K + W₁ := by simp [Ω, Ω_back]
  have hΩ_inter : ∀ r : Fin (N + 1),
      U r.castSucc ∩ Ω r.castSucc = {z ∈ U r.castSucc | Γ r z ⊆ Ω r.succ} := by
    intro r
    let d : ℕ := N - r.1
    have hd : d ≤ N := Nat.sub_le N r.1
    have h1 : N + 1 - r.castSucc.1 = d + 1 := by simp [d]; omega
    have h2 : N + 1 - r.succ.1 = d := by simp [d]
    have hr_eq : (⟨N - d, Nat.lt_succ_of_le (Nat.sub_le N d)⟩ : Fin (N + 1)) = r := by
      ext; simp [d]; omega
    have hstep_eq : Ω r.castSucc = stepPre r (Ω r.succ) := by
      dsimp only [Ω]
      rw [h1, h2]
      change (if h : d ≤ N then
        stepPre ⟨N - d, Nat.lt_succ_of_le (Nat.sub_le N d)⟩ (Ω_back d) else Set.univ) = _
      rw [dite_eq_left hd, hr_eq]
    rw [hstep_eq]
    simp only [stepPre, dite_eq_left (hΩ_open r.succ)]
    exact (hstep r (Ω r.succ) (hΩ_open r.succ)).choose_spec.2
  have hprefix_Ω : ∀ d (hd : d ≤ N + 1), ∀ x ∈ U 0,
      composeChain (N + 1 - d) (fun i : Fin (N + 1 - d) ↦ Γ ⟨i.1, by omega⟩) x ⊆
        Ω ⟨N + 1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _ x hx y hy
      have hΩ_eq : (⟨N + 1 - 0, by omega⟩ : Fin (N + 2)) = Fin.last (N + 1) := by ext; simp
      rw [hΩ_eq, hΩ_last]
      have hy' : y ∈ composeChain (N + 1) Γ x := by
        rwa [← composeChain_congr (Nat.sub_zero (N + 1)) (fun _ ↦ rfl) x]
      exact ⟨y, hchain_sub x hx hy', 0, h0W₁, add_zero y⟩
    | succ d ih =>
      intro hd x hx y hy
      have hd' : d ≤ N + 1 := by omega
      let r : ℕ := N + 1 - (d + 1)
      let rFin : Fin (N + 1) := ⟨r, by omega⟩
      have hyU : y ∈ U rFin.castSucc :=
        composeChain_mapsTo (U := fun j : Fin (r + 1) ↦ U ⟨j.1, by omega⟩)
          (fun i z hz ↦ hΓ_maps ⟨i.1, by omega⟩ z hz) x hx hy
      have hΓy_sub : Γ rFin y ⊆ Ω rFin.succ := by
        intro z hz
        let Γ_next : Fin (r + 1) → V → Set V := fun i ↦ Γ ⟨i.1, by omega⟩
        have hz_chain : z ∈ composeChain (r + 1) Γ_next x := by
          rw [composeChain_succ, mem_composeCorrespondence_iff]
          refine ⟨y, ?_, by simpa [Γ_next, rFin] using hz⟩
          have heq := composeChain_congr (show N + 1 - (d + 1) = r from rfl)
            (Γ₁ := fun i ↦ Γ ⟨i.1, by omega⟩) (Γ₂ := fun i : Fin r ↦ Γ_next i.castSucc)
            (fun _ ↦ rfl) x
          rwa [← heq]
        have hz_cast : z ∈ composeChain (N + 1 - d) (fun i ↦ Γ ⟨i.1, by omega⟩) x := by
          rwa [← composeChain_congr (show r + 1 = N + 1 - d by omega) (fun _ ↦ rfl) x]
        have hzΩ := ih hd' x hx hz_cast
        have hr_succ : (⟨N + 1 - d, by omega⟩ : Fin (N + 2)) = rFin.succ := by
          ext; simp [rFin, r]; omega
        rwa [hr_succ] at hzΩ
      have hmem : y ∈ U rFin.castSucc ∩ Ω rFin.castSucc := by
        rw [hΩ_inter rFin]
        exact ⟨hyU, hΓy_sub⟩
      have hr_cast : rFin.castSucc = (⟨N + 1 - (d + 1), by omega⟩ : Fin (N + 2)) := by
        ext; rfl
      rw [← hr_cast]
      exact hmem.2
  refine ⟨Ω, hΩ_open, hΩ_last, hΩ_inter, fun x hx ↦ ?_⟩
  have h0 := hprefix_Ω (N + 1) le_rfl x hx
  have hzero : N + 1 - (N + 1) = 0 := Nat.sub_self (N + 1)
  have hx_mem : x ∈ composeChain (N + 1 - (N + 1)) (fun i ↦ Γ ⟨i.1, by omega⟩) x := by
    have hx0 : x ∈ composeChain 0 Fin.elim0 x := by simp [composeChain_zero]
    rwa [← composeChain_congr hzero.symm (fun i ↦ i.elim0) x]
  have hΩ0 : (⟨N + 1 - (N + 1), by omega⟩ : Fin (N + 2)) = 0 := by ext; simp
  rw [← hΩ0]
  exact h0 hx_mem

private lemma exists_cellina_chain {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {N : ℕ} {U Ω : Fin (N + 2) → Set V} {Γ : Fin (N + 1) → V → Set V} {W₀ C₀ : Set V}
    (hU_conv : ∀ r, Convex ℝ (U r))
    (hΓ_uhc : ∀ r : Fin (N + 1), UpperHemicontinuousOn (Γ r) (U r.castSucc))
    (hΓ_ne : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, (Γ r x).Nonempty)
    (hΓ_conv : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, Convex ℝ (Γ r x))
    (hΓ_cpt : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, IsCompact (Γ r x))
    (hΓ_maps : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, Γ r x ⊆ U r.succ)
    (hW₀_open : IsOpen W₀) (h0W₀ : (0 : V) ∈ W₀)
    (hC₀_cpt : IsCompact C₀) (hC₀_ne : C₀.Nonempty) (hC₀_sub : C₀ ⊆ U 0 ∩ Ω 0)
    (hΩ_open : ∀ r : Fin (N + 2), IsOpen (Ω r))
    (hΩ_inter : ∀ r : Fin (N + 1),
      U r.castSucc ∩ Ω r.castSucc = {z ∈ U r.castSucc | Γ r z ⊆ Ω r.succ}) :
    ∃ (P : Fin (N + 2) → Set V) (g : Fin (N + 1) → V → V),
      P 0 = C₀ ∧
      (∀ i : Fin (N + 2), IsCompact (P i) ∧ (P i).Nonempty ∧ P i ⊆ U i ∩ Ω i) ∧
      (∀ i : Fin (N + 1), P i.succ = g i '' P i.castSucc ∧
        ContinuousOn (g i) (P i.castSucc) ∧
        ∀ u ∈ P i.castSucc, ∃ x ∈ P i.castSucc, u - x ∈ W₀ ∧
          ∃ y ∈ Γ i x, g i u - y ∈ W₀) := by
  have hcellina : ∀ m : ℕ, ∀ (hm : m ≤ N + 1),
      ∃ (P : Fin (m + 1) → Set V) (g : Fin m → V → V),
        P 0 = C₀ ∧
        (∀ i : Fin (m + 1), IsCompact (P i) ∧ (P i).Nonempty ∧
          P i ⊆ U ⟨i.1, by omega⟩ ∩ Ω ⟨i.1, by omega⟩) ∧
        (∀ i : Fin m, P i.succ = g i '' P i.castSucc ∧
          ContinuousOn (g i) (P i.castSucc) ∧
          ∀ u ∈ P i.castSucc, ∃ x ∈ P i.castSucc, u - x ∈ W₀ ∧
            ∃ y ∈ Γ ⟨i.1, by omega⟩ x, g i u - y ∈ W₀) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ ↦ C₀, Fin.elim0, rfl, ?_, fun i ↦ i.elim0⟩
      intro i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      exact ⟨hC₀_cpt, hC₀_ne, hC₀_sub⟩
    | succ m ih =>
      intro hm
      obtain ⟨P_prev, g_prev, hP0, hPspec, hgspec⟩ := ih (by omega)
      let r : Fin (N + 1) := ⟨m, by omega⟩
      let Pm : Set V := P_prev (Fin.last m)
      obtain ⟨hPm_cpt, hPm_ne, hPm_sub⟩ := hPspec (Fin.last m)
      have hPm_U : Pm ⊆ U r.castSucc := fun z hz ↦ (hPm_sub hz).1
      have hPm_Ω : Pm ⊆ Ω r.castSucc := fun z hz ↦ (hPm_sub hz).2
      let Bm : Set V := ⋃ z ∈ Pm, Γ r z
      have hBm_cpt : IsCompact Bm :=
        ((hΓ_uhc r).mono hPm_U).isCompact_biUnion hPm_cpt fun z hz ↦ hΓ_cpt r z (hPm_U hz)
      have hBm_Ω : Bm ⊆ Ω r.succ := by
        intro y hy
        rcases Set.mem_iUnion₂.mp hy with ⟨z, hzPm, hyΓ⟩
        have hz_inter : z ∈ U r.castSucc ∩ Ω r.castSucc := ⟨hPm_U hzPm, hPm_Ω hzPm⟩
        rw [hΩ_inter r] at hz_inter
        exact hz_inter.2 hyΓ
      obtain ⟨Vm', hVm'_open, h0Vm', hVm'_conv, hVm'_W₀, hBm_add⟩ :=
        exists_convex_open_zero_add_subset_of_isCompact_of_isOpen hBm_cpt (hΩ_open r.succ)
          hBm_Ω hW₀_open h0W₀
      obtain ⟨gm, hgm_cont, hgm_maps, hgm_approx⟩ :=
        exists_cellinaApprox_of_isCompact hPm_cpt (hU_conv r.succ) ((hΓ_uhc r).mono hPm_U)
          (fun z hz ↦ hΓ_ne r z (hPm_U hz)) (fun z hz ↦ hΓ_conv r z (hPm_U hz))
          (fun z hz ↦ hΓ_maps r z (hPm_U hz)) (hW₀_open.mem_nhds h0W₀)
          hVm'_open h0Vm' hVm'_conv
      let P_next : Set V := gm '' Pm
      have hPnext_sub : P_next ⊆ U r.succ ∩ Ω r.succ := by
        rintro _ ⟨u, huPm, rfl⟩
        refine ⟨hgm_maps huPm, ?_⟩
        rcases hgm_approx u huPm with ⟨x, hxPm, -, y, hyΓ, hdiff⟩
        have heq : gm u = y + (gm u - y) := by abel
        rw [heq]
        exact hBm_add (Set.add_mem_add (Set.mem_biUnion hxPm hyΓ) hdiff)
      refine ⟨Fin.snoc P_prev P_next, Fin.snoc g_prev gm,
        by simpa [Fin.snoc_apply_zero] using hP0, ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_)
        · rw [Fin.snoc_last]
          exact ⟨hPm_cpt.image_of_continuousOn hgm_cont, hPm_ne.image gm, hPnext_sub⟩
        · rw [Fin.snoc_castSucc]
          exact hPspec i
      · refine Fin.lastCases ?_ (fun i ↦ ?_)
        · refine ⟨by rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc],
            by rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hgm_cont, fun u hu ↦ ?_⟩
          rw [Fin.snoc_castSucc] at hu
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          rcases hgm_approx u hu with ⟨x, hx, hux, y, hy, hgy⟩
          exact ⟨x, hx, hux, y, hy, hVm'_W₀ hgy⟩
        · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hgspec i
  exact hcellina (N + 1) le_rfl

private lemma exists_approx_orbit_of_nhds_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    [T2Space V] {N : ℕ} {U : Fin (N + 2) → Set V} {Γ : Fin (N + 1) → V → Set V} {K : Set V}
    (hU₀_ne : (U 0).Nonempty) (hU_conv : ∀ r, Convex ℝ (U r))
    (hΓ_uhc : ∀ r : Fin (N + 1), UpperHemicontinuousOn (Γ r) (U r.castSucc))
    (hΓ_ne : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, (Γ r x).Nonempty)
    (hΓ_conv : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, Convex ℝ (Γ r x))
    (hΓ_cpt : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, IsCompact (Γ r x))
    (hΓ_maps : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, Γ r x ⊆ U r.succ)
    (hK_cpt : IsCompact K) (hK_sub : K ⊆ U 0)
    (hchain_sub : ∀ x ∈ U 0, composeChain (N + 1) Γ x ⊆ K)
    {W : Set V} (hW : W ∈ 𝓝 (0 : V)) :
    ∃ (k : V) (u : Fin (N + 2) → V) (x : Fin (N + 1) → V) (y : Fin (N + 1) → V),
      k ∈ K ∧ (∀ r : Fin (N + 1), x r ∈ U r.castSucc) ∧ (∀ r : Fin (N + 1), y r ∈ Γ r (x r)) ∧
      u (Fin.last (N + 1)) - k ∈ W ∧ u (Fin.last (N + 1)) - u 0 ∈ W ∧
      (∀ r : Fin (N + 1), u r.castSucc - x r ∈ W) ∧ (∀ r : Fin (N + 1), u r.succ - y r ∈ W) := by
  classical
  obtain ⟨W₀', hW₀'_open, h0W₀', hW₀'_conv, hW₀'_symm, hW₀'_clos⟩ :=
    exists_convex_open_symm_closure_subset hW
  have hW₀'W : W₀' ⊆ W := subset_closure.trans hW₀'_clos
  obtain ⟨hW₀_open, h0W₀, hW₀_conv, hW₀_symm, hW₀_add⟩ :=
    half_smul_isOpen_convex_symm_add hW₀'_open h0W₀' hW₀'_conv hW₀'_symm
  let W₀ : Set V := (1 / 2 : ℝ) • W₀'
  have hW₀_sub : W₀ ⊆ W₀' := fun w hw ↦ by
    have h := hW₀_add (Set.add_mem_add hw h0W₀)
    rwa [add_zero] at h
  obtain ⟨hW₁_open, h0W₁, _, _, hW₁_add⟩ :=
    half_smul_isOpen_convex_symm_add hW₀_open h0W₀ hW₀_conv hW₀_symm
  let W₁ : Set V := (1 / 2 : ℝ) • W₀
  have hW₁_sub : W₁ ⊆ W₀ := fun w hw ↦ by
    have h := hW₁_add (Set.add_mem_add hw h0W₁)
    rwa [add_zero] at h
  have hK_ne : K.Nonempty := by
    rcases hU₀_ne with ⟨x₀, hx₀⟩
    exact (composeChain_nonempty (fun r ↦ hΓ_maps r) (fun r ↦ hΓ_ne r) x₀ hx₀).mono
      (hchain_sub x₀ hx₀)
  obtain ⟨S₀, π, hS₀K, hS₀_ne, hπ_cont, hπ_maps, hC₀U, hπ_approx⟩ :=
    exists_schauderApproxProj_of_isCompact hK_cpt (hU_conv 0) hK_sub hW₀_open h0W₀ hW₀_conv
  let C₀ : Set V := convexHull ℝ (S₀ : Set V)
  have hC₀_ne : C₀.Nonempty :=
    (Finset.coe_nonempty.mpr (hS₀_ne hK_ne)).mono (subset_convexHull ℝ (S₀ : Set V))
  have hC₀_cpt : IsCompact C₀ := S₀.finite_toSet.isCompact_convexHull ℝ
  have hC₀_conv : Convex ℝ C₀ := convex_convexHull ℝ (S₀ : Set V)
  obtain ⟨Ω, hΩ_open, hΩ_last, hΩ_inter, hU₀Ω⟩ :=
    exists_backward_open_chain hΓ_uhc hΓ_maps hchain_sub hW₁_open h0W₁
  obtain ⟨P, g, hP0, hPspec, hgspec⟩ :=
    exists_cellina_chain hU_conv hΓ_uhc hΓ_ne hΓ_conv hΓ_cpt hΓ_maps hW₀_open h0W₀
      hC₀_cpt hC₀_ne (fun x hx ↦ ⟨hC₀U hx, hU₀Ω x (hC₀U hx)⟩) hΩ_open hΩ_inter
  let F : ℕ → V → V := Nat.rec id fun r prev ↦
    if hr : r ≤ N then g ⟨r, Nat.lt_succ_of_le hr⟩ ∘ prev else prev
  have hF_prop : ∀ r (hr : r ≤ N + 1),
      ContinuousOn (F r) C₀ ∧ Set.MapsTo (F r) C₀ (P ⟨r, by omega⟩) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨continuousOn_id, fun x hx ↦ ?_⟩
      rwa [show (⟨0, by omega⟩ : Fin (N + 2)) = 0 from rfl, hP0]
    | succ r ih =>
      intro hr
      obtain ⟨hFc, hFm⟩ := ih (by omega)
      have hrN : r ≤ N := by omega
      let rFin : Fin (N + 1) := ⟨r, Nat.lt_succ_of_le hrN⟩
      have hF_eq : F (r + 1) = g rFin ∘ F r := by dsimp only [F]; rw [dite_eq_left hrN]
      have hP_eq : P ⟨r + 1, by omega⟩ = g rFin '' P ⟨r, by omega⟩ := (hgspec rFin).1
      rw [hF_eq, hP_eq]
      exact ⟨(hgspec rFin).2.1.comp hFc hFm, fun x hx ↦ ⟨F r x, hFm hx, rfl⟩⟩
  obtain ⟨hFN_cont, hFN_maps⟩ := hF_prop (N + 1) le_rfl
  have hFN_Ω : Set.MapsTo (F (N + 1)) C₀ (K + W₁) := fun x hx ↦ by
    have hmem : F (N + 1) x ∈ P (Fin.last (N + 1)) := hFN_maps hx
    rw [← hΩ_last]
    exact ((hPspec (Fin.last (N + 1))).2.2 hmem).2
  obtain ⟨u₀, hu₀C₀, hu₀_fix⟩ := exists_isFixedPt_of_locallyConvexSpace hC₀_ne hC₀_cpt hC₀_conv
    (hπ_cont.comp hFN_cont hFN_Ω) (hπ_maps.comp hFN_Ω)
  let u : Fin (N + 2) → V := fun r ↦ F r.1 u₀
  have hu_mem : ∀ r : Fin (N + 2), u r ∈ P r := fun r ↦
    (hF_prop r.1 (Nat.le_of_lt_succ r.2)).2 hu₀C₀
  have hu_step : ∀ r : Fin (N + 1), u r.succ = g r (u r.castSucc) := fun r ↦ by
    dsimp only [u, Fin.val_succ, Fin.val_castSucc, F]
    rw [dite_eq_left (Nat.le_of_lt_succ r.2)]
    rfl
  have hlast_mem : u (Fin.last (N + 1)) ∈ K + W₁ := by
    rw [← hΩ_last]
    exact ((hPspec (Fin.last (N + 1))).2.2 (hu_mem (Fin.last (N + 1)))).2
  have hlast_mem' : u (Fin.last (N + 1)) ∈ K + W₁ := hlast_mem
  obtain ⟨k, hkK, w₁, hw₁, hkw⟩ := hlast_mem
  choose x hxP hux y hyΓ hgy using fun r ↦ (hgspec r).2.2 (u r.castSucc) (hu_mem r.castSucc)
  refine ⟨k, u, x, y, hkK, fun r ↦ ((hPspec r.castSucc).2.2 (hxP r)).1, hyΓ, ?_, ?_,
    fun r ↦ hW₀'W (hW₀_sub (hux r)), fun r ↦ ?_⟩
  · have hkw' : k + w₁ = u (Fin.last (N + 1)) := hkw
    have heq : u (Fin.last (N + 1)) - k = w₁ := by rw [← hkw', add_sub_cancel_left]
    rw [heq]
    exact hW₀'W (hW₀_sub (hW₁_sub hw₁))
  · have hu0_eq : u 0 = π (u (Fin.last (N + 1))) := by
      simpa [u, F, Function.IsFixedPt] using hu₀_fix.symm
    rw [hu0_eq]
    exact hW₀'W (hW₀_sub (hπ_approx (u (Fin.last (N + 1))) hlast_mem'))
  · rw [hu_step r]
    exact hW₀'W (hW₀_sub (hgy r))

/-- **Lassonde's Fixed-Point Theorem (compact-subset form)**: let $V$ be a Hausdorff locally
convex real topological vector space, let $U_0, U_1, \dots, U_{N+1} \subseteq V$ be convex sets
with $U_0 \neq \emptyset$, and let $\Gamma_0, \dots, \Gamma_N : V \to \mathcal{P}(V)$ be upper
hemicontinuous on $U_r$ with nonempty, compact, convex values contained in $U_{r+1}$. If there
exists a compact set $K \subseteq U_0$ containing $\mathrm{composeChain}\,(N+1)\,\Gamma\,x$ for
every $x \in U_0$, then $\mathrm{composeChain}\,(N+1)\,\Gamma$ admits a Kakutani fixed point in
$U_0$. -/
theorem exists_isKakutaniFixedPtOn_composeChain_of_compact_subset {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [LocallyConvexSpace ℝ V] [T2Space V] {N : ℕ} {U : Fin (N + 2) → Set V}
    {Γ : Fin (N + 1) → V → Set V} {K : Set V}
    (hU₀_ne : (U 0).Nonempty) (hU_conv : ∀ r, Convex ℝ (U r))
    (hΓ_uhc : ∀ r : Fin (N + 1), UpperHemicontinuousOn (Γ r) (U r.castSucc))
    (hΓ_ne : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, (Γ r x).Nonempty)
    (hΓ_conv : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, Convex ℝ (Γ r x))
    (hΓ_cpt : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, IsCompact (Γ r x))
    (hΓ_maps : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, Γ r x ⊆ U r.succ)
    (hK_cpt : IsCompact K) (hK_sub : K ⊆ U 0)
    (hchain_sub : ∀ x ∈ U 0, composeChain (N + 1) Γ x ⊆ K) :
    ∃ xStar : V, IsKakutaniFixedPtOn (U 0) (composeChain (N + 1) Γ) xStar := by
  classical
  let Idx := {W : Set V // W ∈ 𝓝 (0 : V)}
  let rW : Idx → Idx → Prop := fun W W' ↦ W.1 ⊆ W'.1
  have hrW : IsDirectedRel rW := isDirectedRel_nhds_superset (0 : V)
  have _ : (directedTailFilter rW).NeBot := hrW.neBot_directedTailFilter
  obtain ⟨𝒰, h𝒰_le⟩ := Filter.exists_ultrafilter_le (directedTailFilter rW)
  have h𝒰_mem : ∀ {W₀ : Set V}, W₀ ∈ 𝓝 (0 : V) → ∀ᶠ W : Idx in (𝒰 : Filter Idx), W.1 ⊆ W₀ :=
    fun {W₀} hW₀ ↦ h𝒰_le ((mem_directedTailFilter_iff hrW).mpr ⟨⟨W₀, hW₀⟩, fun _ hW ↦ hW⟩)
  have horbit : ∀ W : Idx, ∃ (k : V) (u : Fin (N + 2) → V) (x : Fin (N + 1) → V)
      (y : Fin (N + 1) → V),
      k ∈ K ∧ (∀ r : Fin (N + 1), x r ∈ U r.castSucc) ∧ (∀ r : Fin (N + 1), y r ∈ Γ r (x r)) ∧
      u (Fin.last (N + 1)) - k ∈ W.1 ∧ u (Fin.last (N + 1)) - u 0 ∈ W.1 ∧
      (∀ r : Fin (N + 1), u r.castSucc - x r ∈ W.1) ∧
      (∀ r : Fin (N + 1), u r.succ - y r ∈ W.1) :=
    fun W ↦ exists_approx_orbit_of_nhds_zero hU₀_ne hU_conv hΓ_uhc hΓ_ne hΓ_conv hΓ_cpt hΓ_maps
      hK_cpt hK_sub hchain_sub W.2
  choose k u x y hkK hxU hyΓ huk hu0 hux huy using horbit
  have htend_diff_zero : ∀ {a b : Idx → V}, (∀ W : Idx, a W - b W ∈ W.1) →
      Tendsto (fun W : Idx ↦ a W - b W) (𝒰 : Filter Idx) (𝓝 0) := by
    intro a b hab O hO
    rw [Filter.mem_map]
    filter_upwards [h𝒰_mem hO] with W hW
    exact hW (hab W)
  have htend_of_diff_left : ∀ {a b : Idx → V} {l : V},
      (∀ W : Idx, a W - b W ∈ W.1) → Tendsto a (𝒰 : Filter Idx) (𝓝 l) →
      Tendsto b (𝒰 : Filter Idx) (𝓝 l) := by
    intro a b l hab hta
    have heq : b = fun W ↦ a W - (a W - b W) := funext fun W ↦ by abel
    rw [heq]
    simpa only [sub_zero] using hta.sub (htend_diff_zero hab)
  have htend_of_diff_right : ∀ {a b : Idx → V} {l : V},
      (∀ W : Idx, a W - b W ∈ W.1) → Tendsto b (𝒰 : Filter Idx) (𝓝 l) →
      Tendsto a (𝒰 : Filter Idx) (𝓝 l) := by
    intro a b l hab htb
    have heq : a = fun W ↦ b W + (a W - b W) := funext fun W ↦ by abel
    rw [heq]
    simpa only [add_zero] using htb.add (htend_diff_zero hab)
  obtain ⟨kStar, hkStarK, htk⟩ := hK_cpt.ultrafilter_le_nhds' (𝒰.map k)
    (Ultrafilter.mem_coe.mp (Filter.mem_map.mpr (Filter.univ_mem' hkK)))
  have htk_tend : Tendsto k (𝒰 : Filter Idx) (𝓝 kStar) := htk
  have htu_last : Tendsto (fun W ↦ u W (Fin.last (N + 1))) (𝒰 : Filter Idx) (𝓝 kStar) :=
    htend_of_diff_right huk htk_tend
  have htu_zero : Tendsto (fun W ↦ u W 0) (𝒰 : Filter Idx) (𝓝 kStar) :=
    htend_of_diff_left hu0 htu_last
  have hprop : ∀ r : ℕ, ∀ (hr : r ≤ N + 1), ∃ p : Fin (r + 1) → V,
      p 0 = kStar ∧ (∀ j : Fin (r + 1), p j ∈ U ⟨j.1, by omega⟩) ∧
      (∀ j : Fin r, p j.succ ∈ Γ ⟨j.1, by omega⟩ (p j.castSucc)) ∧
      Tendsto (fun W ↦ u W ⟨r, by omega⟩) (𝒰 : Filter Idx) (𝓝 (p (Fin.last r))) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ ↦ kStar, rfl, fun j ↦ ?_, fun j ↦ j.elim0, htu_zero⟩
      have hj : (⟨j.1, by omega⟩ : Fin (N + 2)) = 0 := by ext; simp [Fin.eq_zero j]
      rw [hj]
      exact hK_sub hkStarK
    | succ r ih =>
      intro hr
      obtain ⟨p_prev, hp0, hpU, hpΓ, htu_r⟩ := ih (by omega)
      let rFin : Fin (N + 1) := ⟨r, by omega⟩
      have htx_r : Tendsto (fun W ↦ x W rFin) (𝒰 : Filter Idx) (𝓝 (p_prev (Fin.last r))) :=
        htend_of_diff_left (fun W ↦ hux W rFin) htu_r
      have hp_last_U : p_prev (Fin.last r) ∈ U rFin.castSucc := hpU (Fin.last r)
      obtain ⟨yStar, hyStar_mem, hty_r⟩ :=
        ultrafilter_exists_tendsto_of_upperHemicontinuousOn (hΓ_uhc rFin) hp_last_U
          (hΓ_cpt rFin _ hp_last_U) (fun W ↦ hxU W rFin) (fun W ↦ hyΓ W rFin) htx_r
      have htu_succ : Tendsto (fun W ↦ u W ⟨r + 1, by omega⟩) (𝒰 : Filter Idx) (𝓝 yStar) :=
        htend_of_diff_right (fun W ↦ huy W rFin) hty_r
      refine ⟨Fin.snoc p_prev yStar, ?_, ?_, ?_, ?_⟩
      · simpa [Fin.snoc_apply_zero] using hp0
      · refine Fin.lastCases ?_ (fun j ↦ ?_)
        · rw [Fin.snoc_last]
          exact hΓ_maps rFin _ hp_last_U hyStar_mem
        · rw [Fin.snoc_castSucc]
          exact hpU j
      · refine Fin.lastCases ?_ (fun j ↦ ?_)
        · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          exact hyStar_mem
        · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hpΓ j
      · simpa only [Fin.snoc_last] using htu_succ
  obtain ⟨p, hp0, _, hpΓ, htu_N⟩ := hprop (N + 1) le_rfl
  have hp_last_eq : p (Fin.last (N + 1)) = kStar :=
    tendsto_nhds_unique htu_N htu_last
  refine ⟨kStar, isKakutaniFixedPtOn_iff.mpr ⟨hK_sub hkStarK, ?_⟩⟩
  exact mem_composeChain_iff_exists_seq.mpr ⟨p, hp0, hp_last_eq, hpΓ⟩

/-- **Lassonde's Fixed-Point Theorem (subspace-closure compactness form)**: under the same
hypotheses on $U_0, \dots, U_{N+1}$ and $\Gamma_0, \dots, \Gamma_N$ together with
$U_{N+1} = U_0$, if the closure of $\bigcup_{x \in U_0} \mathrm{composeChain}\,(N+1)\,\Gamma\,x$
in the subspace topology of $U_0$ is compact, then $\mathrm{composeChain}\,(N+1)\,\Gamma$ admits
a Kakutani fixed point in $U_0$. -/
theorem exists_isKakutaniFixedPtOn_composeChain {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    [T2Space V] {N : ℕ} {U : Fin (N + 2) → Set V} {Γ : Fin (N + 1) → V → Set V}
    (hU₀_ne : (U 0).Nonempty) (hU_conv : ∀ r, Convex ℝ (U r))
    (hU_last : U (Fin.last (N + 1)) = U 0)
    (hΓ_uhc : ∀ r : Fin (N + 1), UpperHemicontinuousOn (Γ r) (U r.castSucc))
    (hΓ_ne : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, (Γ r x).Nonempty)
    (hΓ_conv : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, Convex ℝ (Γ r x))
    (hΓ_cpt : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, IsCompact (Γ r x))
    (hΓ_maps : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, Γ r x ⊆ U r.succ)
    (hK_cpt : IsCompact (closure ((Subtype.val : U 0 → V) ⁻¹'
      (⋃ x ∈ U 0, composeChain (N + 1) Γ x)))) :
    ∃ xStar : V, IsKakutaniFixedPtOn (U 0) (composeChain (N + 1) Γ) xStar := by
  let S : Set (U 0) :=
    (Subtype.val : U 0 → V) ⁻¹' (⋃ x ∈ U 0, composeChain (N + 1) Γ x)
  let K : Set V := Subtype.val '' closure S
  refine exists_isKakutaniFixedPtOn_composeChain_of_compact_subset hU₀_ne hU_conv
    hΓ_uhc hΓ_ne hΓ_conv hΓ_cpt hΓ_maps (hK_cpt.image continuous_subtype_val)
    (Subtype.coe_image_subset (U 0) (closure S)) fun x hx y hy ↦ ?_
  have hyU : y ∈ U 0 := by
    rw [← hU_last]
    exact composeChain_mapsTo hΓ_maps x hx hy
  exact ⟨⟨y, hyU⟩, subset_closure (Set.mem_biUnion hx hy), rfl⟩

/-- **Lassonde's Fixed-Point Theorem (closed-domain ambient-closure form)**: when $U_0$ is closed
in $V$, $U_{N+1} = U_0$, and the ambient closure
$\overline{\bigcup_{x \in U_0} \mathrm{composeChain}\,(N+1)\,\Gamma\,x}$ is compact in $V$,
$\mathrm{composeChain}\,(N+1)\,\Gamma$ admits a Kakutani fixed point in $U_0$. -/
theorem exists_isKakutaniFixedPtOn_composeChain_of_isClosed {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [LocallyConvexSpace ℝ V] [T2Space V] {N : ℕ} {U : Fin (N + 2) → Set V}
    {Γ : Fin (N + 1) → V → Set V}
    (hU₀_ne : (U 0).Nonempty) (hU₀_closed : IsClosed (U 0)) (hU_conv : ∀ r, Convex ℝ (U r))
    (hU_last : U (Fin.last (N + 1)) = U 0)
    (hΓ_uhc : ∀ r : Fin (N + 1), UpperHemicontinuousOn (Γ r) (U r.castSucc))
    (hΓ_ne : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, (Γ r x).Nonempty)
    (hΓ_conv : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, Convex ℝ (Γ r x))
    (hΓ_cpt : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, IsCompact (Γ r x))
    (hΓ_maps : ∀ r : Fin (N + 1), ∀ x ∈ U r.castSucc, Γ r x ⊆ U r.succ)
    (hK_cpt : IsCompact (closure (⋃ x ∈ U 0, composeChain (N + 1) Γ x))) :
    ∃ xStar : V, IsKakutaniFixedPtOn (U 0) (composeChain (N + 1) Γ) xStar := by
  have hsub : closure (⋃ x ∈ U 0, composeChain (N + 1) Γ x) ⊆ U 0 := by
    refine hU₀_closed.closure_subset_iff.mpr ?_
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨x, hx, hyx⟩
    rw [← hU_last]
    exact composeChain_mapsTo hΓ_maps x hx hyx
  exact exists_isKakutaniFixedPtOn_composeChain_of_compact_subset hU₀_ne hU_conv
    hΓ_uhc hΓ_ne hΓ_conv hΓ_cpt hΓ_maps hK_cpt hsub
    fun x hx ↦ (Set.subset_biUnion_of_mem hx).trans subset_closure

/-- **Lassonde's Fixed-Point Theorem (two-step closed-domain specialization)**: let $V$ be a
Hausdorff locally convex real topological vector space, let $U_0, U_1 \subseteq V$ be convex with
$U_0$ nonempty and closed, and let $\Gamma_0, \Gamma_1 : V \to \mathcal{P}(V)$ be upper
hemicontinuous on $U_0$ and $U_1$ respectively with nonempty, compact, convex values mapping
$U_0$ into $U_1$ and $U_1$ into $U_0$. If $\overline{\bigcup_{x \in U_0} (\Gamma_1 \circ \Gamma_0)
(x)}$ is compact in $V$, then $\Gamma_1 \circ \Gamma_0$ admits a Kakutani fixed point in $U_0$. -/
theorem exists_isKakutaniFixedPtOn_compose_of_isClosed {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    [T2Space V] {U₀ U₁ : Set V} {Γ₀ Γ₁ : V → Set V}
    (hU₀_ne : U₀.Nonempty) (hU₀_closed : IsClosed U₀) (hU₀_conv : Convex ℝ U₀)
    (hU₁_conv : Convex ℝ U₁)
    (hΓ₀_uhc : UpperHemicontinuousOn Γ₀ U₀) (hΓ₀_ne : ∀ x ∈ U₀, (Γ₀ x).Nonempty)
    (hΓ₀_conv : ∀ x ∈ U₀, Convex ℝ (Γ₀ x)) (hΓ₀_cpt : ∀ x ∈ U₀, IsCompact (Γ₀ x))
    (hΓ₀_maps : ∀ x ∈ U₀, Γ₀ x ⊆ U₁)
    (hΓ₁_uhc : UpperHemicontinuousOn Γ₁ U₁) (hΓ₁_ne : ∀ y ∈ U₁, (Γ₁ y).Nonempty)
    (hΓ₁_conv : ∀ y ∈ U₁, Convex ℝ (Γ₁ y)) (hΓ₁_cpt : ∀ y ∈ U₁, IsCompact (Γ₁ y))
    (hΓ₁_maps : ∀ y ∈ U₁, Γ₁ y ⊆ U₀)
    (hK_cpt : IsCompact (closure (⋃ x ∈ U₀, composeCorrespondence Γ₁ Γ₀ x))) :
    ∃ u : V, IsKakutaniFixedPtOn U₀ (composeCorrespondence Γ₁ Γ₀) u := by
  let U : Fin 3 → Set V := ![U₀, U₁, U₀]
  let Γ : Fin 2 → V → Set V := ![Γ₀, Γ₁]
  have htwo : composeChain 2 Γ = composeCorrespondence Γ₁ Γ₀ := composeChain_two Γ
  rw [← htwo]
  refine exists_isKakutaniFixedPtOn_composeChain_of_isClosed (N := 1) (U := U) (Γ := Γ)
    hU₀_ne hU₀_closed ?_ rfl ?_ ?_ ?_ ?_ ?_ (by simpa [U, htwo] using hK_cpt)
  · exact Fin.forall_fin_succ.mpr ⟨hU₀_conv, Fin.forall_fin_two.mpr ⟨hU₁_conv, hU₀_conv⟩⟩
  · exact Fin.forall_fin_two.mpr ⟨hΓ₀_uhc, hΓ₁_uhc⟩
  · exact Fin.forall_fin_two.mpr ⟨hΓ₀_ne, hΓ₁_ne⟩
  · exact Fin.forall_fin_two.mpr ⟨hΓ₀_conv, hΓ₁_conv⟩
  · exact Fin.forall_fin_two.mpr ⟨hΓ₀_cpt, hΓ₁_cpt⟩
  · exact Fin.forall_fin_two.mpr ⟨hΓ₀_maps, hΓ₁_maps⟩

end LassondeFixedPoint

section SharpnessAndNonVacuityWitnesses

private lemma biUnion_half_Ioo_eq :
    (⋃ x ∈ Set.Ioo (0 : ℝ) 1, ({x / 2} : Set ℝ)) = Set.Ioo (0 : ℝ) (1 / 2) := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, Set.mem_Ioo]
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hy0, hy1⟩
    exact ⟨2 * y, ⟨by linarith, by linarith⟩, by ring⟩

/-- For the self-map $x \mapsto \{x / 2\}$ on $(0, 1)$, the ambient closure
$\overline{\bigcup_{x \in (0, 1)} \{x / 2\}} = [0, 1 / 2]$ in $\mathbb{R}$ is compact. -/
theorem isCompact_closure_half_Ioo :
    IsCompact (closure (⋃ x ∈ Set.Ioo (0 : ℝ) 1, ({x / 2} : Set ℝ))) := by
  rw [biUnion_half_Ioo_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)]
  exact isCompact_Icc

/-- For the self-map $x \mapsto \{x / 2\}$ on $(0, 1)$, the closure of
$\bigcup_{x \in (0, 1)} \{x / 2\}$ inside the subspace topology of $(0, 1)$ is not compact, showing
that ambient-closure compactness does not suffice when $U_0$ is not closed. -/
theorem not_isCompact_closure_subspace_half_Ioo :
    ¬ IsCompact (closure ((Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) ⁻¹'
      (⋃ x ∈ Set.Ioo (0 : ℝ) 1, ({x / 2} : Set ℝ)))) := by
  intro hcpt
  let S : Set (Set.Ioo (0 : ℝ) 1) :=
    (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) ⁻¹' (⋃ x ∈ Set.Ioo (0 : ℝ) 1, ({x / 2} : Set ℝ))
  have hK_closed : IsClosed (Subtype.val '' closure S) :=
    (hcpt.image continuous_subtype_val).isClosed
  have hmem : ∀ n : ℕ, (1 / (2 * ((n : ℝ) + 3))) ∈ Subtype.val '' closure S := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hval_Ioo : (1 / (2 * ((n : ℝ) + 3))) ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_lt_one (by positivity)]
        linarith
    have hval_half : (1 / (2 * ((n : ℝ) + 3))) ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      constructor
      · positivity
      · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
    have hmem_S : (⟨1 / (2 * ((n : ℝ) + 3)), hval_Ioo⟩ : Set.Ioo (0 : ℝ) 1) ∈ S := by
      change (1 / (2 * ((n : ℝ) + 3))) ∈ ⋃ x ∈ Set.Ioo (0 : ℝ) 1, ({x / 2} : Set ℝ)
      rwa [biUnion_half_Ioo_eq]
    exact ⟨⟨1 / (2 * ((n : ℝ) + 3)), hval_Ioo⟩, subset_closure hmem_S, rfl⟩
  have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n : ℝ) + 3))) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 3)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)
    exact (tendsto_inv_atTop_zero.comp hden).congr fun n ↦ (one_div _).symm
  have h0_mem : (0 : ℝ) ∈ Subtype.val '' closure S :=
    hK_closed.mem_of_tendsto hlim (Eventually.of_forall hmem)
  rcases h0_mem with ⟨⟨z, hzIoo⟩, -, hz0⟩
  simp only at hz0
  subst hz0
  exact lt_irrefl 0 hzIoo.1

/-- The self-map $x \mapsto \{x / 2\}$ on $(0, 1)$ admits no fixed point in $(0, 1)$, witnessing
the sharpness of the closedness / subspace-closure compactness hypotheses in Lassonde's theorem. -/
theorem not_exists_fixedPt_half_Ioo :
    ¬ ∃ u ∈ Set.Ioo (0 : ℝ) 1, u ∈ ({u / 2} : Set ℝ) := by
  rintro ⟨u, hu, hu_mem⟩
  rw [Set.mem_singleton_iff] at hu_mem
  linarith [hu.1]

private lemma upperHemicontinuousOn_Icc_of_continuousOn {s : Set ℝ} {a b : ℝ → ℝ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hle : ∀ x ∈ s, a x ≤ b x) :
    UpperHemicontinuousOn (fun x ↦ Set.Icc (a x) (b x)) s := by
  rw [upperHemicontinuousOn_iff_exists_nhds]
  intro x hx W hWo hIccW
  have haW : a x ∈ W := hIccW ⟨le_rfl, hle x hx⟩
  have hbW : b x ∈ W := hIccW ⟨hle x hx, le_rfl⟩
  rcases Metric.isOpen_iff.mp hWo (a x) haW with ⟨δ₁, hδ₁, hball₁⟩
  rcases Metric.isOpen_iff.mp hWo (b x) hbW with ⟨δ₂, hδ₂, hball₂⟩
  have ha_ev : ∀ᶠ x' in 𝓝[s] x, a x' ∈ Metric.ball (a x) δ₁ :=
    (ha x hx) (Metric.ball_mem_nhds (a x) hδ₁)
  have hb_ev : ∀ᶠ x' in 𝓝[s] x, b x' ∈ Metric.ball (b x) δ₂ :=
    (hb x hx) (Metric.ball_mem_nhds (b x) hδ₂)
  rw [eventually_nhdsWithin_iff] at ha_ev hb_ev
  refine ⟨_, ha_ev.and hb_ev, fun x' hx's hx'N y hy ↦ ?_⟩
  have ha_ball := hx'N.1 hx's
  have hb_ball := hx'N.2 hx's
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha_ball hb_ball
  by_cases hy1 : y < a x
  · apply hball₁
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, ha_ball.1], by linarith⟩
  · by_cases hy2 : b x < y
    · apply hball₂
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [hy.2, hb_ball.2]⟩
    · exact hIccW ⟨not_lt.mp hy1, not_lt.mp hy2⟩

/-- First witness correspondence on $[0, 1]$ taking values in $[1, 2]$:
$\Gamma_0(x) := [1 + x / 4,\, 2 - x / 4]$. -/
noncomputable def lassondeWitnessMap₀ (x : ℝ) : Set ℝ :=
  Set.Icc (1 + x / 4) (2 - x / 4)

/-- Definitional unfolding of `lassondeWitnessMap₀`. -/
lemma lassondeWitnessMap₀_def (x : ℝ) :
    lassondeWitnessMap₀ x = Set.Icc (1 + x / 4) (2 - x / 4) :=
  rfl

/-- Second witness correspondence on $[1, 2]$ taking values in $[0, 1]$:
$\Gamma_1(y) := [(y - 1) / 3,\, (y + 1) / 3]$. -/
noncomputable def lassondeWitnessMap₁ (y : ℝ) : Set ℝ :=
  Set.Icc ((y - 1) / 3) ((y + 1) / 3)

/-- Definitional unfolding of `lassondeWitnessMap₁`. -/
lemma lassondeWitnessMap₁_def (y : ℝ) :
    lassondeWitnessMap₁ y = Set.Icc ((y - 1) / 3) ((y + 1) / 3) :=
  rfl

/-- Explicit evaluation of the two-step witness composition: for every $x \in [0, 1]$,
$(\Gamma_1 \circ \Gamma_0)(x) = [x / 12,\, 1 - x / 12]$. -/
theorem composeCorrespondence_lassondeWitness_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    composeCorrespondence lassondeWitnessMap₁ lassondeWitnessMap₀ x =
      Set.Icc (x / 12) (1 - x / 12) := by
  ext z
  rw [mem_composeCorrespondence_iff]
  simp only [lassondeWitnessMap₀, lassondeWitnessMap₁, Set.mem_Icc]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hz1, hz2⟩
    by_cases hmid : z ≤ (2 + x / 4) / 3
    · refine ⟨1 + x / 4, ⟨le_rfl, by linarith [hx.2]⟩, ?_, by linarith⟩
      linarith
    · refine ⟨2 - x / 4, ⟨by linarith [hx.2], le_rfl⟩, ?_, by linarith⟩
      linarith [hx.1, hx.2]

/-- Nontrivial two-step non-vacuity witness: the correspondence pair `(lassondeWitnessMap₀,
lassondeWitnessMap₁)` between $U_0 = [0, 1]$ and $U_1 = [1, 2]$ satisfies all hypotheses of
`exists_isKakutaniFixedPtOn_compose_of_isClosed` and hence admits a fixed point $u \in [0, 1]$
with $u \in (\Gamma_1 \circ \Gamma_0)(u)$. -/
theorem exists_isKakutaniFixedPtOn_lassondeWitness :
    ∃ u : ℝ, IsKakutaniFixedPtOn (Set.Icc (0 : ℝ) 1)
      (composeCorrespondence lassondeWitnessMap₁ lassondeWitnessMap₀) u := by
  have hΓ₀_uhc : UpperHemicontinuousOn lassondeWitnessMap₀ (Set.Icc (0 : ℝ) 1) :=
    upperHemicontinuousOn_Icc_of_continuousOn (by fun_prop) (by fun_prop)
      fun x hx ↦ by linarith [hx.2]
  have hΓ₁_uhc : UpperHemicontinuousOn lassondeWitnessMap₁ (Set.Icc (1 : ℝ) 2) :=
    upperHemicontinuousOn_Icc_of_continuousOn (by fun_prop) (by fun_prop)
      fun y _ ↦ by linarith
  have hK_cpt : IsCompact
      (closure (⋃ x ∈ Set.Icc (0 : ℝ) 1,
        composeCorrespondence lassondeWitnessMap₁ lassondeWitnessMap₀ x)) := by
    refine isCompact_Icc.of_isClosed_subset isClosed_closure
      ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).closure_subset_iff.mpr ?_)
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨x, hx, hzx⟩
    rw [composeCorrespondence_lassondeWitness_eq hx] at hzx
    exact ⟨by linarith [hx.1, hzx.1], by linarith [hx.1, hzx.2]⟩
  refine exists_isKakutaniFixedPtOn_compose_of_isClosed
    (⟨0, by norm_num⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) isClosed_Icc (convex_Icc 0 1)
    (convex_Icc 1 2) hΓ₀_uhc ?_ ?_ ?_ ?_ hΓ₁_uhc ?_ ?_ ?_ ?_ hK_cpt
  · exact fun x hx ↦ ⟨1 + x / 4, le_rfl, by linarith [hx.2]⟩
  · exact fun x _ ↦ convex_Icc _ _
  · exact fun x _ ↦ isCompact_Icc
  · exact fun x hx y hy ↦ ⟨by linarith [hx.1, hy.1], by linarith [hx.1, hy.2]⟩
  · exact fun y _ ↦ ⟨(y - 1) / 3, le_rfl, by linarith⟩
  · exact fun y _ ↦ convex_Icc _ _
  · exact fun y _ ↦ isCompact_Icc
  · exact fun y hy z hz ↦ ⟨by linarith [hy.1, hz.1], by linarith [hy.2, hz.2]⟩

end SharpnessAndNonVacuityWitnesses

end CompositionalKakutani
