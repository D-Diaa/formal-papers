module

public import PaperLib.Dynamics.FixedPoints.EquivariantDegree
public import PaperLib.Dynamics.FixedPoints.RealDegree
import PaperLib.Dynamics.FixedPoints.BasicDegree
import PaperLib.Dynamics.FixedPoints.Linearization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Fixed-Submodule Brouwer Restrictions, Admissible Equivariant Degree, and Borsuk Parity

This module formalizes fixed-submodule restrictions $(f^H, \Omega^H)$ on $V^H$, fixed-point Brouwer
degree theories (`Dynamics.FixedPointBrouwerTheory`), admissible $G$-equivariant degree theories
(`Dynamics.AdmissibleEquivariantDegreeTheory`), the Burnside-mark construction from classical
Brouwer degrees, the 1D $\mathbb{Z}^\times$ Borsuk parity theorem on $\mathbb{R}$, the
Brouwer-backed $\mathbb{Z}^\times$-equivariant degree on $\mathbb{R}$, and geometric witnesses
contrasting non-normal $-\mathrm{Id}_{\mathbb{R}}$ with the regular normal cubic map $x^3 - x$.

## Main declarations

- `Dynamics.fixedSubmoduleDomain`, `MulAction.IsEquivariant.restrictFixedSubmodule`,
  `Dynamics.IsAdmissibleGPair.isAdmissiblePair_restrictFixedSubmodule`,
  `Dynamics.IsAdmissibleGHomotopy.isAdmissibleHomotopy_restrictFixedSubmodule`: restrictions of
  domains, equivariant maps, admissible $G$-pairs, and admissible $G$-homotopies to $V^H$.
- `Dynamics.FixedPointBrouwerTheory`, `Dynamics.AdmissibleEquivariantDegreeTheory`,
  `Dynamics.AdmissibleEquivariantDegreeTheory.ofFixedPointBrouwerTheory`,
  `Dynamics.brouwerFixedPointBrouwerTheory`: axiomatic theories and Burnside-mark construction.
- `Dynamics.dvd_brouwerDegreeZero_sub_ite_units_int`,
  `Dynamics.unitsIntRealBrouwerEquivariantDegreeTheory`,
  `Dynamics.isRegularNormalMap_cubic_annulus_units_int`: 1D Borsuk parity, $\mathbb{Z}^\times$
  equivariant degree on $\mathbb{R}$, and regular normal cubic witness on a symmetric annulus.
-/

public section

namespace Dynamics

section FixedSubmoduleBrouwerRestriction

variable {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]
/-- Preimage $\Omega^H$ of $\Omega \subseteq V$ in `fixedSubmodule ℝ H V`. -/
@[expose]
def fixedSubmoduleDomain (H : Subgroup G) (Ω : Set V) : Set (fixedSubmodule ℝ H V) :=
  (Subtype.val : fixedSubmodule ℝ H V → V) ⁻¹' Ω

/-- Definitional equality for `Dynamics.fixedSubmoduleDomain`. -/
theorem fixedSubmoduleDomain_def (H : Subgroup G) (Ω : Set V) :
    fixedSubmoduleDomain H Ω = (Subtype.val : fixedSubmodule ℝ H V → V) ⁻¹' Ω := rfl

/-- Membership characterization for `Dynamics.fixedSubmoduleDomain`. -/
@[simp, grind =]
theorem mem_fixedSubmoduleDomain_iff {H : Subgroup G} {Ω : Set V} {x : fixedSubmodule ℝ H V} :
    x ∈ fixedSubmoduleDomain H Ω ↔ (x : V) ∈ Ω := Iff.rfl

/-- The fixed-submodule domain of the empty set is empty. -/
@[simp, grind =]
theorem fixedSubmoduleDomain_empty (H : Subgroup G) : fixedSubmoduleDomain H (∅ : Set V) = ∅ := rfl

/-- If $\Omega \subseteq V$ is open, then $\Omega^H$ is open in $V^H$. -/
theorem isOpen_fixedSubmoduleDomain {H : Subgroup G} {Ω : Set V} (hΩ : IsOpen Ω) :
    IsOpen (fixedSubmoduleDomain H Ω) := hΩ.preimage continuous_subtype_val

/-- If $\Omega \subseteq V$ is bounded, then $\Omega^H$ is bounded in $V^H$. -/
theorem isBounded_fixedSubmoduleDomain {H : Subgroup G} {Ω : Set V} (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded (fixedSubmoduleDomain H Ω) := by
  rw [Metric.isBounded_iff] at hΩ ⊢
  rcases hΩ with ⟨C, hC⟩; exact ⟨C, fun _ hx _ hy ↦ hC hx hy⟩

/-- The closure of $\Omega^H$ in $V^H$ is contained in $(\overline{\Omega})^H$. -/
theorem closure_fixedSubmoduleDomain_subset (H : Subgroup G) (Ω : Set V) :
    closure (fixedSubmoduleDomain H Ω) ⊆ fixedSubmoduleDomain H (closure Ω) :=
  continuous_subtype_val.closure_preimage_subset Ω

/-- For open $\Omega \subseteq V$, the boundary $\partial(\Omega^H)$ in $V^H$ is contained in
$(\partial \Omega)^H$. -/
theorem frontier_fixedSubmoduleDomain_subset {H : Subgroup G} {Ω : Set V} (hΩ : IsOpen Ω) :
    frontier (fixedSubmoduleDomain H Ω) ⊆ fixedSubmoduleDomain H (frontier Ω) := fun x hx ↦ by
  have hx_not : x ∉ fixedSubmoduleDomain H Ω :=
    (isOpen_fixedSubmoduleDomain (H := H) hΩ).interior_eq ▸ hx.2
  exact ⟨closure_fixedSubmoduleDomain_subset H Ω hx.1, hΩ.interior_eq.symm ▸ hx_not⟩

/-- Restriction $f^H : V^H \to V^H$ of a $G$-equivariant map $f : V \to V$ to
`fixedSubmodule ℝ H V`. -/
@[expose]
def _root_.MulAction.IsEquivariant.restrictFixedSubmodule {f : V → V}
    (hf : MulAction.IsEquivariant G f) (H : Subgroup G) (x : fixedSubmodule ℝ H V) :
    fixedSubmodule ℝ H V := ⟨f x.1, hf.mapsTo_fixedSubmodule H x.2⟩

/-- Definitional equality for `MulAction.IsEquivariant.restrictFixedSubmodule`. -/
theorem _root_.MulAction.IsEquivariant.restrictFixedSubmodule_def {f : V → V}
    (hf : MulAction.IsEquivariant G f) (H : Subgroup G) :
    hf.restrictFixedSubmodule H = fun x ↦ ⟨f x.1, hf.mapsTo_fixedSubmodule H x.2⟩ := rfl

/-- Underlying vector coercion of `MulAction.IsEquivariant.restrictFixedSubmodule`. -/
@[simp, grind =]
theorem coe_restrictFixedSubmodule_apply {f : V → V} (hf : MulAction.IsEquivariant G f)
    (H : Subgroup G) (x : fixedSubmodule ℝ H V) :
    (hf.restrictFixedSubmodule H x : V) = f x.1 := rfl

/-- Restricting the identity map to `fixedSubmodule ℝ H V` gives the identity. -/
@[simp, grind =] theorem restrictFixedSubmodule_id (H : Subgroup G) :
    (MulAction.IsEquivariant.id G V).restrictFixedSubmodule H = id := by ext x; rfl

/-- If $(f, \Omega)$ is an admissible $G$-pair on $V$, then $(f^H, \Omega^H)$ is a classical
admissible pair on $V^H$. -/
theorem IsAdmissibleGPair.isAdmissiblePair_restrictFixedSubmodule {f : V → V} {Ω : Set V}
    (hf : IsAdmissibleGPair G f Ω) (H : Subgroup G) :
    IsAdmissiblePair (hf.isEquivariant.restrictFixedSubmodule H) (fixedSubmoduleDomain H Ω) := by
  rw [isAdmissiblePair_iff_forall_frontier]
  refine ⟨isOpen_fixedSubmoduleDomain hf.isOpen, isBounded_fixedSubmoduleDomain hf.isBounded,
    ?_, fun x hx h0 ↦ hf.ne_zero_on_frontier x.1
      (frontier_fixedSubmoduleDomain_subset hf.isOpen hx) (congr_arg Subtype.val h0)⟩
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  exact hf.continuousOn.comp continuous_subtype_val.continuousOn
    (closure_fixedSubmoduleDomain_subset H Ω)

/-- If $h : \mathbb{R} \to V \to V$ is an admissible $G$-homotopy on $\Omega$, then its
restriction $t \mapsto h(t, \cdot)^H$ is a classical admissible homotopy at $0$ on $\Omega^H$. -/
theorem IsAdmissibleGHomotopy.isAdmissibleHomotopy_restrictFixedSubmodule
    {h : ℝ → V → V} {Ω : Set V} (hhom : IsAdmissibleGHomotopy G h Ω) (H : Subgroup G)
    (heq : ∀ t : ℝ, MulAction.IsEquivariant G (h t)) :
    IsAdmissibleHomotopy (fun t ↦ (heq t).restrictFixedSubmodule H)
      (fixedSubmoduleDomain H Ω) (fun _ ↦ 0) := by
  have h0 : IsAdmissibleGPair G (h 0) Ω := hhom.admissible_at (Set.left_mem_Icc.mpr zero_le_one)
  rw [isAdmissibleHomotopy_iff]
  refine ⟨isOpen_fixedSubmoduleDomain h0.isOpen, isBounded_fixedSubmoduleDomain h0.isBounded,
    ?_, continuousOn_const, fun t ht ⟨x, hx, h0_eq⟩ ↦ (hhom.admissible_at ht).ne_zero_on_frontier
      x.1 (frontier_fixedSubmoduleDomain_subset h0.isOpen hx) (congr_arg Subtype.val h0_eq)⟩
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  exact hhom.continuousOn_uncurry.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
    fun ⟨_, x⟩ ⟨ht, hx⟩ ↦ ⟨ht, closure_fixedSubmoduleDomain_subset H Ω hx⟩

/-- Normalization of the restricted Brouwer degree on $V^H$ when $0 \in \Omega$. -/
theorem brouwerDegreeZero_restrictFixedSubmodule_id (H : Subgroup G)
    [BrouwerDegreeTheory (fixedSubmodule ℝ H V)] {Ω : Set V}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (h0 : (0 : V) ∈ Ω) :
    brouwerDegreeZero ((MulAction.IsEquivariant.id G V).restrictFixedSubmodule H)
      (fixedSubmoduleDomain H Ω) = 1 := by
  rw [restrictFixedSubmodule_id]
  exact brouwerDegreeZero_id (isOpen_fixedSubmoduleDomain hopen)
    (isBounded_fixedSubmoduleDomain hbdd) h0

/-- Kronecker existence for the restricted Brouwer degree on $V^H$. -/
theorem exists_zero_mem_fixedPointsSet_of_brouwerDegreeZero_ne_zero (H : Subgroup G)
    [BrouwerDegreeTheory (fixedSubmodule ℝ H V)] {f : V → V} {Ω : Set V}
    (hf : IsAdmissibleGPair G f Ω)
    (hdeg : brouwerDegreeZero (hf.isEquivariant.restrictFixedSubmodule H)
      (fixedSubmoduleDomain H Ω) ≠ 0) :
    ∃ x ∈ Ω ∩ MulAction.fixedPointsSet H V, f x = 0 := by
  have hadm := hf.isAdmissiblePair_restrictFixedSubmodule H
  rcases exists_mem_and_eq_zero_of_brouwerDegreeZero_ne_zero
      hadm.isOpen hadm.isBounded hadm.continuousOn hadm.notMem_image_frontier hdeg with
    ⟨x, hxΩ, hfx⟩
  exact ⟨x.1, ⟨hxΩ, x.2⟩, congr_arg Subtype.val hfx⟩

/-- Domain additivity of the restricted Brouwer degree on $V^H$ across disjoint open subsets
covering all zeros of $f$ in $\Omega$. -/
theorem brouwerDegreeZero_restrictFixedSubmodule_add_of_disjoint (H : Subgroup G)
    [BrouwerDegreeTheory (fixedSubmodule ℝ H V)] {f : V → V} {Ω Ω₁ Ω₂ : Set V}
    (hf : IsAdmissibleGPair G f Ω) (hopen₁ : IsOpen Ω₁) (hopen₂ : IsOpen Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂) (hsub₁ : Ω₁ ⊆ Ω) (hsub₂ : Ω₂ ⊆ Ω)
    (hcov : {x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂) :
    brouwerDegreeZero (hf.isEquivariant.restrictFixedSubmodule H) (fixedSubmoduleDomain H Ω) =
      brouwerDegreeZero (hf.isEquivariant.restrictFixedSubmodule H) (fixedSubmoduleDomain H Ω₁) +
        brouwerDegreeZero (hf.isEquivariant.restrictFixedSubmodule H)
          (fixedSubmoduleDomain H Ω₂) := by
  have hadm := hf.isAdmissiblePair_restrictFixedSubmodule H
  refine brouwerDegreeZero_add_of_disjoint hadm.isOpen hadm.isBounded hadm.continuousOn
    (isOpen_fixedSubmoduleDomain hopen₁) (isOpen_fixedSubmoduleDomain hopen₂)
    (hdisj.preimage _) (Set.preimage_mono hsub₁) (Set.preimage_mono hsub₂) ?_
  rintro ⟨x, ⟨hx_cl, hx_not⟩, hfx⟩
  have hfx' : f x.1 = 0 := congr_arg Subtype.val hfx
  by_cases hxΩ : x.1 ∈ Ω
  · exact hx_not (hcov ⟨hxΩ, hfx'⟩)
  · exact hf.ne_zero_on_frontier x.1
      ⟨closure_fixedSubmoduleDomain_subset H Ω hx_cl, hf.isOpen.interior_eq.symm ▸ hxΩ⟩ hfx'

/-- Homotopy invariance of the restricted Brouwer degree on $V^H$ along an admissible
$G$-homotopy. -/
theorem brouwerDegreeZero_restrictFixedSubmodule_homotopy_invariant (H : Subgroup G)
    [BrouwerDegreeTheory (fixedSubmodule ℝ H V)] {h : ℝ → V → V} {Ω : Set V}
    (hhom : IsAdmissibleGHomotopy G h Ω) (heq : ∀ t : ℝ, MulAction.IsEquivariant G (h t))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    brouwerDegreeZero ((heq t).restrictFixedSubmodule H) (fixedSubmoduleDomain H Ω) =
      brouwerDegreeZero ((heq 0).restrictFixedSubmodule H) (fixedSubmoduleDomain H Ω) := by
  rw [brouwerDegreeZero_def, brouwerDegreeZero_def]
  exact (hhom.isAdmissibleHomotopy_restrictFixedSubmodule H heq).brouwerDegree_eq ht

end FixedSubmoduleBrouwerRestriction

section AdmissibleDegreeStructures

/-- Fixed-point Brouwer degree theory on a pseudometric $G$-space $V$ assigning
$\mathrm{deg}(f^L, \Omega^L) \in \mathbb{Z}$ to each orbit type $o_L \in \Phi(G)$, map $f$, and
domain $\Omega \subseteq V$. -/
@[ext] structure FixedPointBrouwerTheory (G : Type*) [Group G] (V : Type*)
    [PseudoMetricSpace V] [Zero V] [MulAction G V] where
  /-- Fixed-point Brouwer degree $\mathrm{deg}(f^L, \Omega^L) \in \mathbb{Z}$. -/
  degFixed : OrbitType G → (V → V) → Set V → ℤ
  /-- Kronecker existence on $\Omega \cap V^L$ for every representative $L \in o_L$. -/
  existence : ∀ (oL : OrbitType G) (L : Subgroup G), OrbitType.mk L = oL →
    ∀ (f : V → V) (Ω : Set V), IsAdmissibleGPair G f Ω → degFixed oL f Ω ≠ 0 →
      ∃ x ∈ Ω ∩ MulAction.fixedPointsSet L V, f x = 0
  /-- Additivity on disjoint open subsets covering all zeros of $(f, \Omega)$ in $\Omega$. -/
  additivity : ∀ (oL : OrbitType G) (f : V → V) (Ω Ω₁ Ω₂ : Set V), IsAdmissibleGPair G f Ω →
    IsOpen Ω₁ → IsOpen Ω₂ → Disjoint Ω₁ Ω₂ → Ω₁ ⊆ Ω → Ω₂ ⊆ Ω →
    ({x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂) →
    degFixed oL f Ω = degFixed oL f Ω₁ + degFixed oL f Ω₂
  /-- Homotopy invariance along an admissible $G$-homotopy $h : \mathbb{R} \to V \to V$. -/
  homotopy : ∀ (oL : OrbitType G) (h : ℝ → V → V) (Ω : Set V),
    IsAdmissibleGHomotopy G h Ω → ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      degFixed oL (h t₁) Ω = degFixed oL (h t₂) Ω
  /-- Normalization when $0 \in \Omega$ on an admissible identity pair. -/
  normalization_of_mem : ∀ {Ω : Set V} (oL : OrbitType G),
    IsAdmissibleGPair G id Ω → (0 : V) ∈ Ω → degFixed oL id Ω = 1
  /-- Normalization when $0 \notin \Omega$ on an admissible identity pair. -/
  normalization_of_notMem : ∀ {Ω : Set V} (oL : OrbitType G),
    IsAdmissibleGPair G id Ω → (0 : V) ∉ Ω → degFixed oL id Ω = 0

/-- Axiomatic $G$-equivariant degree theory on admissible open bounded $G$-invariant pairs
$(f, \Omega)$ in a pseudometric $G$-space $V$ with values in $A(G)$. -/
@[ext] structure AdmissibleEquivariantDegreeTheory (G : Type*) [Group G] [Finite G] (V : Type*)
    [PseudoMetricSpace V] [Zero V] [MulAction G V] where
  /-- The $G$-equivariant degree $G\text{-}\mathrm{deg}(f, \Omega) \in A(G)$. -/
  deg : (V → V) → Set V → BurnsideRing G
  /-- Underlying fixed-point Brouwer degree $\mathrm{deg}(f^L, \Omega^L) \in \mathbb{Z}$. -/
  degFixed : OrbitType G → (V → V) → Set V → ℤ
  /-- Kronecker existence on $\Omega \cap V^{H_0}$ when the $(H_0)$-coefficient is nonzero. -/
  existence : ∀ (f : V → V) (Ω : Set V) (H₀ : Subgroup G), IsAdmissibleGPair G f Ω →
    (deg f Ω).coeff (OrbitType.mk H₀) ≠ 0 → ∃ x ∈ Ω ∩ MulAction.fixedPointsSet H₀ V, f x = 0
  /-- Additivity on disjoint open $G$-invariant subsets covering all zeros of $f$ in $\Omega$. -/
  additivity : ∀ (f : V → V) (Ω Ω₁ Ω₂ : Set V), IsAdmissibleGPair G f Ω →
    IsOpen Ω₁ → IsOpen Ω₂ → PaperLib.MulAction.IsInvariantSet G Ω₁ →
    PaperLib.MulAction.IsInvariantSet G Ω₂ →
    Disjoint Ω₁ Ω₂ → Ω₁ ⊆ Ω → Ω₂ ⊆ Ω → ({x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂) →
    deg f Ω = deg f Ω₁ + deg f Ω₂
  /-- Homotopy invariance along an admissible $G$-homotopy $h$ on $\Omega$. -/
  homotopy : ∀ (h : ℝ → V → V) (Ω : Set V),
    IsAdmissibleGHomotopy G h Ω → ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      deg (h t₁) Ω = deg (h t₂) Ω
  /-- Normalization when $0 \in \Omega$ on an admissible identity pair. -/
  normalization_of_mem : ∀ {Ω : Set V}, IsAdmissibleGPair G id Ω → (0 : V) ∈ Ω → deg id Ω = 1
  /-- Normalization when $0 \notin \Omega$ on an admissible identity pair. -/
  normalization_of_notMem : ∀ {Ω : Set V}, IsAdmissibleGPair G id Ω → (0 : V) ∉ Ω → deg id Ω = 0
  /-- Burnside downward recurrence formula on admissible $G$-pairs $(f, \Omega)$. -/
  recurrence : ∀ (f : V → V) (Ω : Set V), IsAdmissibleGPair G f Ω → ∀ (oL : OrbitType G),
    (deg f Ω).coeff oL =
      (degFixed oL f Ω - ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
        (deg f Ω).coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ)

end AdmissibleDegreeStructures

section AdmissibleEquivariantDegreeAxioms

open scoped Pointwise

variable {G : Type*} [Group G] [Finite G] {V : Type*} [PseudoMetricSpace V] [Zero V]
  [MulAction G V]
/-- Every unguarded `EquivariantDegreeTheory` restricts to an `AdmissibleEquivariantDegreeTheory`
on admissible $G$-pairs. -/
@[expose]
def AdmissibleEquivariantDegreeTheory.ofEquivariantDegreeTheory (T : EquivariantDegreeTheory G V) :
    AdmissibleEquivariantDegreeTheory G V where
  deg := T.deg
  degFixed := T.degFixed
  existence f Ω H₀ _ := T.existence f Ω H₀
  additivity f Ω Ω₁ Ω₂ _ _ _ _ _ := T.additivity f Ω Ω₁ Ω₂
  homotopy := T.homotopy
  normalization_of_mem _ h0 := T.normalization_of_mem h0
  normalization_of_notMem _ h0 := T.normalization_of_notMem h0
  recurrence f Ω _ := T.recurrence f Ω

/-- Degree field of `AdmissibleEquivariantDegreeTheory.ofEquivariantDegreeTheory T`. -/
@[simp] theorem AdmissibleEquivariantDegreeTheory.ofEquivariantDegreeTheory_deg
    (T : EquivariantDegreeTheory G V) (f : V → V) (Ω : Set V) :
    (AdmissibleEquivariantDegreeTheory.ofEquivariantDegreeTheory T).deg f Ω = T.deg f Ω := rfl

/-- Fixed-point degree field of `AdmissibleEquivariantDegreeTheory.ofEquivariantDegreeTheory T`. -/
@[simp] theorem AdmissibleEquivariantDegreeTheory.ofEquivariantDegreeTheory_degFixed
    (T : EquivariantDegreeTheory G V) (oL : OrbitType G) (f : V → V) (Ω : Set V) :
    (AdmissibleEquivariantDegreeTheory.ofEquivariantDegreeTheory T).degFixed oL f Ω =
      T.degFixed oL f Ω := rfl

/-- Strengthened existence on admissible $G$-pairs including $(H_0) \le (G_x)$. -/
theorem AdmissibleEquivariantDegreeTheory.exists_zero_and_le_stabilizer
    (T : AdmissibleEquivariantDegreeTheory G V) {f : V → V} {Ω : Set V} {H₀ : Subgroup G}
    (hf : IsAdmissibleGPair G f Ω) (hcoeff : (T.deg f Ω).coeff (OrbitType.mk H₀) ≠ 0) :
    ∃ x ∈ Ω ∩ MulAction.fixedPointsSet H₀ V,
      f x = 0 ∧ OrbitType.mk H₀ ≤ OrbitType.mk (MulAction.stabilizer G x) := by
  rcases T.existence f Ω H₀ hf hcoeff with ⟨x, hx, hfx⟩
  refine ⟨x, hx, hfx, OrbitType.mk_le_mk_iff.mpr ⟨1, ?_⟩⟩
  rw [map_one, one_smul]; exact MulAction.mem_fixedPointsSet_iff_le_stabilizer.mp hx.2

/-- For any $G$-equivariant map $f$, `T.deg f ∅ = 0`. -/
theorem AdmissibleEquivariantDegreeTheory.deg_empty
    (T : AdmissibleEquivariantDegreeTheory G V) {f : V → V} (hf : MulAction.IsEquivariant G f) :
    T.deg f ∅ = 0 := by
  have h := T.additivity f ∅ ∅ ∅ (isAdmissibleGPair_empty hf) isOpen_empty isOpen_empty
    PaperLib.MulAction.isInvariantSet_empty PaperLib.MulAction.isInvariantSet_empty
    (Set.disjoint_empty ∅) Set.Subset.rfl Set.Subset.rfl (by simp)
  simpa using h.symm

/-- Excision on admissible $G$-pairs: if open $G$-invariant $\Omega_0 \subseteq \Omega$ contains
all zeros of $f$ in $\Omega$, then `T.deg f Ω = T.deg f Ω₀`. -/
theorem AdmissibleEquivariantDegreeTheory.excision
    (T : AdmissibleEquivariantDegreeTheory G V) {f : V → V} {Ω Ω₀ : Set V}
    (hf : IsAdmissibleGPair G f Ω) (hO₀ : IsOpen Ω₀)
    (hI₀ : PaperLib.MulAction.IsInvariantSet G Ω₀)
    (hsub : Ω₀ ⊆ Ω) (hcov : {x : V | x ∈ Ω ∧ f x = 0} ⊆ Ω₀) : T.deg f Ω = T.deg f Ω₀ := by
  rw [T.additivity f Ω Ω₀ ∅ hf hO₀ isOpen_empty hI₀ PaperLib.MulAction.isInvariantSet_empty
    (Set.disjoint_empty Ω₀) hsub (Set.empty_subset _) (by simpa using hcov),
    T.deg_empty hf.isEquivariant, add_zero]

/-- If $(f, \Omega)$ has no zeros in $\Omega$, its equivariant degree is $0$. -/
theorem AdmissibleEquivariantDegreeTheory.deg_eq_zero_of_ne_zero
    (T : AdmissibleEquivariantDegreeTheory G V) {f : V → V} {Ω : Set V}
    (hf : IsAdmissibleGPair G f Ω) (hne : ∀ x ∈ Ω, f x ≠ 0) : T.deg f Ω = 0 := by
  rw [T.excision hf isOpen_empty PaperLib.MulAction.isInvariantSet_empty (Set.empty_subset Ω)
    (fun x hx ↦ False.elim (hne x hx.1 hx.2)), T.deg_empty hf.isEquivariant]

/-- Stability of an admissible $G$-equivariant degree under equivariant boundary approximations. -/
theorem AdmissibleEquivariantDegreeTheory.deg_eq_of_norm_sub_lt {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [DistribMulAction G W] [SMulCommClass G ℝ W]
    (T : AdmissibleEquivariantDegreeTheory G W) {f f₀ : W → W} {Ω : Set W}
    (hf : IsAdmissibleGPair G f Ω) (hf₀_eq : MulAction.IsEquivariant G f₀)
    (hf₀_cont : ContinuousOn f₀ (closure Ω))
    (happrox : ∀ x ∈ frontier Ω, ‖f x - f₀ x‖ < ‖f x‖) : T.deg f₀ Ω = T.deg f Ω := by
  simpa using T.homotopy _ Ω
    (isAdmissibleGHomotopy_linear_of_norm_sub_lt hf hf₀_eq hf₀_cont happrox)
    1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩

/-- Any two `AdmissibleEquivariantDegreeTheory` structures with the same `degFixed` agree on every
admissible $G$-pair. -/
theorem AdmissibleEquivariantDegreeTheory.deg_eq_of_degFixed_eq
    {T₁ T₂ : AdmissibleEquivariantDegreeTheory G V} (h : T₁.degFixed = T₂.degFixed) {f : V → V}
    {Ω : Set V} (hf : IsAdmissibleGPair G f Ω) : T₁.deg f Ω = T₂.deg f Ω :=
  equivariantDegree_unique_of_recurrence T₁.deg T₂.deg T₂.degFixed f Ω
    (fun oL ↦ by rw [← h]; exact T₁.recurrence f Ω hf oL) (T₂.recurrence f Ω hf)

/-- Vanishing of Burnside coefficients above $(H_0)$ when an admissible $G$-pair $(f, \Omega)$ has
no zeros in $\Omega \cap V^{H_0}$. -/
theorem FixedPointBrouwerTheory.coeff_eq_zero_of_no_fixed_zero
    (sys : FixedPointBrouwerTheory G V) {f : V → V} {Ω : Set V} (hf : IsAdmissibleGPair G f Ω)
    {H₀ : Subgroup G} (hno : ¬ ∃ x ∈ Ω ∩ MulAction.fixedPointsSet H₀ V, f x = 0)
    {a : BurnsideRing G}
    (hrec : ∀ oL : OrbitType G, a.coeff oL =
      (sys.degFixed oL f Ω - ∑ oM ∈ {oM : OrbitType G | oL < oM}.toFinite.toFinset,
        a.coeff oM * (OrbitType.subconjugateCount oL oM : ℤ) * (oM.weylCard : ℤ)) /
      (oL.weylCard : ℤ))
    {oK : OrbitType G} (hle : OrbitType.mk H₀ ≤ oK) : a.coeff oK = 0 := by
  refine BurnsideRing.coeff_eq_zero_of_recurrence_of_forall_ge hrec (fun o hle_o ↦ ?_) hle
  by_contra hdeg_ne
  induction o using OrbitType.ind with
  | h K =>
    rcases OrbitType.mk_le_mk_iff.mp hle_o with ⟨g, hg⟩
    rcases sys.existence (OrbitType.mk K) (MulAut.conj g⁻¹ • K)
        (OrbitType.mk_conj_smul g⁻¹ K) f Ω hf hdeg_ne with ⟨x, ⟨hxΩ, hxfix⟩, hfx⟩
    have hH₀_le : H₀ ≤ MulAut.conj g⁻¹ • K := by
      rw [← Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g),
        ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
      exact hg
    exact hno ⟨x, ⟨hxΩ, MulAction.mem_fixedPointsSet_iff.mpr fun k hk ↦
      MulAction.mem_fixedPointsSet_iff.mp hxfix k (hH₀_le hk)⟩, hfx⟩

private lemma isAdmissibleGPair_of_subset_disjoint_cover {H : Type*} [Group H]
    {W : Type*} [PseudoMetricSpace W] [Zero W] [MulAction H W] {f : W → W} {Ω Ω₁ Ω₂ : Set W}
    (hf : IsAdmissibleGPair H f Ω) (hO₁ : IsOpen Ω₁) (hO₂ : IsOpen Ω₂)
    (hI₁ : PaperLib.MulAction.IsInvariantSet H Ω₁) (hdisj : Disjoint Ω₁ Ω₂) (h₁ : Ω₁ ⊆ Ω)
    (hcov : {x : W | x ∈ Ω ∧ f x = 0} ⊆ Ω₁ ∪ Ω₂) : IsAdmissibleGPair H f Ω₁ := by
  refine ⟨hO₁, hf.isBounded.subset h₁, hI₁, hf.isEquivariant,
    hf.continuousOn.mono (closure_mono h₁), fun x hx hfx ↦ ?_⟩
  by_cases hxΩ : x ∈ Ω
  · rcases hcov ⟨hxΩ, hfx⟩ with hx₁ | hx₂
    · exact hx.2 (hO₁.interior_eq.symm ▸ hx₁)
    · exact Set.disjoint_left.mp (hdisj.closure_left hO₂) hx.1 hx₂
  · exact hf.ne_zero_on_frontier x ⟨closure_mono h₁ hx.1, hf.isOpen.interior_eq.symm ▸ hxΩ⟩ hfx

/-- Given a `FixedPointBrouwerTheory` and a degree map whose marks equal `sys.degFixed` on all
admissible $G$-pairs, the degree map forms an `AdmissibleEquivariantDegreeTheory`. -/
@[expose]
noncomputable def AdmissibleEquivariantDegreeTheory.ofMarkEq (sys : FixedPointBrouwerTheory G V)
    (deg : (V → V) → Set V → BurnsideRing G) (hmark : ∀ oL f Ω,
      IsAdmissibleGPair G f Ω → BurnsideRing.mark oL (deg f Ω) = sys.degFixed oL f Ω) :
    AdmissibleEquivariantDegreeTheory G V where
  deg := deg
  degFixed := sys.degFixed
  existence f Ω H₀ hf hcoeff := by
    by_contra hno
    exact hcoeff (sys.coeff_eq_zero_of_no_fixed_zero hf hno
      (fun oL ↦ by rw [← hmark oL f Ω hf, BurnsideRing.coeff_eq_mark_sub_sum_toFinite]) le_rfl)
  additivity f Ω Ω₁ Ω₂ hf hO₁ hO₂ hI₁ hI₂ hdisj h₁ h₂ hcov :=
    BurnsideRing.mark_injective fun oL ↦ by
      have hf₁ := isAdmissibleGPair_of_subset_disjoint_cover hf hO₁ hO₂ hI₁ hdisj h₁ hcov
      have hf₂ := isAdmissibleGPair_of_subset_disjoint_cover hf hO₂ hO₁ hI₂ hdisj.symm h₂
        (Set.union_comm Ω₁ Ω₂ ▸ hcov)
      rw [map_add, hmark oL f Ω hf, hmark oL f Ω₁ hf₁, hmark oL f Ω₂ hf₂,
        sys.additivity oL f Ω Ω₁ Ω₂ hf hO₁ hO₂ hdisj h₁ h₂ hcov]
  homotopy h Ω hhom t₁ ht₁ t₂ ht₂ :=
    BurnsideRing.mark_injective fun oL ↦ by
      rw [hmark oL _ Ω (hhom.admissible_at ht₁), hmark oL _ Ω (hhom.admissible_at ht₂),
        sys.homotopy oL h Ω hhom t₁ ht₁ t₂ ht₂]
  normalization_of_mem hadm h0 :=
    BurnsideRing.mark_injective fun oL ↦ by
      rw [hmark oL id _ hadm, sys.normalization_of_mem oL hadm h0, BurnsideRing.mark_one]
  normalization_of_notMem hadm h0 :=
    BurnsideRing.mark_injective fun oL ↦ by
      rw [hmark oL id _ hadm, sys.normalization_of_notMem oL hadm h0, map_zero]
  recurrence f Ω hf oL := by
    rw [← hmark oL f Ω hf, BurnsideRing.coeff_eq_mark_sub_sum_toFinite]

/-- Degree field of `AdmissibleEquivariantDegreeTheory.ofMarkEq sys deg hmark`. -/
@[simp] theorem AdmissibleEquivariantDegreeTheory.ofMarkEq_deg (sys : FixedPointBrouwerTheory G V)
    (deg : (V → V) → Set V → BurnsideRing G) (hmark) (f : V → V) (Ω : Set V) :
    (AdmissibleEquivariantDegreeTheory.ofMarkEq sys deg hmark).deg f Ω = deg f Ω := rfl

/-- Fixed-point degree field of `AdmissibleEquivariantDegreeTheory.ofMarkEq sys deg hmark`. -/
@[simp]
theorem AdmissibleEquivariantDegreeTheory.ofMarkEq_degFixed (sys : FixedPointBrouwerTheory G V)
    (deg : (V → V) → Set V → BurnsideRing G) (hmark) (oL : OrbitType G) (f : V → V) (Ω : Set V) :
    (AdmissibleEquivariantDegreeTheory.ofMarkEq sys deg hmark).degFixed oL f Ω =
      sys.degFixed oL f Ω := rfl

/-- Canonical construction of an `AdmissibleEquivariantDegreeTheory` from a
`FixedPointBrouwerTheory` satisfying `BurnsideRing.IsMarkFunction` on admissible $G$-pairs. -/
@[expose]
noncomputable def AdmissibleEquivariantDegreeTheory.ofFixedPointBrouwerTheory
    (sys : FixedPointBrouwerTheory G V)
    (hdiv : ∀ (f : V → V) (Ω : Set V),
      IsAdmissibleGPair G f Ω → BurnsideRing.IsMarkFunction (fun oL ↦ sys.degFixed oL f Ω)) :
    AdmissibleEquivariantDegreeTheory G V :=
  AdmissibleEquivariantDegreeTheory.ofMarkEq sys
    (fun f Ω ↦ BurnsideRing.ofMarks (fun oL ↦ sys.degFixed oL f Ω))
    (fun oL f Ω hf ↦ BurnsideRing.mark_ofMarks (hm := hdiv f Ω hf) oL)

/-- Degree field of `AdmissibleEquivariantDegreeTheory.ofFixedPointBrouwerTheory sys hdiv`. -/
@[simp] theorem AdmissibleEquivariantDegreeTheory.ofFixedPointBrouwerTheory_deg
    (sys : FixedPointBrouwerTheory G V)
    (hdiv : ∀ (f : V → V) (Ω : Set V),
      IsAdmissibleGPair G f Ω → BurnsideRing.IsMarkFunction (fun oL ↦ sys.degFixed oL f Ω))
    (f : V → V) (Ω : Set V) :
    (AdmissibleEquivariantDegreeTheory.ofFixedPointBrouwerTheory sys hdiv).deg f Ω =
      BurnsideRing.ofMarks (fun oL ↦ sys.degFixed oL f Ω) := rfl

/-- Fixed-point degree field of `AdmissibleEquivariantDegreeTheory.ofFixedPointBrouwerTheory`. -/
@[simp] theorem AdmissibleEquivariantDegreeTheory.ofFixedPointBrouwerTheory_degFixed
    (sys : FixedPointBrouwerTheory G V) (hdiv) (oL : OrbitType G) (f : V → V) (Ω : Set V) :
    (AdmissibleEquivariantDegreeTheory.ofFixedPointBrouwerTheory sys hdiv).degFixed oL f Ω =
      sys.degFixed oL f Ω := rfl

end AdmissibleEquivariantDegreeAxioms

section ClassicalBrouwerFixedPointTheory

open scoped Pointwise

variable (G V : Type*) [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

/-- Genuine `FixedPointBrouwerTheory` on $V$ built from `BrouwerDegreeTheory` on $V^H$. -/
@[expose]
noncomputable def brouwerFixedPointBrouwerTheory
    [∀ H : Subgroup G, BrouwerDegreeTheory (fixedSubmodule ℝ H V)] :
    FixedPointBrouwerTheory G V where
  degFixed oL f Ω :=
    @dite ℤ (MulAction.IsEquivariant G f) (Classical.propDecidable _)
      (fun hf ↦ brouwerDegreeZero (hf.restrictFixedSubmodule oL.out)
        (fixedSubmoduleDomain oL.out Ω))
      (fun _ ↦ 0)
  existence oL L hL f Ω hf hne := by
    classical
    simp only [hf.isEquivariant, ↓reduceDIte] at hne
    rcases exists_zero_mem_fixedPointsSet_of_brouwerDegreeZero_ne_zero oL.out hf hne with
      ⟨x, ⟨hxΩ, hxK⟩, hfx⟩
    have hLK : OrbitType.mk L = OrbitType.mk oL.out := hL.trans (OrbitType.mk_out oL).symm
    rcases OrbitType.mk_le_mk_iff.mp hLK.le with ⟨g, hg⟩
    refine ⟨g⁻¹ • x, ⟨PaperLib.MulAction.isInvariantSet_iff.mp hf.isInvariant g⁻¹ hxΩ, ?_⟩, ?_⟩
    · rw [MulAction.mem_fixedPointsSet_iff] at hxK ⊢
      intro l hl
      calc l • g⁻¹ • x = g⁻¹ • (g * l * g⁻¹) • x := by simp [mul_smul]
        _ = g⁻¹ • x := by rw [hxK (g * l * g⁻¹) (hg ⟨l, hl, rfl⟩)]
    · rw [MulAction.isEquivariant_iff.mp hf.isEquivariant g⁻¹ x, hfx, smul_zero]
  additivity oL f Ω Ω₁ Ω₂ hf hO₁ hO₂ hdisj h₁ h₂ hcov := by
    classical
    simp only [hf.isEquivariant, ↓reduceDIte]
    exact brouwerDegreeZero_restrictFixedSubmodule_add_of_disjoint oL.out hf hO₁ hO₂ hdisj h₁ h₂
      hcov
  homotopy oL h Ω hhom t₁ ht₁ t₂ ht₂ := by
    classical
    let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
    have hcm : ∀ t : ℝ, clamp t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
      ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
    have hce : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → clamp t = t := fun ht ↦
      (max_eq_right (le_min zero_le_one ht.1)).trans (min_eq_right ht.2)
    let h' : ℝ → V → V := fun t ↦ h (clamp t)
    have heq' : ∀ t : ℝ, MulAction.IsEquivariant G (h' t) := fun t ↦
      (hhom.admissible_at (hcm t)).isEquivariant
    have hhom' : IsAdmissibleGHomotopy G h' Ω :=
      ⟨fun t ht ↦ by dsimp [h']; rw [hce ht]; exact hhom.admissible_at ht,
       hhom.continuousOn_uncurry.comp
        ((continuous_const.max (continuous_const.min continuous_fst)).continuousOn.prodMk
          continuousOn_snd) fun ⟨t, _⟩ ⟨_, hx⟩ ↦ ⟨hcm t, hx⟩⟩
    have hc : ∀ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1), (heq' t).restrictFixedSubmodule oL.out =
        (hhom.admissible_at ht).isEquivariant.restrictFixedSubmodule oL.out := fun ht ↦ by
      ext x; simp [h', hce ht]
    simp only [(hhom.admissible_at ht₁).isEquivariant,
      (hhom.admissible_at ht₂).isEquivariant, ↓reduceDIte, ← hc ht₁, ← hc ht₂,
      brouwerDegreeZero_restrictFixedSubmodule_homotopy_invariant oL.out hhom' heq' ht₁,
      brouwerDegreeZero_restrictFixedSubmodule_homotopy_invariant oL.out hhom' heq' ht₂]
  normalization_of_mem oL hadm h0 := by
    classical
    simp only [hadm.isEquivariant, ↓reduceDIte]
    exact brouwerDegreeZero_restrictFixedSubmodule_id oL.out hadm.isOpen hadm.isBounded h0
  normalization_of_notMem oL hadm h0 := by
    classical
    simp only [hadm.isEquivariant, ↓reduceDIte]
    by_contra hne
    rcases exists_zero_mem_fixedPointsSet_of_brouwerDegreeZero_ne_zero oL.out hadm hne with
      ⟨x, ⟨hxΩ, _⟩, hfx⟩
    exact h0 (hfx ▸ hxΩ)

/-- Definitional equation for `brouwerFixedPointBrouwerTheory.degFixed`. -/
theorem brouwerFixedPointBrouwerTheory_degFixed_def
    [∀ H : Subgroup G, BrouwerDegreeTheory (fixedSubmodule ℝ H V)] (oL : OrbitType G) (f : V → V)
    (Ω : Set V) : (brouwerFixedPointBrouwerTheory G V).degFixed oL f Ω =
      @dite ℤ (MulAction.IsEquivariant G f) (Classical.propDecidable _)
        (fun hf ↦ brouwerDegreeZero (hf.restrictFixedSubmodule oL.out)
          (fixedSubmoduleDomain oL.out Ω)) (fun _ ↦ 0) := rfl

/-- Continuous linear equivalence $V \simeq_L V^{\{1\}}$ when $H = \bot$. -/
@[expose]
def fixedSubmoduleOfEqBotEquiv {H : Subgroup G} (hH : H = ⊥) : V ≃L[ℝ] fixedSubmodule ℝ H V :=
  LinearIsometryEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ ⟨x, mem_fixedSubmodule_iff.mpr fun g hg ↦ by
        subst hH; rw [Subgroup.mem_bot.mp hg, one_smul]⟩
      invFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl, norm_map' := fun _ ↦ rfl }

/-- Underlying vector coercion of `Dynamics.fixedSubmoduleOfEqBotEquiv`. -/
@[simp, grind =] theorem coe_fixedSubmoduleOfEqBotEquiv_apply {H : Subgroup G} (hH : H = ⊥)
    (x : V) : (fixedSubmoduleOfEqBotEquiv G V hH x : V) = x := rfl

/-- Inverse application of `Dynamics.fixedSubmoduleOfEqBotEquiv`. -/
@[simp, grind =] theorem fixedSubmoduleOfEqBotEquiv_symm_apply {H : Subgroup G} (hH : H = ⊥)
    (x : fixedSubmodule ℝ H V) : (fixedSubmoduleOfEqBotEquiv G V hH).symm x = (x : V) := rfl

variable {G V}

/-- On $G$-equivariant $f$, `brouwerFixedPointBrouwerTheory.degFixed` equals `brouwerDegreeZero`. -/
theorem brouwerFixedPointBrouwerTheory_degFixed_of_isEquivariant
    [∀ H : Subgroup G, BrouwerDegreeTheory (fixedSubmodule ℝ H V)] {oL : OrbitType G} {f : V → V}
    {Ω : Set V} (hf : MulAction.IsEquivariant G f) :
    (brouwerFixedPointBrouwerTheory G V).degFixed oL f Ω =
      brouwerDegreeZero (hf.restrictFixedSubmodule oL.out) (fixedSubmoduleDomain oL.out Ω) := by
  classical simp only [brouwerFixedPointBrouwerTheory_degFixed_def, hf, ↓reduceDIte]

end ClassicalBrouwerFixedPointTheory

section UnitsIntRealBrouwerEquivariantDegree

open scoped Pointwise

private lemma not_top_le_bot_orbitType_units_int : ¬ ((⊤ : OrbitType ℤˣ) ≤ ⊥) := fun hle ↦ by
  rcases OrbitType.mk_le_mk_iff.mp hle with ⟨g, hg⟩
  have hm : (MulAut.conj g) (-1 : ℤˣ) ∈ (⊥ : Subgroup ℤˣ) :=
    hg ⟨-1, Subgroup.mem_top (-1), rfl⟩
  exact absurd ((MulEquiv.injective (MulAut.conj g))
    ((Subgroup.mem_bot.mp hm).trans (map_one _).symm)) (by decide)

/-- Canonical `BrouwerDegreeTheory` on a subsingleton normed space $E$. -/
@[expose, instance_reducible]
noncomputable def subsingletonBrouwerDegreeTheory (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] : BrouwerDegreeTheory E where
  deg _ Ω y := @ite ℤ (y ∈ Ω) (Classical.propDecidable _) 1 0
  congr_closure _ := rfl
  mem_image_of_deg_ne_zero _ _ _ _ hne := by
    classical split_ifs at hne with hy; exacts [⟨_, hy, Subsingleton.elim _ _⟩, (hne rfl).elim]
  deg_id _ _ hy := by classical simp [hy]
  deg_add_of_disjoint {_ U U₁ U₂ p} _ _ _ _ _ hdisj h₁ h₂ hnot := by
    classical
    by_cases hp : p ∈ U
    · by_cases hp₁ : p ∈ U₁
      · simp [hp, hp₁, Set.disjoint_left.mp hdisj hp₁]
      · by_cases hp₂ : p ∈ U₂
        · simp [hp, hp₁, hp₂]
        · exact False.elim (hnot ⟨p, ⟨subset_closure hp, fun hu ↦ hu.elim hp₁ hp₂⟩,
            Subsingleton.elim _ _⟩)
    · have hn₁ : p ∉ U₁ := fun h ↦ hp (h₁ h); have hn₂ : p ∉ U₂ := fun h ↦ hp (h₂ h)
      simp [hp, hn₁, hn₂]
  deg_homotopy_invariant {_ _ y} _ _ _ _ _ t _ := by
    classical simp [Subsingleton.elim (y t) (y 0)]

/-- Definitional equation for `subsingletonBrouwerDegreeTheory.deg`. -/
theorem subsingletonBrouwerDegreeTheory_deg (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] (f : E → E) (Ω : Set E) (y : E) :
    (subsingletonBrouwerDegreeTheory E).deg f Ω y =
      @ite ℤ (y ∈ Ω) (Classical.propDecidable _) 1 0 := rfl

/-- Any nontrivial subgroup $H \le \mathbb{Z}^\times$ has subsingleton fixed submodule
$\mathbb{R}^H = \{0\}$. -/
lemma subsingleton_fixedSubmodule_units_int_real_of_ne_bot {H : Subgroup ℤˣ}
    (hH : H ≠ ⊥) : Subsingleton (fixedSubmodule ℝ H ℝ) := by
  have htop : H = ⊤ := (subgroup_units_int_eq_bot_or_top H).resolve_left hH
  subst htop
  exact ⟨fun x y ↦ Subtype.ext
    ((fixedPointsSet_top_units_int_real (coe_fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ ▸ x.2)).trans
      (fixedPointsSet_top_units_int_real (coe_fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ ▸ y.2)).symm)⟩

/-- Family of `BrouwerDegreeTheory` structures on $\mathbb{R}^H$ for all subgroups
$H \le \mathbb{Z}^\times$. -/
@[instance_reducible] noncomputable def instBrouwerDegreeTheoryFixedSubmoduleUnitsIntReal
    (H : Subgroup ℤˣ) : BrouwerDegreeTheory (fixedSubmodule ℝ H ℝ) :=
  @dite (BrouwerDegreeTheory (fixedSubmodule ℝ H ℝ)) (H = ⊥) (Classical.propDecidable _)
    (fun hH ↦ PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv
      (fixedSubmoduleOfEqBotEquiv ℤˣ ℝ hH))
    (fun hH ↦ @subsingletonBrouwerDegreeTheory (fixedSubmodule ℝ H ℝ) _ _
      (subsingleton_fixedSubmodule_units_int_real_of_ne_bot hH))

/-- Evenness of the 1D Brouwer degree away from the origin: for any admissible
$\mathbb{Z}^\times$-pair $(f, \Omega)$ on $\mathbb{R}$ with $0 \notin \Omega$,
`(2 : ℤ) ∣ brouwerDegreeZero f Ω`. -/
theorem dvd_brouwerDegreeZero_of_notMem {f : ℝ → ℝ} {Ω : Set ℝ} (hf : IsAdmissibleGPair ℤˣ f Ω)
    (h0 : (0 : ℝ) ∉ Ω) : (2 : ℤ) ∣ brouwerDegreeZero f Ω := by
  let Ωp : Set ℝ := Ω ∩ Set.Ioi 0
  let Ωm : Set ℝ := Ω ∩ Set.Iio 0
  have hOp : IsOpen Ωp := hf.isOpen.inter isOpen_Ioi
  have hOm : IsOpen Ωm := hf.isOpen.inter isOpen_Iio
  have hdisj : Disjoint Ωp Ωm := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ lt_asymm hx₁.2 hx₂.2
  have hadd := brouwerDegreeZero_add_of_disjoint hf.isOpen hf.isBounded hf.continuousOn hOp hOm
    hdisj Set.inter_subset_left Set.inter_subset_left fun ⟨x, ⟨hxcl, hxn⟩, hfx⟩ ↦ by
      by_cases hxΩ : x ∈ Ω
      · rcases lt_or_gt_of_ne (fun h : x = 0 ↦ h0 (h ▸ hxΩ)) with hlt | hgt
        · exact hxn (Or.inr ⟨hxΩ, hlt⟩)
        · exact hxn (Or.inl ⟨hxΩ, hgt⟩)
      · exact hf.ne_zero_on_frontier x ⟨hxcl, hf.isOpen.interior_eq.symm ▸ hxΩ⟩ hfx
  have hfrp : (0 : ℝ) ∉ f '' frontier Ωp := fun ⟨x, hx, hfx⟩ ↦ by
    have hge : 0 ≤ x :=
      closure_minimal (Set.inter_subset_right.trans Set.Ioi_subset_Ici_self) isClosed_Ici hx.1
    have hxnot : x ∉ Ω := fun hxΩ ↦ hx.2 (hOp.interior_eq.symm ▸
      ⟨hxΩ, lt_of_le_of_ne hge fun heq ↦ h0 (heq.symm ▸ hxΩ)⟩)
    exact hf.ne_zero_on_frontier x
      ⟨closure_mono Set.inter_subset_left hx.1, hf.isOpen.interior_eq.symm ▸ hxnot⟩ hfx
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.neg ℝ
  have heq1 := @brouwerDegree_eq_brouwerDegree1D
    (PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv e)
    f Ωp 0 hOp (hf.isBounded.subset Set.inter_subset_left)
    (hf.continuousOn.mono (closure_mono Set.inter_subset_left)) hfrp
  rw [@brouwerDegree_def ℝ _ _ (PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv e),
    PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv_deg,
    ← brouwerDegree_real_eq_brouwerDegree1D]
    at heq1
  have hfun : (e.symm ∘ f ∘ e) = f := by
    ext x
    have hfu := MulAction.isEquivariant_iff.mp hf.isEquivariant (-1 : ℤˣ) x
    simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at hfu
    simp [e, Function.comp_apply, hfu]
  have hpre : e ⁻¹' Ωp = Ωm := by
    ext x; constructor <;> intro ⟨hx₁, hx₂⟩
    · exact ⟨by simpa [e, Units.smul_def] using
        PaperLib.MulAction.isInvariantSet_iff.mp hf.isInvariant (-1 : ℤˣ) hx₁,
        by simpa [e] using hx₂⟩
    · exact ⟨by simpa [e, Units.smul_def] using
        PaperLib.MulAction.isInvariantSet_iff.mp hf.isInvariant (-1 : ℤˣ) hx₁,
        by simpa [e] using hx₂⟩
  have hdeg_eq : brouwerDegreeZero f Ωm = brouwerDegreeZero f Ωp := by
    rw [brouwerDegreeZero_def, brouwerDegreeZero_def]; simpa [hfun, hpre, map_zero] using heq1
  exact ⟨brouwerDegreeZero f Ωp, by linarith⟩

/-- Radial interpolation between `id` on `[-r/2, r/2]` and `f` outside `[-r, r]`. -/
@[expose]
noncomputable def radialIdentityBump (f : ℝ → ℝ) (r x : ℝ) : ℝ :=
  (1 - max 0 (min 1 ((2 * |x| - r) / r))) * x + max 0 (min 1 ((2 * |x| - r) / r)) * f x

/-- Definitional equality for `Dynamics.radialIdentityBump`. -/
theorem radialIdentityBump_def (f : ℝ → ℝ) (r : ℝ) :
    radialIdentityBump f r = fun x ↦
      (1 - max 0 (min 1 ((2 * |x| - r) / r))) * x + max 0 (min 1 ((2 * |x| - r) / r)) * f x := rfl

/-- Evaluation formula for `Dynamics.radialIdentityBump`. -/
@[simp, grind =] theorem radialIdentityBump_apply (f : ℝ → ℝ) (r x : ℝ) :
    radialIdentityBump f r x = (1 - max 0 (min 1 ((2 * |x| - r) / r))) * x +
      max 0 (min 1 ((2 * |x| - r) / r)) * f x := rfl

/-- For `0 < r` and `|x| ≤ r / 2`, `radialIdentityBump f r x` equals `x`. -/
lemma radialIdentityBump_of_abs_le {f : ℝ → ℝ} {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ r / 2) :
    radialIdentityBump f r x = x := by
  have hle0 : (2 * |x| - r) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
  simp [radialIdentityBump_apply, max_eq_left (le_trans (min_le_right _ _) hle0)]

/-- Continuity of `Dynamics.radialIdentityBump f r` on any subset `s` where `f` is continuous. -/
lemma continuousOn_radialIdentityBump {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) (r : ℝ) :
    ContinuousOn (radialIdentityBump f r) s := by
  rw [radialIdentityBump_def]
  have hθ : Continuous (fun x : ℝ ↦ max 0 (min 1 ((2 * |x| - r) / r))) :=
    continuous_const.max (continuous_const.min
      (((continuous_const.mul continuous_abs).sub continuous_const).div_const r))
  exact (((continuous_const.sub hθ).mul continuous_id).continuousOn).add (hθ.continuousOn.mul hf)

private lemma setEqOn_frontier_radialIdentityBump {f : ℝ → ℝ} {Ω : Set ℝ} {r : ℝ} (hO : IsOpen Ω)
    (hr : 0 < r) (hcb : Metric.closedBall (0 : ℝ) r ⊆ Ω) :
    Set.EqOn f (radialIdentityBump f r) (frontier Ω) := fun x hx ↦ by
  have hgt : r < |x| := not_le.mp fun h ↦ hx.2 (hO.interior_eq.symm ▸
    hcb (by simpa [Metric.mem_closedBall, Real.dist_eq] using h))
  have h1 : (1 : ℝ) ≤ (2 * |x| - r) / r := (le_div_iff₀ hr).mpr (by linarith)
  simp [radialIdentityBump_apply, min_eq_left h1]

private lemma radialIdentityBump_ne_zero_of_mem_closedBall {f : ℝ → ℝ} {r x : ℝ} (hr : 0 < r)
    (hcb₃ : x ∈ Metric.closedBall (0 : ℝ) (r / 3)) (hb₃ : x ∉ Metric.ball (0 : ℝ) (r / 3)) :
    radialIdentityBump f r x ≠ 0 := fun hgx ↦ by
  have hle : |x| ≤ r / 3 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hcb₃
  have hge : r / 3 ≤ |x| := by simpa [Metric.mem_ball, Real.dist_eq, not_lt] using hb₃
  linarith [abs_nonpos_iff.mpr ((radialIdentityBump_of_abs_le hr (by linarith)).symm.trans hgx)]

/-- Excising a small closed ball around `0` after radial identity interpolation produces an
admissible $\mathbb{Z}^\times$-pair away from the origin. -/
theorem isAdmissibleGPair_radialIdentityBump_sdiff {f : ℝ → ℝ} {Ω : Set ℝ} {r : ℝ}
    (hf : IsAdmissibleGPair ℤˣ f Ω) (hr : 0 < r) (hcb : Metric.closedBall (0 : ℝ) r ⊆ Ω) :
    IsAdmissibleGPair ℤˣ (radialIdentityBump f r) (Ω \ Metric.closedBall (0 : ℝ) (r / 3)) := by
  rw [isAdmissibleGPair_iff]
  refine ⟨hf.isOpen.sdiff Metric.isClosed_closedBall, hf.isBounded.subset Set.sdiff_subset,
    PaperLib.MulAction.isInvariantSet_iff.mpr fun u x hx ↦
      ⟨PaperLib.MulAction.isInvariantSet_iff.mp hf.isInvariant u hx.1,
       fun h ↦ hx.2 (by rcases Int.units_eq_one_or u with rfl | rfl <;> simpa using h)⟩,
    MulAction.isEquivariant_iff.mpr fun u x ↦ ?_,
    continuousOn_radialIdentityBump (hf.continuousOn.mono (closure_mono Set.sdiff_subset)) r,
    fun x hx hgx ↦ ?_⟩
  · rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · have hfu := MulAction.isEquivariant_iff.mp hf.isEquivariant (-1 : ℤˣ) x
      simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at hfu ⊢
      simp only [radialIdentityBump_apply, abs_neg, hfu]; ring
  · have hO₂ : IsOpen (Ω \ Metric.closedBall (0 : ℝ) (r / 3)) :=
      hf.isOpen.sdiff Metric.isClosed_closedBall
    have hdisj : Disjoint (Metric.ball (0 : ℝ) (r / 3)) (Ω \ Metric.closedBall (0 : ℝ) (r / 3)) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 (Metric.ball_subset_closedBall hx₁)
    by_cases hxΩ : x ∈ Ω
    · by_cases hcb₃ : x ∈ Metric.closedBall (0 : ℝ) (r / 3)
      · exact radialIdentityBump_ne_zero_of_mem_closedBall hr hcb₃
          (fun hb ↦ Set.disjoint_left.mp (hdisj.closure_right Metric.isOpen_ball) hb hx.1) hgx
      · exact hx.2 (hO₂.interior_eq.symm ▸ ⟨hxΩ, hcb₃⟩)
    · have hfr : x ∈ frontier Ω :=
        ⟨closure_mono Set.sdiff_subset hx.1, hf.isOpen.interior_eq.symm ▸ hxΩ⟩
      exact hf.ne_zero_on_frontier x hfr
        ((setEqOn_frontier_radialIdentityBump hf.isOpen hr hcb hfr).trans hgx)

/-- Oddness of the 1D Brouwer degree at the origin: for any admissible $\mathbb{Z}^\times$-pair
$(f, \Omega)$ on $\mathbb{R}$ with $0 \in \Omega$, `(2 : ℤ) ∣ (brouwerDegreeZero f Ω - 1)`. -/
theorem odd_brouwerDegreeZero_of_mem {f : ℝ → ℝ} {Ω : Set ℝ}
    (hf : IsAdmissibleGPair ℤˣ f Ω) (h0 : (0 : ℝ) ∈ Ω) :
    (2 : ℤ) ∣ (brouwerDegreeZero f Ω - 1) := by
  rcases Metric.isOpen_iff.mp hf.isOpen 0 h0 with ⟨ε, hε, hball⟩
  have hr : 0 < ε / 2 := half_pos hε
  have hcb : Metric.closedBall (0 : ℝ) (ε / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  let g : ℝ → ℝ := radialIdentityBump f (ε / 2)
  have hg_cont : ContinuousOn g (closure Ω) := continuousOn_radialIdentityBump hf.continuousOn _
  have hfg_fr := setEqOn_frontier_radialIdentityBump (f := f) hf.isOpen hr hcb
  have hdeg_fg := brouwerDegreeZero_eq_of_eq_on_frontier hf.isOpen hf.isBounded hf.continuousOn
    hg_cont hf.notMem_image_frontier hfg_fr
  let Ω₁ : Set ℝ := Metric.ball (0 : ℝ) ((ε / 2) / 3)
  let Ω₂ : Set ℝ := Ω \ Metric.closedBall (0 : ℝ) ((ε / 2) / 3)
  have hdisj : Disjoint Ω₁ Ω₂ := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hx₂.2 (Metric.ball_subset_closedBall hx₁)
  have hadd := brouwerDegreeZero_add_of_disjoint hf.isOpen hf.isBounded hg_cont
    Metric.isOpen_ball (hf.isOpen.sdiff Metric.isClosed_closedBall) hdisj
    ((Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans hcb) Set.sdiff_subset
    fun ⟨x, ⟨hxcl, hxn⟩, hgx⟩ ↦ by
      by_cases hxΩ : x ∈ Ω
      · by_cases hcb₃ : x ∈ Metric.closedBall (0 : ℝ) ((ε / 2) / 3)
        · exact radialIdentityBump_ne_zero_of_mem_closedBall hr hcb₃
            (fun hb ↦ hxn (Or.inl hb)) hgx
        · exact hxn (Or.inr ⟨hxΩ, hcb₃⟩)
      · exact hf.ne_zero_on_frontier x ⟨hxcl, hf.isOpen.interior_eq.symm ▸ hxΩ⟩
          ((hfg_fr ⟨hxcl, hf.isOpen.interior_eq.symm ▸ hxΩ⟩).trans hgx)
  have hdeg₁ : brouwerDegreeZero g Ω₁ = 1 := by
    have hcl₁ : closure Ω₁ ⊆ Metric.closedBall (0 : ℝ) ((ε / 2) / 2) :=
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_closedBall (by linarith))
    rw [brouwerDegreeZero_congr_closure (f := g) (g := id) fun x hx ↦
      radialIdentityBump_of_abs_le hr
        (by simpa [Metric.mem_closedBall, Real.dist_eq] using hcl₁ hx)]
    exact brouwerDegreeZero_id Metric.isOpen_ball Metric.isBounded_ball
      (Metric.mem_ball_self (by positivity))
  rcases dvd_brouwerDegreeZero_of_notMem (isAdmissibleGPair_radialIdentityBump_sdiff hf hr hcb)
    (fun h ↦ h.2 (Metric.mem_closedBall_self (by positivity))) with ⟨k, hk⟩
  exact ⟨k, by linarith⟩

/-- One-dimensional Borsuk parity theorem: for any admissible $\mathbb{Z}^\times$-pair $(f, \Omega)$
on $\mathbb{R}$, $\mathrm{deg}(f, \Omega, 0) \equiv \mathbf{1}_{0 \in \Omega} \pmod 2$. -/
theorem dvd_brouwerDegreeZero_sub_ite_units_int {f : ℝ → ℝ} {Ω : Set ℝ}
    (hf : IsAdmissibleGPair ℤˣ f Ω) :
    (2 : ℤ) ∣ (brouwerDegreeZero f Ω - @ite ℤ ((0 : ℝ) ∈ Ω) (Classical.propDecidable _) 1 0) := by
  classical split_ifs with h0
  · exact odd_brouwerDegreeZero_of_mem hf h0
  · simpa using dvd_brouwerDegreeZero_of_notMem hf h0

/-- Explicit Burnside element in $A(\mathbb{Z}^\times)$ matching the fixed-point Brouwer marks of
an admissible $\mathbb{Z}^\times$-pair $(f, \Omega)$ on $\mathbb{R}$. -/
@[expose]
noncomputable def unitsIntRealMarkCandidate (f : ℝ → ℝ) (Ω : Set ℝ) : BurnsideRing ℤˣ :=
  @ite (BurnsideRing ℤˣ) ((0 : ℝ) ∈ Ω) (Classical.propDecidable _) 1 0 +
    ((brouwerDegreeZero f Ω - @ite ℤ ((0 : ℝ) ∈ Ω) (Classical.propDecidable _) 1 0) / 2) •
      BurnsideRing.basis ⊥

/-- Definitional equality for `Dynamics.unitsIntRealMarkCandidate`. -/
theorem unitsIntRealMarkCandidate_def (f : ℝ → ℝ) (Ω : Set ℝ) :
    unitsIntRealMarkCandidate f Ω =
      @ite (BurnsideRing ℤˣ) ((0 : ℝ) ∈ Ω) (Classical.propDecidable _) 1 0 +
        ((brouwerDegreeZero f Ω - @ite ℤ ((0 : ℝ) ∈ Ω) (Classical.propDecidable _) 1 0) / 2) •
          BurnsideRing.basis ⊥ := rfl

attribute [local instance] instBrouwerDegreeTheoryFixedSubmoduleUnitsIntReal

/-- Every Burnside mark of `unitsIntRealMarkCandidate` agrees with the fixed-point Brouwer degree
of `brouwerFixedPointBrouwerTheory` on admissible $\mathbb{Z}^\times$-pairs on $\mathbb{R}$. -/
theorem mark_unitsIntRealMarkCandidate {f : ℝ → ℝ} {Ω : Set ℝ} (hf : IsAdmissibleGPair ℤˣ f Ω)
    (oL : OrbitType ℤˣ) :
    BurnsideRing.mark oL (unitsIntRealMarkCandidate f Ω) =
      (brouwerFixedPointBrouwerTheory ℤˣ ℝ).degFixed oL f Ω := by
  classical
  rcases dvd_brouwerDegreeZero_sub_ite_units_int hf with ⟨k, hk⟩
  have hdiv : (brouwerDegreeZero f Ω -
      @ite ℤ ((0 : ℝ) ∈ Ω) (Classical.propDecidable _) 1 0) / 2 = k := by omega
  have hcard : Nat.card ℤˣ = 2 := by
    have heq : ℤˣ ≃ Bool :=
      { toFun := fun u ↦ u == 1, invFun := fun b ↦ if b then 1 else -1
        left_inv := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        right_inv := fun b ↦ by cases b <;> decide }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [unitsIntRealMarkCandidate_def, hdiv, map_add, map_zsmul, smul_eq_mul,
    brouwerFixedPointBrouwerTheory_degFixed_of_isEquivariant hf.isEquivariant]
  rcases subgroup_units_int_eq_bot_or_top oL.out with hout | hout
  · have hoL : oL = ⊥ := by rw [← OrbitType.mk_out oL, hout]; rfl
    have hinst : instBrouwerDegreeTheoryFixedSubmoduleUnitsIntReal oL.out =
        PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv
          (fixedSubmoduleOfEqBotEquiv ℤˣ ℝ hout) := by
      dsimp only [instBrouwerDegreeTheoryFixedSubmoduleUnitsIntReal]; simp only [hout, ↓reduceDIte]
    conv_lhs => rw [hoL, BurnsideRing.mark_basis, OrbitType.subconjugateCount_self,
      OrbitType.weylCard_bot, hcard]
    conv_rhs => rw [brouwerDegreeZero_def, brouwerDegree_def, hinst,
      PaperLib.Dynamics.BrouwerDegreeTheory.ofContinuousLinearEquiv_deg]
    rw [show (⇑(fixedSubmoduleOfEqBotEquiv ℤˣ ℝ hout).symm ∘
        hf.isEquivariant.restrictFixedSubmodule oL.out ∘
        ⇑(fixedSubmoduleOfEqBotEquiv ℤˣ ℝ hout)) = f from rfl,
      show ⇑(fixedSubmoduleOfEqBotEquiv ℤˣ ℝ hout) ⁻¹' fixedSubmoduleDomain oL.out Ω = Ω from rfl,
      map_zero, ← brouwerDegreeZero_def]
    by_cases h0 : (0 : ℝ) ∈ Ω <;> simp [h0] at hk ⊢ <;> omega
  · have hoL : oL = ⊤ := by rw [← OrbitType.mk_out oL, hout]; rfl
    have hne : oL.out ≠ ⊥ := fun h ↦
      absurd (Subgroup.mem_bot.mp (h ▸ hout ▸ Subgroup.mem_top (-1 : ℤˣ))) (by decide)
    let _ : Subsingleton (fixedSubmodule ℝ oL.out ℝ) :=
      subsingleton_fixedSubmodule_units_int_real_of_ne_bot hne
    have hinst : instBrouwerDegreeTheoryFixedSubmoduleUnitsIntReal oL.out =
        subsingletonBrouwerDegreeTheory (fixedSubmodule ℝ oL.out ℝ) := by
      dsimp only [instBrouwerDegreeTheoryFixedSubmoduleUnitsIntReal]; simp only [hne, ↓reduceDIte]
    conv_lhs => rw [hoL, BurnsideRing.mark_basis,
      OrbitType.subconjugateCount_eq_zero_of_not_le not_top_le_bot_orbitType_units_int]
    conv_rhs => rw [brouwerDegreeZero_def, brouwerDegree_def, hinst,
      subsingletonBrouwerDegreeTheory_deg]
    by_cases h0 : (0 : ℝ) ∈ Ω <;> simp [mem_fixedSubmoduleDomain_iff, h0]

/-- Genuine `BrouwerDegreeTheory`-backed instantiation of `AdmissibleEquivariantDegreeTheory` for
$G = \mathbb{Z}^\times$ acting by reflection on $\mathbb{R}$. -/
@[expose]
noncomputable def unitsIntRealBrouwerEquivariantDegreeTheory :
    AdmissibleEquivariantDegreeTheory ℤˣ ℝ :=
  AdmissibleEquivariantDegreeTheory.ofFixedPointBrouwerTheory
    (brouwerFixedPointBrouwerTheory ℤˣ ℝ) fun f Ω hf ↦ by
      have hfun : (fun o : OrbitType ℤˣ ↦ (brouwerFixedPointBrouwerTheory ℤˣ ℝ).degFixed o f Ω) =
          fun o ↦ BurnsideRing.mark o (unitsIntRealMarkCandidate f Ω) :=
        funext fun o ↦ (mark_unitsIntRealMarkCandidate hf o).symm
      rw [hfun]; exact BurnsideRing.isMarkFunction_mark (unitsIntRealMarkCandidate f Ω)

/-- Evaluation of `unitsIntRealBrouwerEquivariantDegreeTheory.degFixed` agrees with
`brouwerFixedPointBrouwerTheory ℤˣ ℝ`. -/
@[simp] theorem unitsIntRealBrouwerEquivariantDegreeTheory_degFixed (oL : OrbitType ℤˣ) (f : ℝ → ℝ)
    (Ω : Set ℝ) : unitsIntRealBrouwerEquivariantDegreeTheory.degFixed oL f Ω =
      (brouwerFixedPointBrouwerTheory ℤˣ ℝ).degFixed oL f Ω := rfl

/-- On any admissible $\mathbb{Z}^\times$-pair $(f, \Omega)$ on $\mathbb{R}$,
`unitsIntRealBrouwerEquivariantDegreeTheory.deg` equals `unitsIntRealMarkCandidate`. -/
theorem unitsIntRealBrouwerEquivariantDegreeTheory_deg_of_admissible {f : ℝ → ℝ} {Ω : Set ℝ}
    (hf : IsAdmissibleGPair ℤˣ f Ω) :
    unitsIntRealBrouwerEquivariantDegreeTheory.deg f Ω = unitsIntRealMarkCandidate f Ω := by
  have hfun : (fun o : OrbitType ℤˣ ↦ (brouwerFixedPointBrouwerTheory ℤˣ ℝ).degFixed o f Ω) =
      fun o ↦ BurnsideRing.mark o (unitsIntRealMarkCandidate f Ω) :=
    funext fun o ↦ (mark_unitsIntRealMarkCandidate hf o).symm
  rw [unitsIntRealBrouwerEquivariantDegreeTheory,
    AdmissibleEquivariantDegreeTheory.ofFixedPointBrouwerTheory_deg, hfun,
    BurnsideRing.ofMarks_mark]

/-- Reflection $x \mapsto -x$ on $B_1(0) \subseteq \mathbb{R}$ is an admissible
$\mathbb{Z}^\times$-pair. -/
theorem isAdmissibleGPair_neg_ball_units_int :
    IsAdmissibleGPair ℤˣ (fun x : ℝ ↦ -x) (Metric.ball (0 : ℝ) 1) := by
  rw [isAdmissibleGPair_iff]
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball,
    PaperLib.MulAction.isInvariantSet_iff.mpr fun u x hx ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simpa [Units.smul_def] using hx,
    MulAction.isEquivariant_iff.mpr fun u x ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def],
    continuous_neg.continuousOn, fun x hx h0 ↦ ?_⟩
  rw [neg_eq_zero.mp h0] at hx
  exact hx.2 ((Metric.isOpen_ball (x := (0 : ℝ)) (ε := 1)).interior_eq.symm ▸
    Metric.mem_ball_self zero_lt_one)

/-- Evaluating `unitsIntRealBrouwerEquivariantDegreeTheory` on `id` on $B_1(0)$ gives $1$. -/
@[simp] theorem unitsIntRealBrouwerEquivariantDegreeTheory_id_ball :
    unitsIntRealBrouwerEquivariantDegreeTheory.deg id (Metric.ball (0 : ℝ) 1) = 1 :=
  unitsIntRealBrouwerEquivariantDegreeTheory.normalization_of_mem
    (isAdmissibleGPair_id_ball (fun g x ↦ by
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp [Units.smul_def]) zero_lt_one)
    (Metric.mem_ball_self zero_lt_one)

/-- Evaluating `unitsIntRealBrouwerEquivariantDegreeTheory` on $x \mapsto -x$ on $B_1(0)$ yields
$1 - (\{1\}) \in A(\mathbb{Z}^\times)$. -/
theorem unitsIntRealBrouwerEquivariantDegreeTheory_neg_ball :
    unitsIntRealBrouwerEquivariantDegreeTheory.deg (fun x : ℝ ↦ -x) (Metric.ball (0 : ℝ) 1) =
      1 - BurnsideRing.basis ⊥ := by
  have hdeg1D : brouwerDegreeZero (fun x : ℝ ↦ -x) (Metric.ball (0 : ℝ) 1) = -1 := by
    rw [brouwerDegreeZero_def, brouwerDegree_neg_unit_ball]
  classical
  rw [unitsIntRealBrouwerEquivariantDegreeTheory_deg_of_admissible
      isAdmissibleGPair_neg_ball_units_int, unitsIntRealMarkCandidate_def, hdeg1D]
  simp [Metric.mem_ball_self zero_lt_one, sub_eq_add_neg]

/-- The equivariant degree of $x \mapsto -x$ on $B_1(0) \subseteq \mathbb{R}$ is nonzero. -/
theorem unitsIntRealBrouwerEquivariantDegreeTheory_neg_ball_ne_zero :
    unitsIntRealBrouwerEquivariantDegreeTheory.deg (fun x : ℝ ↦ -x) (Metric.ball (0 : ℝ) 1) ≠
      0 := by
  rw [unitsIntRealBrouwerEquivariantDegreeTheory_neg_ball]
  intro h
  have hc := congr_arg (fun a : BurnsideRing ℤˣ ↦ a.coeff ⊥) h
  have hne : (⊤ : OrbitType ℤˣ) ≠ ⊥ := fun heq ↦
    not_top_le_bot_orbitType_units_int (heq ▸ le_rfl)
  simp [BurnsideRing.one_def, BurnsideRing.coeff_basis_of_ne hne,
    BurnsideRing.coeff_basis_self] at hc

/-- Smooth equivariant reflection $x \mapsto -x$ on $B_1(0) \subseteq \mathbb{R}$ fails
`IsNormalIn` at the fixed zero $0$. -/
theorem not_isNormalIn_neg_ball_units_int :
    ¬ IsNormalIn ℤˣ (fun x : ℝ ↦ -x) (Metric.ball (0 : ℝ) 1) := fun h ↦ by
  have h0H : (0 : ℝ) ∈ MulAction.exactIsotropySet (⊤ : Subgroup ℤˣ) ℝ := by
    rw [MulAction.mem_exactIsotropySet_iff]; ext u; simp
  rcases isNormalIn_iff.mp h ⊤ 0 (by simp) h0H (Metric.mem_ball_self zero_lt_one) with ⟨δ, hδ, hw⟩
  have hmem : δ / 2 ∈ (fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro y hy
    have hy0 : y = 0 := fixedPointsSet_top_units_int_real (x := y)
      (coe_fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ ▸ SetLike.mem_coe.mpr hy)
    rw [hy0, inner_zero_left]
  have heq := hw (δ / 2) hmem (by rw [Real.norm_of_nonneg (half_pos hδ).le]; linarith)
  linarith

/-- Symmetric open bounded annulus $\{x \in \mathbb{R} : 1/2 < |x| < 2\}$. -/
@[expose]
def annulusUnitsInt : Set ℝ := {x : ℝ | (1 / 2 : ℝ) < |x| ∧ |x| < 2}

/-- Definitional equality for `Dynamics.annulusUnitsInt`. -/
theorem annulusUnitsInt_def : annulusUnitsInt = {x : ℝ | (1 / 2 : ℝ) < |x| ∧ |x| < 2} := rfl

/-- Membership characterization for `Dynamics.annulusUnitsInt`. -/
@[simp, grind =] theorem mem_annulusUnitsInt_iff {x : ℝ} :
    x ∈ annulusUnitsInt ↔ (1 / 2 : ℝ) < |x| ∧ |x| < 2 := Iff.rfl

/-- Odd cubic polynomial $f(x) = x^3 - x$ with free $\mathbb{Z}^\times$-zeros $\{\pm 1\}$. -/
@[expose]
def cubicAnnulusMap (x : ℝ) : ℝ := x ^ 3 - x

/-- Definitional equality for `Dynamics.cubicAnnulusMap`. -/
theorem cubicAnnulusMap_def : cubicAnnulusMap = fun x ↦ x ^ 3 - x := rfl

/-- Pointwise evaluation of `Dynamics.cubicAnnulusMap`. -/
@[simp, grind =] theorem cubicAnnulusMap_apply (x : ℝ) : cubicAnnulusMap x = x ^ 3 - x := rfl

/-- The odd cubic map `cubicAnnulusMap` on `annulusUnitsInt` forms an admissible
$\mathbb{Z}^\times$-pair on $\mathbb{R}$. -/
theorem isAdmissibleGPair_cubic_annulus_units_int :
    IsAdmissibleGPair ℤˣ cubicAnnulusMap annulusUnitsInt := by
  have hopen : IsOpen annulusUnitsInt :=
    (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
  rw [isAdmissibleGPair_iff]
  refine ⟨hopen, (Metric.isBounded_ball (x := (0 : ℝ)) (r := 2)).subset fun x hx ↦ by
      simpa [Metric.mem_ball, Real.dist_eq] using hx.2,
    PaperLib.MulAction.isInvariantSet_iff.mpr fun u x hx ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simpa [Units.smul_def] using hx,
    MulAction.isEquivariant_iff.mpr fun u x ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp [Units.smul_def]; ring,
    by rw [cubicAnnulusMap_def]; exact ((continuous_pow 3).sub continuous_id).continuousOn,
    fun x hx h0 ↦ ?_⟩
  have hcl : (1 / 2 : ℝ) ≤ |x| ∧ |x| ≤ 2 :=
    closure_minimal (s := annulusUnitsInt) (t := {y : ℝ | (1 / 2 : ℝ) ≤ |y| ∧ |y| ≤ 2})
      (fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩)
      ((isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)) hx.1
  have hfac : x * (x - 1) * (x + 1) = 0 := by rw [cubicAnnulusMap_apply] at h0; linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rcases mul_eq_zero.mp h1 with rfl | h1'
    · norm_num at hcl
    · rw [sub_eq_zero.mp h1'] at hx
      exact hx.2 (hopen.interior_eq.symm ▸ by norm_num [annulusUnitsInt_def])
  · rw [eq_neg_of_add_eq_zero_left h2] at hx
    exact hx.2 (hopen.interior_eq.symm ▸ by norm_num [annulusUnitsInt_def])

/-- `cubicAnnulusMap` is normal in `annulusUnitsInt` for $G = \mathbb{Z}^\times$. -/
theorem isNormalIn_cubic_annulus_units_int : IsNormalIn ℤˣ cubicAnnulusMap annulusUnitsInt := by
  rw [isNormalIn_iff]
  intro H x hx0 hxH hxΩ
  have hne0 : x ≠ 0 := fun h0 ↦ by norm_num [annulusUnitsInt_def, h0] at hxΩ
  have hbot : H = ⊥ := (subgroup_units_int_eq_bot_or_top H).resolve_right fun htop ↦ by
    subst htop; rw [MulAction.mem_exactIsotropySet_iff] at hxH
    have hneg : (-1 : ℤˣ) ∈ MulAction.stabilizer ℤˣ x := hxH.symm ▸ Subgroup.mem_top (-1)
    simp only [MulAction.mem_stabilizer_iff, Units.smul_def, Units.val_neg, Units.val_one,
      neg_smul, one_smul] at hneg
    exact hne0 (by linarith)
  subst hbot; refine ⟨1, zero_lt_one, fun w hw _ ↦ ?_⟩
  rw [fixedSubmodule_bot, Submodule.top_orthogonal_eq_bot] at hw
  rw [(Submodule.mem_bot ℝ).mp hw, add_zero, hx0]

/-- The odd cubic map `cubicAnnulusMap` on `annulusUnitsInt` is a regular normal
$\mathbb{Z}^\times$-equivariant map with active free zeros $\{\pm 1\}$. -/
theorem isRegularNormalMap_cubic_annulus_units_int :
    IsRegularNormalMap ℤˣ cubicAnnulusMap annulusUnitsInt := by
  rw [isRegularNormalMap_iff]
  refine ⟨isAdmissibleGPair_cubic_annulus_units_int,
    by rw [cubicAnnulusMap_def]; exact ((contDiff_id.pow 3).sub contDiff_id).contDiffOn,
    isNormalIn_cubic_annulus_units_int, fun H x hx0 _ hxΩ y hy ↦ ?_⟩
  have hd := ((hasDerivAt_pow 3 x).sub (hasDerivAt_id' x)).hasFDerivAt
  have hfun : cubicAnnulusMap = ((fun z : ℝ ↦ z ^ 3) - fun z : ℝ ↦ z) := rfl
  have hne0 : x ≠ 0 := fun h0 ↦ by norm_num [annulusUnitsInt_def, h0] at hxΩ
  have hfac : (x - 1) * (x + 1) = 0 :=
    mul_left_cancel₀ hne0 (by rw [cubicAnnulusMap_apply] at hx0; linarith)
  refine ⟨(1 / 2 : ℝ) • y, Submodule.smul_mem _ _ hy, ?_⟩
  rw [hfun, hd.fderiv, ContinuousLinearMap.toSpanSingleton_apply]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rw [sub_eq_zero.mp h1]; simp only [smul_eq_mul]; ring
  · rw [eq_neg_of_add_eq_zero_left h2]; simp only [smul_eq_mul]; ring

end UnitsIntRealBrouwerEquivariantDegree

end Dynamics
