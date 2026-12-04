module

public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import PaperLib.Geometry.Group.Acylindrical
public import PaperLib.Geometry.Group.HyperbolicBoundaryAction
public import PaperLib.Geometry.Group.AcylindricalBoundary
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.EMetricSpace.Diam

/-!
# Geometric Action Invariants and Homomorphism Energies on Hyperbolic Spaces

This module defines basepoint-independent elementary/non-elementary classification, approximate
fixed-point sets, $\ell^1$ and $\ell^\infty$ homomorphism energies, and the three fundamental
metric invariants of isometric group actions on Gromov hyperbolic spaces: the injectivity radius,
the acylindricity function and global acylindricity parameter, and the $\nu$-invariant.

## Main declarations

- `MulAction.IsNonElementaryAction`, `MulAction.IsElementaryAction`: basepoint-free classification
  via $\exists o \in X,\; 3 \le |\Lambda \Gamma|_o$, with subgroup monotonicity.
- `MulAction.actionApproxFix`: approximate fixed-point sets
  $\mathrm{Fix}(U, d) = \{x \in X \mid \forall g \in U,\; d(g \cdot x, x) \le d\}$.
- `MulAction.homEnergyL1At`, `MulAction.homEnergyLInfAt`, `MulAction.homEnergyL1`,
  `MulAction.homEnergyLInf`, `MulAction.homEnergyL1Restricted`: pointwise, global, and restricted
  $\ell^1$ and $\ell^\infty$ energies of a homomorphism $\varphi : G \to \Gamma$, with
  $\lambda_\infty(\varphi, U) \le \lambda_1(\varphi, U) \le |U| \lambda_\infty(\varphi, U)$.
- `MulAction.injectivityRadius`, `MulAction.acylindricityParam`, `MulAction.nuInvariant`,
  `MulAction.globalAcylindricityParam`: geometric invariants, Margulis bound, subgroup
  monotonicity, rescaling homogeneity, and concrete witnesses on `Multiplicative ℤ` acting on `ℝ`.

## Axioms

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Set Topology
open scoped ENNReal Pointwise

namespace MulAction

/-! ### Elementary and Non-Elementary Actions -/

section Elementary

variable {Γ X : Type*} [Group Γ] [PseudoMetricSpace X] [MulAction Γ X]
  [Metric.IsGromovHyperbolic X]

variable (Γ X) in
/-- A group action $\Gamma \curvearrowright X$ on a Gromov hyperbolic space is
*non-elementary* if its limit set has cardinality at least $3$ for some basepoint $o \in X$. -/
def IsNonElementaryAction : Prop :=
  ∃ o : X, 3 ≤ (limitSet Γ o).encard

variable (Γ X) in
/-- Definitional unfolding of `MulAction.IsNonElementaryAction`. -/
theorem isNonElementaryAction_def :
    IsNonElementaryAction Γ X = ∃ o : X, 3 ≤ (limitSet Γ o).encard := by rfl

/-- Characterization of `MulAction.IsNonElementaryAction`. -/
theorem isNonElementaryAction_iff :
    IsNonElementaryAction Γ X ↔ ∃ o : X, 3 ≤ (limitSet Γ o).encard := Iff.rfl

variable (Γ X) in
/-- A group action $\Gamma \curvearrowright X$ on a Gromov hyperbolic space is *elementary* if it
is not non-elementary. -/
def IsElementaryAction : Prop :=
  ¬ IsNonElementaryAction Γ X

variable (Γ X) in
/-- Definitional unfolding of `MulAction.IsElementaryAction`. -/
theorem isElementaryAction_def :
    IsElementaryAction Γ X = ¬ IsNonElementaryAction Γ X := by rfl

/-- Characterization of `MulAction.IsElementaryAction`. -/
theorem isElementaryAction_iff :
    IsElementaryAction Γ X ↔ ¬ IsNonElementaryAction Γ X := Iff.rfl

/-- An infinite limit set at some basepoint $o \in X$ implies `MulAction.IsNonElementaryAction`. -/
theorem IsNonElementaryAction.of_isNonelementary {o : X}
    (h : PaperLib.MulAction.IsNonelementary Γ o) :
    IsNonElementaryAction Γ X :=
  ⟨o, by rw [h.infinite_limitSet.encard_eq]; exact le_top⟩

/-- Limit sets are monotone with respect to subgroup inclusion. -/
theorem limitSet_mono_subgroup {H K : Subgroup Γ} (hHK : H ≤ K) (o : X) :
    limitSet H o ⊆ limitSet K o :=
  preimage_mono <| closure_mono <| by
    rintro _ ⟨h, rfl⟩; exact ⟨⟨h.1, hHK h.2⟩, rfl⟩

/-- The limit set of a subgroup $H \le \Gamma$ is contained in the limit set of $\Gamma$. -/
theorem limitSet_subgroup_subset (H : Subgroup Γ) (o : X) :
    limitSet H o ⊆ limitSet Γ o :=
  preimage_mono <| closure_mono <| by
    rintro _ ⟨h, rfl⟩; exact ⟨h.1, rfl⟩

/-- Non-elementarity is monotone with respect to subgroup inclusion. -/
theorem IsNonElementaryAction.mono_subgroup {H K : Subgroup Γ} (hHK : H ≤ K)
    (hH : IsNonElementaryAction H X) : IsNonElementaryAction K X :=
  let ⟨o, ho⟩ := hH; ⟨o, ho.trans (encard_le_encard (limitSet_mono_subgroup hHK o))⟩

/-- If a subgroup $H \le \Gamma$ acts non-elementarily on $X$, then so does $\Gamma$. -/
theorem IsNonElementaryAction.of_subgroup {H : Subgroup Γ}
    (hH : IsNonElementaryAction H X) : IsNonElementaryAction Γ X :=
  let ⟨o, ho⟩ := hH; ⟨o, ho.trans (encard_le_encard (limitSet_subgroup_subset H o))⟩

/-- Elementarity is inherited by subgroups. -/
theorem isElementaryAction_of_le {H K : Subgroup Γ} (hHK : H ≤ K)
    (hK : IsElementaryAction K X) : IsElementaryAction H X :=
  fun hH ↦ hK (hH.mono_subgroup hHK)

/-- If $\Gamma$ acts elementarily on $X$, then every subgroup $H \le \Gamma$ acts elementarily. -/
theorem isElementaryAction_subgroup_of_isElementaryAction (H : Subgroup Γ)
    (hΓ : IsElementaryAction Γ X) : IsElementaryAction H X :=
  fun hH ↦ hΓ hH.of_subgroup

end Elementary

/-! ### Approximate Fixed-Point Sets -/

section ApproxFix

variable {Γ X : Type*} [Group Γ] [PseudoMetricSpace X] [MulAction Γ X]

variable (Γ X) in
/-- The $d$-approximate fixed-point set $\mathrm{Fix}(U, d)$ of a subset $U \subseteq \Gamma$. -/
def actionApproxFix (U : Set Γ) (d : ℝ) : Set X :=
  {x : X | ∀ g ∈ U, dist (g • x) x ≤ d}

variable (Γ X) in
/-- Definitional unfolding of `MulAction.actionApproxFix`. -/
theorem actionApproxFix_def (U : Set Γ) (d : ℝ) :
    actionApproxFix Γ X U d = {x : X | ∀ g ∈ U, dist (g • x) x ≤ d} := by rfl

/-- Membership in `MulAction.actionApproxFix`. -/
@[simp]
theorem mem_actionApproxFix {U : Set Γ} {d : ℝ} {x : X} :
    x ∈ actionApproxFix Γ X U d ↔ ∀ g ∈ U, dist (g • x) x ≤ d := Iff.rfl

/-- `MulAction.actionApproxFix` is monotone in the displacement bound $d$. -/
theorem actionApproxFix_mono_dist (U : Set Γ) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    actionApproxFix Γ X U d₁ ⊆ actionApproxFix Γ X U d₂ :=
  fun _ hx g hg ↦ (hx g hg).trans hd

/-- `MulAction.actionApproxFix` is antitone in the acting subset $U$. -/
theorem actionApproxFix_antitone_set {U₁ U₂ : Set Γ} (hU : U₁ ⊆ U₂) (d : ℝ) :
    actionApproxFix Γ X U₂ d ⊆ actionApproxFix Γ X U₁ d :=
  fun _ hx g hg ↦ hx g (hU hg)

/-- The approximate fixed-point set $\mathrm{Fix}(U, d)$ is closed whenever each $g \in \Gamma$
acts continuously. -/
theorem isClosed_actionApproxFix [ContinuousConstSMul Γ X] (U : Set Γ) (d : ℝ) :
    IsClosed (actionApproxFix Γ X U d) := by
  have heq : actionApproxFix Γ X U d = ⋂ g ∈ U, {x : X | dist (g • x) x ≤ d} := by
    ext x; simp [actionApproxFix]
  rw [heq]
  exact isClosed_biInter fun g _ ↦
    isClosed_le ((continuous_const_smul g).dist continuous_id) continuous_const

end ApproxFix

/-! ### Homomorphism Energies -/

section HomEnergy

variable {G Γ X : Type*} [Group G] [Group Γ] [PseudoMetricSpace X] [MulAction Γ X]

/-- Pointwise $\ell^1$-energy $\sum_{u \in U} d(\varphi(u) \cdot x, x)$ of $\varphi : G \to \Gamma$
at $x \in X$ over $U \subseteq G$. -/
def homEnergyL1At (φ : G →* Γ) (U : Finset G) (x : X) : ℝ :=
  ∑ u ∈ U, dist (φ u • x) x

/-- Definitional unfolding of `MulAction.homEnergyL1At`. -/
theorem homEnergyL1At_def (φ : G →* Γ) (U : Finset G) (x : X) :
    homEnergyL1At φ U x = ∑ u ∈ U, dist (φ u • x) x := by rfl

/-- Nonnegativity of `MulAction.homEnergyL1At`. -/
theorem homEnergyL1At_nonneg (φ : G →* Γ) (U : Finset G) (x : X) :
    0 ≤ homEnergyL1At φ U x :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Pointwise $\ell^\infty$-energy $\max_{u \in U} d(\varphi(u) \cdot x, x)$ (with value $0$ when
$U = \emptyset$). -/
def homEnergyLInfAt (φ : G →* Γ) (U : Finset G) (x : X) : ℝ :=
  if h : U.Nonempty then U.sup' h (fun u ↦ dist (φ u • x) x) else 0

/-- Definitional unfolding of `MulAction.homEnergyLInfAt`. -/
theorem homEnergyLInfAt_def (φ : G →* Γ) (U : Finset G) (x : X) :
    homEnergyLInfAt φ U x =
      if h : U.Nonempty then U.sup' h (fun u ↦ dist (φ u • x) x) else 0 := by rfl

/-- Nonnegativity of `MulAction.homEnergyLInfAt`. -/
theorem homEnergyLInfAt_nonneg (φ : G →* Γ) (U : Finset G) (x : X) :
    0 ≤ homEnergyLInfAt φ U x := by
  rw [homEnergyLInfAt_def]
  split_ifs with h
  · obtain ⟨u, hu⟩ := h
    exact dist_nonneg.trans (Finset.le_sup' (fun u ↦ dist (φ u • x) x) hu)
  · exact le_rfl

/-- Every element $u \in U$ satisfies
$d(\varphi(u) \cdot x, x) \le \lambda_\infty(\varphi, U, x)$. -/
theorem le_homEnergyLInfAt (φ : G →* Γ) {U : Finset G} (x : X) {u : G} (hu : u ∈ U) :
    dist (φ u • x) x ≤ homEnergyLInfAt φ U x := by
  rw [homEnergyLInfAt_def]
  split_ifs with h
  · exact Finset.le_sup' (fun v ↦ dist (φ v • x) x) hu
  · exact absurd ⟨u, hu⟩ h

/-- Upper-bound characterization of `MulAction.homEnergyLInfAt` for $r \ge 0$. -/
theorem homEnergyLInfAt_le_iff (φ : G →* Γ) (U : Finset G) (x : X) {r : ℝ} (hr : 0 ≤ r) :
    homEnergyLInfAt φ U x ≤ r ↔ ∀ u ∈ U, dist (φ u • x) x ≤ r := by
  rw [homEnergyLInfAt_def]
  split_ifs with h
  · exact Finset.sup'_le_iff h (fun u ↦ dist (φ u • x) x)
  · simp only [hr, true_iff]; exact fun u hu ↦ absurd ⟨u, hu⟩ h

/-- Pointwise comparison $\lambda_\infty(\varphi, U, x) \le \lambda_1(\varphi, U, x)$. -/
theorem homEnergyLInfAt_le_homEnergyL1At (φ : G →* Γ) (U : Finset G) (x : X) :
    homEnergyLInfAt φ U x ≤ homEnergyL1At φ U x :=
  (homEnergyLInfAt_le_iff φ U x (homEnergyL1At_nonneg φ U x)).mpr fun _ hu ↦
    Finset.single_le_sum (f := fun v ↦ dist (φ v • x) x) (fun _ _ ↦ dist_nonneg) hu

/-- Pointwise comparison $\lambda_1(\varphi, U, x) \le |U| \lambda_\infty(\varphi, U, x)$. -/
theorem homEnergyL1At_le_card_mul_homEnergyLInfAt (φ : G →* Γ) (U : Finset G) (x : X) :
    homEnergyL1At φ U x ≤ (U.card : ℝ) * homEnergyLInfAt φ U x := by
  calc homEnergyL1At φ U x = ∑ u ∈ U, dist (φ u • x) x := homEnergyL1At_def φ U x
    _ ≤ ∑ _u ∈ U, homEnergyLInfAt φ U x := Finset.sum_le_sum fun _ hu ↦ le_homEnergyLInfAt φ x hu
    _ = (U.card : ℝ) * homEnergyLInfAt φ U x := by rw [Finset.sum_const, nsmul_eq_mul]

variable (X) in
/-- Global $\ell^1$-energy
$\lambda_1(\varphi, U) = \inf_{x \in X} \sum_{u \in U} d(\varphi(u) \cdot x, x)$. -/
noncomputable def homEnergyL1 (φ : G →* Γ) (U : Finset G) : ℝ :=
  sInf (range fun x : X ↦ homEnergyL1At φ U x)

variable (X) in
/-- Definitional unfolding of `MulAction.homEnergyL1`. -/
theorem homEnergyL1_def (φ : G →* Γ) (U : Finset G) :
    homEnergyL1 X φ U = sInf (range fun x : X ↦ homEnergyL1At φ U x) := by rfl

/-- Nonnegativity of `MulAction.homEnergyL1`. -/
theorem homEnergyL1_nonneg (φ : G →* Γ) (U : Finset G) : 0 ≤ homEnergyL1 X φ U := by
  rw [homEnergyL1_def]; exact Real.sInf_nonneg fun _ ⟨x, hx⟩ ↦ hx ▸ homEnergyL1At_nonneg φ U x

/-- Upper bound $\lambda_1(\varphi, U) \le \lambda_1(\varphi, U, x)$ for any $x \in X$. -/
theorem homEnergyL1_le_at (φ : G →* Γ) (U : Finset G) (x : X) :
    homEnergyL1 X φ U ≤ homEnergyL1At φ U x :=
  csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact homEnergyL1At_nonneg φ U y⟩ ⟨x, rfl⟩

variable (X) in
/-- Global $\ell^\infty$-energy
$\lambda_\infty(\varphi, U) = \inf_{x \in X} \max_{u \in U} d(\varphi(u) \cdot x, x)$. -/
noncomputable def homEnergyLInf (φ : G →* Γ) (U : Finset G) : ℝ :=
  sInf (range fun x : X ↦ homEnergyLInfAt φ U x)

variable (X) in
/-- Definitional unfolding of `MulAction.homEnergyLInf`. -/
theorem homEnergyLInf_def (φ : G →* Γ) (U : Finset G) :
    homEnergyLInf X φ U = sInf (range fun x : X ↦ homEnergyLInfAt φ U x) := by rfl

/-- Nonnegativity of `MulAction.homEnergyLInf`. -/
theorem homEnergyLInf_nonneg (φ : G →* Γ) (U : Finset G) : 0 ≤ homEnergyLInf X φ U := by
  rw [homEnergyLInf_def]; exact Real.sInf_nonneg fun _ ⟨x, hx⟩ ↦ hx ▸ homEnergyLInfAt_nonneg φ U x

/-- Upper bound $\lambda_\infty(\varphi, U) \le \lambda_\infty(\varphi, U, x)$ for any $x \in X$. -/
theorem homEnergyLInf_le_at (φ : G →* Γ) (U : Finset G) (x : X) :
    homEnergyLInf X φ U ≤ homEnergyLInfAt φ U x :=
  csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact homEnergyLInfAt_nonneg φ U y⟩ ⟨x, rfl⟩

/-- Restricted $\ell^1$-energy $\inf_{x \in S} \sum_{u \in U} d(\varphi(u) \cdot x, x)$ over
$S \subseteq X$. -/
noncomputable def homEnergyL1Restricted (S : Set X) (φ : G →* Γ) (U : Finset G) : ℝ :=
  sInf ((fun x : X ↦ homEnergyL1At φ U x) '' S)

/-- Definitional unfolding of `MulAction.homEnergyL1Restricted`. -/
theorem homEnergyL1Restricted_def (S : Set X) (φ : G →* Γ) (U : Finset G) :
    homEnergyL1Restricted S φ U = sInf ((fun x : X ↦ homEnergyL1At φ U x) '' S) := by rfl

/-- Nonnegativity of `MulAction.homEnergyL1Restricted`. -/
theorem homEnergyL1Restricted_nonneg (S : Set X) (φ : G →* Γ) (U : Finset G) :
    0 ≤ homEnergyL1Restricted S φ U := by
  rw [homEnergyL1Restricted_def]
  exact Real.sInf_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ homEnergyL1At_nonneg φ U x

/-- Upper bound $\lambda_{1,S}(\varphi, U) \le \lambda_1(\varphi, U, x)$ for any $x \in S$. -/
theorem homEnergyL1Restricted_le_at {S : Set X} (φ : G →* Γ) (U : Finset G) {x : X} (hx : x ∈ S) :
    homEnergyL1Restricted S φ U ≤ homEnergyL1At φ U x :=
  csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact homEnergyL1At_nonneg φ U y⟩ ⟨x, hx, rfl⟩

/-- For nonempty $S \subseteq X$, $\lambda_1(\varphi, U) \le \lambda_{1,S}(\varphi, U)$. -/
theorem homEnergyL1_le_restricted {S : Set X} (hS : S.Nonempty) (φ : G →* Γ) (U : Finset G) :
    homEnergyL1 X φ U ≤ homEnergyL1Restricted S φ U := by
  rw [homEnergyL1Restricted_def]
  exact le_csInf (hS.image _) (by rintro _ ⟨x, -, rfl⟩; exact homEnergyL1_le_at φ U x)

/-- Global comparison $\lambda_\infty(\varphi, U) \le \lambda_1(\varphi, U)$. -/
theorem homEnergyLInf_le_homEnergyL1 (φ : G →* Γ) (U : Finset G) :
    homEnergyLInf X φ U ≤ homEnergyL1 X φ U := by
  by_cases hX : Nonempty X
  · rw [homEnergyL1_def]
    refine le_csInf (range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact (homEnergyLInf_le_at φ U x).trans (homEnergyLInfAt_le_homEnergyL1At φ U x)
  · have hE : IsEmpty X := not_nonempty_iff.mp hX
    rw [homEnergyLInf_def, homEnergyL1_def, range_eq_empty, range_eq_empty]

/-- Global comparison $\lambda_1(\varphi, U) \le |U| \lambda_\infty(\varphi, U)$. -/
theorem homEnergyL1_le_card_mul_homEnergyLInf (φ : G →* Γ) (U : Finset G) :
    homEnergyL1 X φ U ≤ (U.card : ℝ) * homEnergyLInf X φ U := by
  by_cases hX : Nonempty X
  · by_cases hU : U.Nonempty
    · have hcard : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
      rw [← div_le_iff₀' hcard, homEnergyLInf_def]
      refine le_csInf (range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      rw [div_le_iff₀' hcard]
      exact (homEnergyL1_le_at φ U x).trans (homEnergyL1At_le_card_mul_homEnergyLInfAt φ U x)
    · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
      subst hUe; obtain ⟨x₀⟩ := hX
      simpa [homEnergyL1At_def] using homEnergyL1_le_at φ ∅ x₀
  · have hE : IsEmpty X := not_nonempty_iff.mp hX
    rw [homEnergyLInf_def, homEnergyL1_def, range_eq_empty, range_eq_empty, Real.sInf_empty,
      mul_zero]

end HomEnergy

/-! ### Three Geometric Action Invariants -/

section Invariants

variable {Γ X : Type*} [Group Γ] [PseudoMetricSpace X] [MulAction Γ X]

variable (Γ X) in
/-- The injectivity radius $\mathrm{inj}(\Gamma, X) \in [0, \infty]$: the infimum of stable
translation lengths over all loxodromic elements. -/
noncomputable def injectivityRadius : ℝ≥0∞ :=
  ⨅ (g : Γ) (_ : IsLoxodromic X g) (o : X), ENNReal.ofReal (stableTranslationLength o g)

variable (Γ X) in
/-- Definitional unfolding of `MulAction.injectivityRadius`. -/
theorem injectivityRadius_def :
    injectivityRadius Γ X =
      ⨅ (g : Γ) (_ : IsLoxodromic X g) (o : X),
        ENNReal.ofReal (stableTranslationLength o g) := by rfl

/-- Upper bound on `MulAction.injectivityRadius` from a single loxodromic element and basepoint. -/
theorem injectivityRadius_le {g : Γ} (hg : IsLoxodromic X g) (o : X) :
    injectivityRadius Γ X ≤ ENNReal.ofReal (stableTranslationLength o g) :=
  iInf_le_of_le g (iInf_le_of_le hg (iInf_le _ o))

/-- Lower bound characterization of `MulAction.injectivityRadius`. -/
theorem le_injectivityRadius {r : ℝ≥0∞}
    (h : ∀ g : Γ, IsLoxodromic X g → ∀ o : X, r ≤ ENNReal.ofReal (stableTranslationLength o g)) :
    r ≤ injectivityRadius Γ X :=
  le_iInf fun g ↦ le_iInf fun hg ↦ le_iInf fun o ↦ h g hg o

private lemma stableTranslationLength_subgroup_eq (H : Subgroup Γ) (o : X) (h : H) :
    stableTranslationLength o h = stableTranslationLength o (h : Γ) := by rfl

private lemma isLoxodromic_subgroup_iff (H : Subgroup Γ) (h : H) :
    IsLoxodromic X h ↔ IsLoxodromic X (h : Γ) := by
  simp only [isLoxodromic_iff, stableTranslationLength_subgroup_eq]

/-- `MulAction.injectivityRadius` is antitone with respect to subgroup inclusion. -/
theorem injectivityRadius_antitone_subgroup {H K : Subgroup Γ} (hHK : H ≤ K) :
    injectivityRadius K X ≤ injectivityRadius H X := by
  refine le_injectivityRadius fun h hh o ↦ ?_
  have hk : IsLoxodromic X (⟨h.1, hHK h.2⟩ : K) :=
    (isLoxodromic_subgroup_iff K _).mpr ((isLoxodromic_subgroup_iff H h).mp hh)
  have hlen : stableTranslationLength o (⟨h.1, hHK h.2⟩ : K) = stableTranslationLength o h := by
    rw [stableTranslationLength_subgroup_eq, stableTranslationLength_subgroup_eq]
  rw [← hlen]; exact injectivityRadius_le hk o

/-- The injectivity radius of $\Gamma$ is at most that of any subgroup $H \le \Gamma$. -/
theorem injectivityRadius_le_subgroup (H : Subgroup Γ) :
    injectivityRadius Γ X ≤ injectivityRadius H X := by
  refine le_injectivityRadius fun h hh o ↦ ?_
  rw [stableTranslationLength_subgroup_eq]
  exact injectivityRadius_le ((isLoxodromic_subgroup_iff H h).mp hh) o

section HyperbolicInvariants

variable [Metric.IsGromovHyperbolic X]

variable (Γ X) in
/-- The acylindricity function $A_d(\Gamma, X) \in [0, \infty]$: supremum of extended diameters
of $\mathrm{Fix}(U, d)$ over subsets $U \subseteq \Gamma$ generating a non-elementary subgroup. -/
noncomputable def acylindricityParam (d : ℝ) : ℝ≥0∞ :=
  ⨆ (U : Set Γ) (_ : IsNonElementaryAction (Subgroup.closure U) X),
    Metric.ediam (actionApproxFix Γ X U d)

variable (Γ X) in
/-- Definitional unfolding of `MulAction.acylindricityParam`. -/
theorem acylindricityParam_def (d : ℝ) :
    acylindricityParam Γ X d =
      ⨆ (U : Set Γ) (_ : IsNonElementaryAction (Subgroup.closure U) X),
        Metric.ediam (actionApproxFix Γ X U d) := by rfl

/-- Upper bound for $\mathrm{diam}(\mathrm{Fix}(U, d))$ when $\langle U \rangle$ is
non-elementary. -/
theorem ediam_actionApproxFix_le_acylindricityParam {U : Set Γ}
    (hU : IsNonElementaryAction (Subgroup.closure U) X) (d : ℝ) :
    Metric.ediam (actionApproxFix Γ X U d) ≤ acylindricityParam Γ X d :=
  le_iSup_of_le U (le_iSup (fun _ : IsNonElementaryAction (Subgroup.closure U) X ↦
    Metric.ediam (actionApproxFix Γ X U d)) hU)

/-- `MulAction.acylindricityParam` is monotone in $d$. -/
theorem acylindricityParam_mono {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    acylindricityParam Γ X d₁ ≤ acylindricityParam Γ X d₂ :=
  iSup_le fun U ↦ iSup_le fun hU ↦
    (Metric.ediam_mono (actionApproxFix_mono_dist U hd)).trans
      (ediam_actionApproxFix_le_acylindricityParam hU d₂)

/-- An elementary action has identically zero `MulAction.acylindricityParam`. -/
theorem acylindricityParam_eq_zero_of_isElementary (hΓ : IsElementaryAction Γ X) (d : ℝ) :
    acylindricityParam Γ X d = 0 :=
  le_antisymm (iSup_le fun _ ↦ iSup_le fun hU ↦ absurd hU.of_subgroup hΓ) bot_le

private lemma acylindricityParam_le_of_hom {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ X] [MulAction G₂ X] (φ : G₁ →* G₂) (hφ : ∀ (g : G₁) (x : X), φ g • x = g • x)
    (d : ℝ) : acylindricityParam G₁ X d ≤ acylindricityParam G₂ X d := by
  refine iSup_le fun U ↦ iSup_le fun hU ↦ ?_
  have hlim : ∀ o : X, limitSet (Subgroup.closure U) o =
    limitSet (Subgroup.closure (φ '' U)) o := by
    intro o
    have hrange : (range fun g : Subgroup.closure U ↦ Metric.GromovCompactification.inl o (g • o)) =
        (range fun g : Subgroup.closure (φ '' U) ↦ Metric.GromovCompactification.inl o (g • o))
          := by
      ext z; simp only [mem_range]
      constructor
      · rintro ⟨⟨g, hg⟩, rfl⟩
        have hm : φ g ∈ Subgroup.closure (φ '' U) := by
          rw [← MonoidHom.map_closure]; exact ⟨g, hg, rfl⟩
        exact ⟨⟨φ g, hm⟩, by simp [Subgroup.smul_def, hφ]⟩
      · rintro ⟨⟨g, hg⟩, rfl⟩
        rw [← MonoidHom.map_closure] at hg
        obtain ⟨a, ha, rfl⟩ := hg
        exact ⟨⟨a, ha⟩, by simp [Subgroup.smul_def, hφ]⟩
    simp only [limitSet_def, hrange]
  have hU' : IsNonElementaryAction (Subgroup.closure (φ '' U)) X :=
    let ⟨o, ho⟩ := hU; ⟨o, hlim o ▸ ho⟩
  have hfix : actionApproxFix G₁ X U d = actionApproxFix G₂ X (φ '' U) d := by
    ext x; simp only [mem_actionApproxFix, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, hφ]
  rw [hfix]; exact ediam_actionApproxFix_le_acylindricityParam hU' d

/-- `MulAction.acylindricityParam` is monotone with respect to subgroup inclusion. -/
theorem acylindricityParam_mono_subgroup {H K : Subgroup Γ} (hHK : H ≤ K) (d : ℝ) :
    acylindricityParam H X d ≤ acylindricityParam K X d :=
  acylindricityParam_le_of_hom (Subgroup.inclusion hHK) (fun _ _ ↦ rfl) d

/-- The acylindricity function of any subgroup $H \le \Gamma$ is bounded by that of $\Gamma$. -/
theorem acylindricityParam_subgroup_le (H : Subgroup Γ) (d : ℝ) :
    acylindricityParam H X d ≤ acylindricityParam Γ X d :=
  acylindricityParam_le_of_hom H.subtype (fun _ _ ↦ rfl) d

variable (Γ X) in
/-- The $\nu$-invariant $\nu(\Gamma, X) \in \mathbb{N}_\infty$: the least $n \in \mathbb{N}$ such
that whenever $\tau$ is loxodromic and $\langle \tau^k g \tau^{-k} : 0 \le k \le n \rangle$ is
elementary, $\langle g, \tau \rangle$ is elementary (or $\infty$ if no such $n$ exists). -/
noncomputable def nuInvariant : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ n : ℕ, m = (n : ℕ∞) ∧
    ∀ (g τ : Γ), IsLoxodromic X τ →
      IsElementaryAction
        (Subgroup.closure {x : Γ | ∃ k ≤ n, x = τ ^ k * g * τ⁻¹ ^ k}) X →
      IsElementaryAction (Subgroup.closure ({g, τ} : Set Γ)) X}

variable (Γ X) in
/-- Definitional unfolding of `MulAction.nuInvariant`. -/
theorem nuInvariant_def :
    nuInvariant Γ X =
      sInf {m : ℕ∞ | ∃ n : ℕ, m = (n : ℕ∞) ∧
        ∀ (g τ : Γ), IsLoxodromic X τ →
          IsElementaryAction
            (Subgroup.closure {x : Γ | ∃ k ≤ n, x = τ ^ k * g * τ⁻¹ ^ k}) X →
          IsElementaryAction (Subgroup.closure ({g, τ} : Set Γ)) X} := by rfl

/-- Characterization of `MulAction.nuInvariant Γ X ≤ n` for $n \in \mathbb{N}$. -/
theorem nuInvariant_le_iff (n : ℕ) :
    nuInvariant Γ X ≤ (n : ℕ∞) ↔
      ∀ (g τ : Γ), IsLoxodromic X τ →
        IsElementaryAction
          (Subgroup.closure {x : Γ | ∃ k ≤ n, x = τ ^ k * g * τ⁻¹ ^ k}) X →
        IsElementaryAction (Subgroup.closure ({g, τ} : Set Γ)) X := by
  classical
  let P : ℕ → Prop := fun m ↦
    ∀ (g τ : Γ), IsLoxodromic X τ →
      IsElementaryAction
        (Subgroup.closure {x : Γ | ∃ k ≤ m, x = τ ^ k * g * τ⁻¹ ^ k}) X →
      IsElementaryAction (Subgroup.closure ({g, τ} : Set Γ)) X
  have hP_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → P m₁ → P m₂ := fun hm h₁ g τ hτ helem ↦
    h₁ g τ hτ (isElementaryAction_of_le (Subgroup.closure_mono
      (by rintro _ ⟨k, hk, hx⟩; exact ⟨k, hk.trans hm, hx⟩)) helem)
  constructor
  · intro hle
    have hne : ∃ k : ℕ, P k := by
      by_contra hno
      have hempty : {m : ℕ∞ | ∃ k : ℕ, m = (k : ℕ∞) ∧ P k} = ∅ := by
        ext m; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        exact fun k _ hk ↦ hno ⟨k, hk⟩
      rw [nuInvariant_def, hempty, sInf_empty] at hle
      exact ENat.natCast_ne_top n (top_le_iff.mp hle)
    let k₀ := Nat.find hne
    have hle_sInf : (k₀ : ℕ∞) ≤ nuInvariant Γ X := by
      rw [nuInvariant_def]; exact le_sInf fun _ ⟨k, hk1,
        hk2⟩ ↦ hk1 ▸ Nat.cast_le.mpr (Nat.find_min' hne hk2)
    exact hP_mono (Nat.cast_le.mp (hle_sInf.trans hle)) (Nat.find_spec hne)
  · intro hn; rw [nuInvariant_def]; exact sInf_le ⟨n, rfl, hn⟩

/-- An elementary action has `MulAction.nuInvariant Γ X = 0`. -/
theorem nuInvariant_eq_zero_of_isElementary (hΓ : IsElementaryAction Γ X) :
    nuInvariant Γ X = 0 := by
  refine le_antisymm ?_ bot_le
  rw [← Nat.cast_zero, nuInvariant_le_iff]
  exact fun _ _ _ _ ↦ isElementaryAction_subgroup_of_isElementaryAction _ hΓ

variable (Γ X) in
/-- The global acylindricity parameter $A(\Gamma, X) \in [0, \infty]$: the infimum of all
$A \in [0, \infty]$ such that $A_d(\Gamma, X) \le (\nu(\Gamma, X) + 3) d + A$ for all $d \ge 0$. -/
noncomputable def globalAcylindricityParam : ℝ≥0∞ :=
  sInf {A : ℝ≥0∞ | ∀ d : ℝ, 0 ≤ d →
    acylindricityParam Γ X d ≤
      ((nuInvariant Γ X).toENNReal + 3) * ENNReal.ofReal d + A}

variable (Γ X) in
/-- Definitional unfolding of `MulAction.globalAcylindricityParam`. -/
theorem globalAcylindricityParam_def :
    globalAcylindricityParam Γ X =
      sInf {A : ℝ≥0∞ | ∀ d : ℝ, 0 ≤ d →
        acylindricityParam Γ X d ≤
          ((nuInvariant Γ X).toENNReal + 3) * ENNReal.ofReal d + A} := by rfl

/-- Attainment of the global acylindricity bound for every $d \ge 0$:
$A_d(\Gamma, X) \le (\nu(\Gamma, X) + 3) d + A(\Gamma, X)$. -/
theorem acylindricityParam_le_global (d : ℝ) (hd : 0 ≤ d) :
    acylindricityParam Γ X d ≤
      ((nuInvariant Γ X).toENNReal + 3) * ENNReal.ofReal d + globalAcylindricityParam Γ X := by
  rw [globalAcylindricityParam_def, ← tsub_le_iff_left]
  exact le_sInf fun A hA ↦ tsub_le_iff_left.mpr (hA d hd)

/-- Margulis-type upper bound on `MulAction.globalAcylindricityParam`. -/
theorem globalAcylindricityParam_le_of_margulis {δ : ℝ}
    (h : ∀ d : ℝ, 0 ≤ d →
      acylindricityParam Γ X d ≤
        ((nuInvariant Γ X).toENNReal + 3) * ENNReal.ofReal d +
          acylindricityParam Γ X (400 * δ) + ENNReal.ofReal (24 * δ)) :
    globalAcylindricityParam Γ X ≤
      acylindricityParam Γ X (400 * δ) + ENNReal.ofReal (24 * δ) := by
  rw [globalAcylindricityParam_def]
  exact sInf_le fun d hd ↦ by simpa only [add_assoc] using h d hd

/-- An elementary action has `MulAction.globalAcylindricityParam Γ X = 0`. -/
theorem globalAcylindricityParam_eq_zero_of_isElementary (hΓ : IsElementaryAction Γ X) :
    globalAcylindricityParam Γ X = 0 := by
  refine le_antisymm ?_ bot_le
  rw [globalAcylindricityParam_def]
  exact sInf_le fun d _ ↦ by rw [acylindricityParam_eq_zero_of_isElementary hΓ d]; exact bot_le

end HyperbolicInvariants

end Invariants

/-! ### Rescaling Homogeneity -/

section Rescaling

private lemma ennreal_mul_le_iff {e a b : ℝ≥0∞} (he0 : e ≠ 0) (het : e ≠ ⊤) :
    e * a ≤ b ↔ a ≤ e⁻¹ * b :=
  ⟨fun h ↦ by calc a = e⁻¹ * (e * a) := by rw [← mul_assoc, ENNReal.inv_mul_cancel he0 het, one_mul]
      _ ≤ e⁻¹ * b := mul_le_mul_right h e⁻¹,
   fun h ↦ by calc e * a ≤ e * (e⁻¹ * b) := mul_le_mul_right h e
      _ = b := by rw [← mul_assoc, ENNReal.mul_inv_cancel he0 het, one_mul]⟩

private lemma ennreal_le_mul_iff {e a b : ℝ≥0∞} (he0 : e ≠ 0) (het : e ≠ ⊤) :
    a ≤ e * b ↔ e⁻¹ * a ≤ b :=
  ⟨fun h ↦ by calc e⁻¹ * a ≤ e⁻¹ * (e * b) := mul_le_mul_right h e⁻¹
      _ = b := by rw [← mul_assoc, ENNReal.inv_mul_cancel he0 het, one_mul],
   fun h ↦ by calc a = e * (e⁻¹ * a) := by rw [← mul_assoc, ENNReal.mul_inv_cancel he0 het, one_mul]
      _ ≤ e * b := mul_le_mul_right h e⟩

variable {Γ X₁ X₂ : Type*} [Group Γ] [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]
  [MulAction Γ X₁] [MulAction Γ X₂]

omit [PseudoMetricSpace X₁] [PseudoMetricSpace X₂] in
private lemma equivariant_pow_smul_rescaling {f : X₁ → X₂}
    (hequiv : ∀ (g : Γ) (x : X₁), f (g • x) = g • f x) (g : Γ) (n : ℕ) (x : X₁) :
    f ((g ^ n) • x) = (g ^ n) • f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, hequiv, ih, ← mul_smul, ← pow_succ']

private lemma dist_symm_rescaling {f : X₁ ≃ X₂} {ε : ℝ} (hε : 0 < ε)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) (x y : X₂) :
    dist (f.symm x) (f.symm y) = ε⁻¹ * dist x y := by
  have h := hscale (f.symm x) (f.symm y)
  rw [f.apply_symm_apply, f.apply_symm_apply] at h
  rw [h, inv_mul_cancel_left₀ (ne_of_gt hε)]

/-- Stable translation length scales linearly under a $\Gamma$-equivariant $\varepsilon$-scaling
map. -/
theorem stableTranslationLength_rescaling {f : X₁ → X₂} {ε : ℝ} (hε : 0 < ε)
    (hequiv : ∀ (g : Γ) (x : X₁), f (g • x) = g • f x)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) (o : X₁) (g : Γ) :
    stableTranslationLength (f o) g = ε * stableTranslationLength o g := by
  have hset : (range fun n : ℕ ↦ dist (f o) ((g ^ (n + 1)) • f o) / ((n + 1 : ℕ) : ℝ)) =
      ε • (range fun n : ℕ ↦ dist o ((g ^ (n + 1)) • o) / ((n + 1 : ℕ) : ℝ)) := by
    ext r; simp only [mem_range, mem_smul_set, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨n, rfl⟩, by rw [← equivariant_pow_smul_rescaling hequiv, hscale, mul_div_assoc]⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, by rw [← equivariant_pow_smul_rescaling hequiv, hscale, mul_div_assoc]⟩
  rw [stableTranslationLength_def, stableTranslationLength_def, hset]
  exact Real.sInf_smul_of_nonneg (le_of_lt hε) _

/-- Loxodromicity is invariant under a $\Gamma$-equivariant $\varepsilon$-scaling bijection
($\varepsilon > 0$). -/
theorem isLoxodromic_rescaling_iff {f : X₁ ≃ X₂} {ε : ℝ} (hε : 0 < ε)
    (hequiv : ∀ (g : Γ) (x : X₁), f (g • x) = g • f x)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) (g : Γ) :
    IsLoxodromic X₂ g ↔ IsLoxodromic X₁ g := by
  constructor
  · rintro ⟨y, hy⟩; refine ⟨f.symm y, ?_⟩
    have hst := stableTranslationLength_rescaling hε hequiv hscale (f.symm y) g
    rw [f.apply_symm_apply] at hst; rw [hst] at hy
    exact pos_of_mul_pos_right hy (le_of_lt hε)
  · rintro ⟨x, hx⟩
    exact ⟨f x, by rw [stableTranslationLength_rescaling hε hequiv hscale x g]; exact mul_pos hε hx⟩

/-- Rescaling homogeneity of `MulAction.injectivityRadius`. -/
theorem injectivityRadius_rescaling {f : X₁ ≃ X₂} {ε : ℝ} (hε : 0 < ε)
    (hequiv : ∀ (g : Γ) (x : X₁), f (g • x) = g • f x)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) :
    injectivityRadius Γ X₂ = ENNReal.ofReal ε * injectivityRadius Γ X₁ := by
  have he0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have het : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  refine le_antisymm ?_ ?_
  · rw [ennreal_le_mul_iff he0 het]
    refine le_injectivityRadius fun g hg o ↦ ?_
    rw [← ennreal_le_mul_iff he0 het]
    have hle := injectivityRadius_le ((isLoxodromic_rescaling_iff hε hequiv hscale g).mpr hg) (f o)
    rwa [stableTranslationLength_rescaling hε hequiv hscale o g,
      ENNReal.ofReal_mul (le_of_lt hε)] at hle
  · refine le_injectivityRadius fun g hg y ↦ ?_
    have hst := stableTranslationLength_rescaling hε hequiv hscale (f.symm y) g
    rw [f.apply_symm_apply] at hst
    rw [hst, ENNReal.ofReal_mul (le_of_lt hε)]
    exact mul_le_mul_right
      (injectivityRadius_le ((isLoxodromic_rescaling_iff hε hequiv hscale g).mp hg) (f.symm y))
      (ENNReal.ofReal ε)

private lemma gromovProduct_rescaling {f : X₁ → X₂} {ε : ℝ}
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) (o x y : X₁) :
    Metric.gromovProduct (f o) (f x) (f y) = ε * Metric.gromovProduct o x y := by
  simp only [Metric.gromovProduct_eq, hscale]; ring

private lemma gromovSeqEquiv_rescaling_iff {f : X₁ → X₂} {ε : ℝ} (hε : 0 < ε)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) (o : X₁) (u v : ℕ → X₁) :
    Metric.GromovSeqEquiv (f o) (f ∘ u) (f ∘ v) ↔ Metric.GromovSeqEquiv o u v := by
  simp only [Metric.gromovSeqEquiv_iff, Function.comp_apply, gromovProduct_rescaling hscale]
  refine ⟨fun h M ↦ ?_, fun h M ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h (ε * M)
    exact ⟨N, fun m hm n hn ↦ le_of_mul_le_mul_left (hN m hm n hn) hε⟩
  · obtain ⟨N, hN⟩ := h (M / ε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left (hN m hm n hn) (le_of_lt hε)
    rwa [mul_div_cancel₀ _ (ne_of_gt hε)] at this

private lemma isGromovSeq_rescaling_iff {f : X₁ → X₂} {ε : ℝ} (hε : 0 < ε)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) (o : X₁) (u : ℕ → X₁) :
    Metric.IsGromovSeq (f o) (f ∘ u) ↔ Metric.IsGromovSeq o u :=
  gromovSeqEquiv_rescaling_iff hε hscale o u u

private lemma image_actionApproxFix_rescaling {f : X₁ ≃ X₂} {ε : ℝ} (hε : 0 < ε)
    (hequiv : ∀ (g : Γ) (x : X₁), f (g • x) = g • f x)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) (U : Set Γ) (d : ℝ) :
    f '' actionApproxFix Γ X₁ U d = actionApproxFix Γ X₂ U (ε * d) := by
  ext y; simp only [mem_image, mem_actionApproxFix]
  constructor
  · rintro ⟨x, hx, rfl⟩ g hg
    rw [← hequiv g x, hscale]
    exact mul_le_mul_of_nonneg_left (hx g hg) (le_of_lt hε)
  · intro hy
    refine ⟨f.symm y, fun g hg ↦ ?_, f.apply_symm_apply y⟩
    have hg' := hy g hg
    rw [show dist (g • y) y = ε * dist (g • f.symm y) (f.symm y) by
      rw [← hscale, hequiv, f.apply_symm_apply]] at hg'
    exact le_of_mul_le_mul_left hg' hε

private lemma ediam_image_rescaling {f : X₁ → X₂} {ε : ℝ} (hε : 0 < ε)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) (S : Set X₁) :
    Metric.ediam (f '' S) = ENNReal.ofReal ε * Metric.ediam S := by
  have he0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have het : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  refine le_antisymm ?_ ?_
  · rw [Metric.ediam_image_le_iff]; intro x hx y hy
    rw [edist_dist, hscale, ENNReal.ofReal_mul (le_of_lt hε), ← edist_dist]
    exact mul_le_mul_right (Metric.edist_le_ediam_of_mem hx hy) (ENNReal.ofReal ε)
  · rw [ennreal_mul_le_iff he0 het, Metric.ediam_le_iff]; intro x hx y hy
    rw [← ennreal_mul_le_iff he0 het]
    have hle := Metric.edist_le_ediam_of_mem (s := f '' S) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rwa [edist_dist, hscale, ENNReal.ofReal_mul (le_of_lt hε), ← edist_dist] at hle

section HyperbolicRescaling

variable [Metric.IsGromovHyperbolic X₁] [Metric.IsGromovHyperbolic X₂]

private noncomputable def boundaryRescalingEquiv {f : X₁ ≃ X₂} {ε : ℝ} (hε : 0 < ε)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) (o : X₁) :
    Metric.GromovBoundary o ≃ Metric.GromovBoundary (f o) where
  toFun := Quotient.lift
    (fun s ↦ Metric.GromovBoundary.mk (f ∘ s.1)
      ((isGromovSeq_rescaling_iff hε hscale o s.1).mpr s.2))
    (fun a b hab ↦ (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr
      ((gromovSeqEquiv_rescaling_iff hε hscale o a.1 b.1).mpr hab))
  invFun := Quotient.lift
    (fun s ↦ Metric.GromovBoundary.mk (f.symm ∘ s.1) (by
      have h1 := (isGromovSeq_rescaling_iff (inv_pos.mpr hε)
        (dist_symm_rescaling hε hscale) (f o) s.1).mpr s.2
      rwa [f.symm_apply_apply] at h1))
    (fun a b hab ↦ (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr (by
      have h1 := (gromovSeqEquiv_rescaling_iff (inv_pos.mpr hε)
        (dist_symm_rescaling hε hscale) (f o) a.1 b.1).mpr hab
      rwa [f.symm_apply_apply] at h1))
  left_inv ξ := Metric.GromovBoundary.ind (fun u hu ↦ by
    change Metric.GromovBoundary.mk (f.symm ∘ (f ∘ u)) _ = Metric.GromovBoundary.mk u hu
    have hcomp : f.symm ∘ (f ∘ u) = u := funext fun n ↦ f.symm_apply_apply (u n)
    simp [hcomp]) ξ
  right_inv η := Metric.GromovBoundary.ind (fun v hv ↦ by
    change Metric.GromovBoundary.mk (f ∘ (f.symm ∘ v)) _ = Metric.GromovBoundary.mk v hv
    have hcomp : f ∘ (f.symm ∘ v) = v := funext fun n ↦ f.apply_symm_apply (v n)
    simp [hcomp]) η

private lemma image_limitSet_rescaling {f : X₁ ≃ X₂} {ε : ℝ} (hε : 0 < ε)
    (hequiv : ∀ (g : Γ) (x : X₁), f (g • x) = g • f x)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) (o : X₁) :
    boundaryRescalingEquiv hε hscale o '' limitSet Γ o = limitSet Γ (f o) := by
  ext η; simp only [mem_image, mem_limitSet_iff_exists_seq, Metric.tendsto_inl_inr_iff]
  constructor
  · rintro ⟨ξ, ⟨u, hu, rfl⟩, rfl⟩
    have hfn : (fun n ↦ u n • f o) = f ∘ (fun n ↦ u n • o) :=
      funext fun n ↦ (hequiv (u n) o).symm
    refine ⟨u, hfn ▸ (isGromovSeq_rescaling_iff hε hscale o _).mpr hu,
      (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr ?_⟩
    rw [hfn]; exact Metric.GromovSeqEquiv.symm ((isGromovSeq_rescaling_iff hε hscale o _).mpr hu)
  · rintro ⟨u, hu, rfl⟩
    have hfn : (fun n ↦ u n • f o) = f ∘ (fun n ↦ u n • o) :=
      funext fun n ↦ (hequiv (u n) o).symm
    have hu1 : Metric.IsGromovSeq o (fun n ↦ u n • o) :=
      (isGromovSeq_rescaling_iff hε hscale o _).mp (hfn ▸ hu)
    refine ⟨Metric.GromovBoundary.mk _ hu1, ⟨u, hu1, rfl⟩,
      (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr ?_⟩
    rw [hfn]; exact (isGromovSeq_rescaling_iff hε hscale o _).mpr hu1

private lemma encard_limitSet_rescaling {f : X₁ ≃ X₂} {ε : ℝ} (hε : 0 < ε)
    (hequiv : ∀ (g : Γ) (x : X₁), f (g • x) = g • f x)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) (o : X₁) :
    (limitSet Γ (f o)).encard = (limitSet Γ o).encard := by
  rw [← image_limitSet_rescaling hε hequiv hscale o]
  exact (boundaryRescalingEquiv hε hscale o).injective.encard_image _

/-- Non-elementarity is invariant under a $\Gamma$-equivariant $\varepsilon$-scaling bijection
($\varepsilon > 0$). -/
theorem isNonElementaryAction_rescaling_iff {f : X₁ ≃ X₂} {ε : ℝ} (hε : 0 < ε)
    (hequiv : ∀ (g : Γ) (x : X₁), f (g • x) = g • f x)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) :
    IsNonElementaryAction Γ X₂ ↔ IsNonElementaryAction Γ X₁ := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨f.symm y, ?_⟩, fun ⟨o, ho⟩ ↦ ⟨f o, ?_⟩⟩
  · have h := encard_limitSet_rescaling hε hequiv hscale (f.symm y)
    rw [f.apply_symm_apply] at h; rwa [← h]
  · rwa [encard_limitSet_rescaling hε hequiv hscale o]

/-- Elementarity is invariant under a $\Gamma$-equivariant $\varepsilon$-scaling bijection
($\varepsilon > 0$). -/
theorem isElementaryAction_rescaling_iff {f : X₁ ≃ X₂} {ε : ℝ} (hε : 0 < ε)
    (hequiv : ∀ (g : Γ) (x : X₁), f (g • x) = g • f x)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) :
    IsElementaryAction Γ X₂ ↔ IsElementaryAction Γ X₁ :=
  not_congr (isNonElementaryAction_rescaling_iff hε hequiv hscale)

/-- Rescaling homogeneity of `MulAction.acylindricityParam`:
$A_{\varepsilon d}(\Gamma, X_2) = \varepsilon \cdot A_d(\Gamma, X_1)$. -/
theorem acylindricityParam_rescaling {f : X₁ ≃ X₂} {ε : ℝ} (hε : 0 < ε)
    (hequiv : ∀ (g : Γ) (x : X₁), f (g • x) = g • f x)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) (d : ℝ) :
    acylindricityParam Γ X₂ (ε * d) = ENNReal.ofReal ε * acylindricityParam Γ X₁ d := by
  have he0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have het : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have heqSub : ∀ (H : Subgroup Γ) (h : H) (x : X₁), f (h • x) = h • f x := fun _ h x ↦ hequiv h.1 x
  refine le_antisymm ?_ ?_
  · refine iSup_le fun U ↦ iSup_le fun hU ↦ ?_
    have hU1 := (isNonElementaryAction_rescaling_iff hε (heqSub _) hscale).mp hU
    rw [← image_actionApproxFix_rescaling hε hequiv hscale U d, ediam_image_rescaling hε hscale]
    exact mul_le_mul_right (ediam_actionApproxFix_le_acylindricityParam hU1 d) (ENNReal.ofReal ε)
  · rw [ennreal_mul_le_iff he0 het]
    refine iSup_le fun U ↦ iSup_le fun hU ↦ ?_
    rw [← ennreal_mul_le_iff he0 het, ← ediam_image_rescaling hε hscale,
      image_actionApproxFix_rescaling hε hequiv hscale U d]
    exact ediam_actionApproxFix_le_acylindricityParam
      ((isNonElementaryAction_rescaling_iff hε (heqSub _) hscale).mpr hU) (ε * d)

/-- Rescaling invariance of `MulAction.nuInvariant`: $\nu(\Gamma, X_2) = \nu(\Gamma, X_1)$. -/
theorem nuInvariant_rescaling {f : X₁ ≃ X₂} {ε : ℝ} (hε : 0 < ε)
    (hequiv : ∀ (g : Γ) (x : X₁), f (g • x) = g • f x)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) :
    nuInvariant Γ X₂ = nuInvariant Γ X₁ := by
  have heqSub : ∀ (H : Subgroup Γ) (h : H) (x : X₁), f (h • x) = h • f x := fun _ h x ↦ hequiv h.1 x
  simp only [nuInvariant_def]; congr 1; ext m; simp only [mem_ofPred_eq]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ forall_congr' fun g ↦ forall_congr' fun τ ↦ ?_
  rw [isLoxodromic_rescaling_iff hε hequiv hscale τ,
    isElementaryAction_rescaling_iff hε (heqSub _) hscale,
    isElementaryAction_rescaling_iff hε (heqSub _) hscale]

/-- Rescaling homogeneity of `MulAction.globalAcylindricityParam`:
$A(\Gamma, X_2) = \varepsilon \cdot A(\Gamma, X_1)$. -/
theorem globalAcylindricityParam_rescaling {f : X₁ ≃ X₂} {ε : ℝ} (hε : 0 < ε)
    (hequiv : ∀ (g : Γ) (x : X₁), f (g • x) = g • f x)
    (hscale : ∀ x y : X₁, dist (f x) (f y) = ε * dist x y) :
    globalAcylindricityParam Γ X₂ = ENNReal.ofReal ε * globalAcylindricityParam Γ X₁ := by
  have he0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have het : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnu : nuInvariant Γ X₂ = nuInvariant Γ X₁ := nuInvariant_rescaling hε hequiv hscale
  refine le_antisymm ?_ ?_
  · rw [ennreal_le_mul_iff he0 het, globalAcylindricityParam_def]
    refine le_sInf fun A hA ↦ ?_
    rw [← ennreal_le_mul_iff he0 het]
    refine sInf_le fun d hd ↦ ?_
    have hmul : ε * (d / ε) = d := mul_div_cancel₀ d (ne_of_gt hε)
    rw [← hmul, acylindricityParam_rescaling hε hequiv hscale, hnu,
      ENNReal.ofReal_mul (le_of_lt hε)]
    have hle := mul_le_mul_right (hA (d / ε) (div_nonneg hd (le_of_lt hε))) (ENNReal.ofReal ε)
    simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using hle
  · rw [globalAcylindricityParam_def]
    refine le_sInf fun A hA ↦ ?_
    rw [ennreal_mul_le_iff he0 het]
    refine sInf_le fun d hd ↦ ?_
    have h2 := hA (ε * d) (mul_nonneg (le_of_lt hε) hd)
    rw [acylindricityParam_rescaling hε hequiv hscale, hnu,
      ENNReal.ofReal_mul (le_of_lt hε)] at h2
    have hcancel : ENNReal.ofReal ε * ((ENNReal.ofReal ε)⁻¹ * A) = A := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel he0 het, one_mul]
    have h3 : ENNReal.ofReal ε * acylindricityParam Γ X₁ d ≤
        ENNReal.ofReal ε * (((nuInvariant Γ X₁).toENNReal + 3) * ENNReal.ofReal d +
          (ENNReal.ofReal ε)⁻¹ * A) := by
      rw [mul_add, hcancel]
      simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using h2
    exact (ENNReal.mul_le_mul_iff_right he0 het).mp h3

end HyperbolicRescaling

end Rescaling

/-! ### Concrete Witnesses on `Multiplicative ℤ` Acting on `ℝ` -/

section Witnesses

open MulAction.IntTranslationReal

/-- The translation action of `Multiplicative ℤ` on `ℝ` is elementary. -/
theorem isElementaryAction_int_real : IsElementaryAction (Multiplicative ℤ) ℝ := by
  rintro ⟨o, ho⟩
  let f : ℝ ≃ ℝ := Equiv.addRight o
  have hequiv : ∀ (g : Multiplicative ℤ) (x : ℝ), f (g • x) = g • f x := fun g x ↦ by
    simp only [f, Equiv.coe_addRight, multiplicativeInt_smul_real]; ring
  have hscale : ∀ x y : ℝ, dist (f x) (f y) = 1 * dist x y := fun x y ↦ by
    simp [f, Real.dist_eq]
  have henc : (limitSet (Multiplicative ℤ) o).encard =
      (limitSet (Multiplicative ℤ) (0 : ℝ)).encard := by
    have h := encard_limitSet_rescaling (X₁ := ℝ) (X₂ := ℝ) (f := f) zero_lt_one hequiv hscale 0
    have hf0 : f 0 = o := zero_add o
    rwa [hf0] at h
  rw [henc, PaperLib.MulAction.limitSet_int_real_eq] at ho
  have hle : ({isLoxodromic_ofAdd_one_real.posFix 0,
      isLoxodromic_ofAdd_one_real.negFix 0} : Set (Metric.GromovBoundary (0 : ℝ))).encard ≤ 2 := by
    calc ({isLoxodromic_ofAdd_one_real.posFix 0,
            isLoxodromic_ofAdd_one_real.negFix 0} : Set _).encard
        ≤ ({isLoxodromic_ofAdd_one_real.negFix 0} : Set _).encard + 1 := encard_insert_le _ _
      _ = 2 := by rw [encard_singleton]; norm_num
  exact absurd (ho.trans hle) (by decide)

/-- The injectivity radius of the translation action of `Multiplicative ℤ` on `ℝ` equals $1$. -/
theorem injectivityRadius_int_real : injectivityRadius (Multiplicative ℤ) ℝ = 1 := by
  refine le_antisymm ?_ ?_
  · simpa [stableTranslationLength_ofAdd_real] using
      injectivityRadius_le isLoxodromic_ofAdd_one_real (0 : ℝ)
  · refine le_injectivityRadius fun g hg o ↦ ?_
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, Multiplicative.ofAdd k = g := ⟨Multiplicative.toAdd g, rfl⟩
    rw [stableTranslationLength_ofAdd_real]
    have hne : k ≠ 0 := fun hk ↦ not_isLoxodromic_ofAdd_zero_real (hk ▸ hg)
    have hone : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    simpa using ENNReal.ofReal_le_ofReal hone

/-- The acylindricity function of `Multiplicative ℤ` acting on `ℝ` is identically $0$. -/
theorem acylindricityParam_int_real (d : ℝ) : acylindricityParam (Multiplicative ℤ) ℝ d = 0 :=
  acylindricityParam_eq_zero_of_isElementary isElementaryAction_int_real d

/-- The $\nu$-invariant of `Multiplicative ℤ` acting on `ℝ` is $0$. -/
theorem nuInvariant_int_real : nuInvariant (Multiplicative ℤ) ℝ = 0 :=
  nuInvariant_eq_zero_of_isElementary isElementaryAction_int_real

/-- The global acylindricity parameter of `Multiplicative ℤ` acting on `ℝ` is $0$. -/
theorem globalAcylindricityParam_int_real : globalAcylindricityParam (Multiplicative ℤ) ℝ = 0 :=
  globalAcylindricityParam_eq_zero_of_isElementary isElementaryAction_int_real

/-- For the identity homomorphism on `Multiplicative ℤ` acting on `ℝ` and `{1}`,
the $\ell^1$ energy equals $1$. -/
theorem homEnergyL1_id_int_real :
    homEnergyL1 ℝ (MonoidHom.id (Multiplicative ℤ)) {Multiplicative.ofAdd (1 : ℤ)} = 1 := by
  have hat : ∀ x : ℝ,
      homEnergyL1At (MonoidHom.id (Multiplicative ℤ)) {Multiplicative.ofAdd (1 : ℤ)} x = 1 :=
    fun x ↦ by simp [homEnergyL1At_def, multiplicativeInt_smul_real]
  simp [homEnergyL1_def, hat]

/-- For the identity homomorphism on `Multiplicative ℤ` acting on `ℝ` and `{1}`,
the $\ell^\infty$ energy equals $1$. -/
theorem homEnergyLInf_id_int_real :
    homEnergyLInf ℝ (MonoidHom.id (Multiplicative ℤ)) {Multiplicative.ofAdd (1 : ℤ)} = 1 := by
  have hat : ∀ x : ℝ,
      homEnergyLInfAt (MonoidHom.id (Multiplicative ℤ)) {Multiplicative.ofAdd (1 : ℤ)} x = 1 :=
    fun x ↦ by simp [homEnergyLInfAt_def, multiplicativeInt_smul_real]
  simp [homEnergyLInf_def, hat]

/-- The $1$-approximate fixed-point set of `{1}` for `Multiplicative ℤ` acting on `ℝ` is all of
`ℝ`. -/
theorem actionApproxFix_int_real_one :
    actionApproxFix (Multiplicative ℤ) ℝ {Multiplicative.ofAdd (1 : ℤ)} 1 = Set.univ := by
  ext x; simp [mem_actionApproxFix, multiplicativeInt_smul_real]

/-- The $0$-approximate fixed-point set of `{1}` for `Multiplicative ℤ` acting on `ℝ` is empty. -/
theorem actionApproxFix_int_real_zero :
    actionApproxFix (Multiplicative ℤ) ℝ {Multiplicative.ofAdd (1 : ℤ)} 0 = ∅ := by
  ext x; simp [mem_actionApproxFix, multiplicativeInt_smul_real]

end Witnesses

end MulAction
