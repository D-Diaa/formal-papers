module

public import PaperLib.Topology.ApproachSpace.Preconvergence

/-!
# Adherence, Thickenings, and Characterizations of Approach Spaces

This module develops quantitative adherence (`PreconvergenceApproachSpace.adherence`), principal
adherence (`PreconvergenceApproachSpace.principalAdherence`), extended-real indicator functions
(`PreconvergenceApproachSpace.indicator`), quantitative thickenings
(`PreconvergenceApproachSpace.thickening`), adherence-diagonality
(`PreconvergenceApproachSpace.IsAdherenceDiagonal`), and approach towers
(`PreconvergenceApproachSpace.tower`), establishing the classical characterizations of
precentered, centered, pre-approach, and approach spaces together with their bridges to the
$\mathbf{Conv}$-reflection and $\mathbf{Conv}$-coreflection.

## Main declarations

- `PreconvergenceApproachSpace.adherence`, `PreconvergenceApproachSpace.principalAdherence`:
  quantitative adherence $\alpha(\mathcal{F})(x)$ of a set family and principal adherence
  $a(A)(x)$ of a subset.
- `PreconvergenceApproachSpace.indicator`, `PreconvergenceApproachSpace.thickening`:
  $[0, \infty]$-valued indicator function $\chi_A$ and quantitative thickening $A^{(\varepsilon)}$.
- `PreconvergenceApproachSpace.isCentered_iff_principalAdherence_le_indicator`,
  `PreconvergenceApproachSpace.isCentered_iff_forall_subset_thickening`,
  `PreconvergenceApproachSpace.isCentered_iff_forall_subset_thickening_zero`,
  `PreconvergenceApproachSpace.isPrecentered_iff_subset_iUnion_thickening`:
  principal-adherence and thickening characterizations of centered and precentered spaces.
- `PreconvergenceApproachSpace.approach_eq_iSup_principalAdherence`,
  `PreconvergenceApproachSpace.adherence_filter_eq_iSup_principalAdherence`:
  principal-adherence representations of filter convergence distance and filter adherence in
  pre-approach spaces.
- `PreconvergenceApproachSpace.IsAdherenceDiagonal`,
  `PreconvergenceApproachSpace.IsApproach.isAdherenceDiagonal`,
  `PreconvergenceApproachSpace.isApproach_iff_isAdherenceDiagonal`:
  adherence-diagonal axiom and equivalence with approach spaces.
- `PreconvergenceApproachSpace.isContraction_indicator_iff`,
  `PreconvergenceApproachSpace.principalAdherence_eq_indicator_of_isClosed_reflection`:
  contraction characterization of indicator functions into $[0, \infty]$.
- `PreconvergenceApproachSpace.exists_ultrafilter_approach_eq_adherence`,
  `PreconvergenceApproachSpace.adherence_filter_le_iff_exists_ultrafilter`,
  `PreconvergenceApproachSpace.tower`, `PreconvergenceApproachSpace.adherence_tower_eq`:
  ultrafilter attainment of filter adherence and tower adherence duality in pre-approach spaces.
- `PreconvergenceApproachSpace.adherence_reflection_eq`,
  `PreconvergenceApproachSpace.adherence_reflection_filter_subset`,
  `PreconvergenceApproachSpace.adherence_coreflection_subset`,
  `PreconvergenceApproachSpace.adherence_coreflection_eq`,
  `PreconvergenceApproachSpace.adherence_coreflection_filter_eq`,
  `PreconvergenceApproachSpace.adherence_reflection_principal`,
  `PreconvergenceApproachSpace.adherence_coreflection_principal`,
  `PreconvergenceApproachSpace.isClosed_reflection_iff_forall_thickening_eq`,
  `PreconvergenceApproachSpace.isClosed_coreflection_iff_thickening_zero_eq`,
  `PreconvergenceApproachSpace.isClosed_coreflection_of_isClosed_reflection`:
  adherence and closedness in the $\mathbf{Conv}$-reflection and $\mathbf{Conv}$-coreflection.
- `PreconvergenceApproachSpace.thickening_adherence_lt_subset`,
  `PreconvergenceApproachSpace.thickening_adherence_le_subset`:
  thickening inclusions for strict and non-strict adherence sublevel sets in approach spaces.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace PreconvergenceApproachSpace

universe u

section Indicator

variable {X : Type u}

/-- Extended-real indicator function $\chi_A : X \to [0, \infty]$ taking value $0$ on $A$ and
$\infty$ outside $A$. -/
@[expose] noncomputable def indicator (A : Set X) (x : X) : ℝ≥0∞ := by
  classical exact if x ∈ A then 0 else ⊤

/-- Definitional unfolding of `PreconvergenceApproachSpace.indicator`. -/
lemma indicator_def (A : Set X) :
    indicator A = fun x ↦ by classical exact if x ∈ A then 0 else ⊤ :=
  rfl

/-- Evaluation of `PreconvergenceApproachSpace.indicator` at a point belonging to `A`. -/
@[simp]
lemma indicator_apply_of_mem {A : Set X} {x : X} (hx : x ∈ A) :
    indicator A x = 0 := by
  classical
  change (if x ∈ A then (0 : ℝ≥0∞) else ⊤) = 0
  simp [hx]

/-- Evaluation of `PreconvergenceApproachSpace.indicator` at a point not belonging to `A`. -/
@[simp]
lemma indicator_apply_of_notMem {A : Set X} {x : X} (hx : x ∉ A) :
    indicator A x = ⊤ := by
  classical
  change (if x ∈ A then (0 : ℝ≥0∞) else ⊤) = ⊤
  simp [hx]

end Indicator

section AdherenceAndThickening

variable {X : Type u} [PreconvergenceApproachSpace X]

/-- Quantitative adherence $\alpha(\mathcal{F})(x) = \bigwedge_{\mathcal{G} \# \mathcal{F}}
\lambda(\mathcal{G})(x)$ of a set family $\mathcal{F} \subseteq \mathcal{P}(X)$ at $x \in X$. -/
@[expose] noncomputable def adherence (F : Set (Set X)) (x : X) : ℝ≥0∞ :=
  ⨅ (G : Filter X) (_ : Set.Meshes G.sets F), approach G x

/-- Definitional unfolding of `PreconvergenceApproachSpace.adherence`. -/
lemma adherence_def (F : Set (Set X)) (x : X) :
    adherence F x = ⨅ (G : Filter X) (_ : Set.Meshes G.sets F), approach G x :=
  rfl

/-- Monotonicity of `PreconvergenceApproachSpace.adherence` with respect to set-family
inclusion: if $\mathcal{F}_1 \subseteq \mathcal{F}_2$, then
$\alpha(\mathcal{F}_1) \le \alpha(\mathcal{F}_2)$. -/
lemma adherence_mono_family {F₁ F₂ : Set (Set X)} (h : F₁ ⊆ F₂) :
    adherence F₁ ≤ adherence F₂ := fun x ↦ by
  rw [adherence_def, adherence_def]
  exact le_iInf₂ fun G hG ↦ iInf₂_le G fun S hS ↦ Set.grill_antitone h (hG hS)

/-- Ultrafilter infimum representation of `PreconvergenceApproachSpace.adherence` for a filter
$\mathcal{F}$: $\alpha(\mathcal{F})(x) = \bigwedge_{\mathcal{U} \le \mathcal{F}}
\lambda(\mathcal{U})(x)$. -/
theorem adherence_filter_eq_iInf_ultrafilter (F : Filter X) (x : X) :
    adherence F.sets x =
      ⨅ U : Ultrafilter X, ⨅ (_ : (U : Filter X) ≤ F), approach (U : Filter X) x := by
  rw [adherence_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun U hUF ↦ iInf₂_le (U : Filter X) ?_
    exact fun S hS T hT ↦ Filter.nonempty_of_mem (Filter.inter_mem hS (hUF hT))
  · refine le_iInf₂ fun G hG ↦ ?_
    have hne : (G ⊓ F).NeBot := Filter.inf_neBot_iff.mpr fun {S} hS {T} hT ↦ hG hS T hT
    rcases Ultrafilter.exists_le (G ⊓ F) with ⟨U, hU⟩
    exact (iInf₂_le U (hU.trans inf_le_right)).trans
      (approach_le_approach (hU.trans inf_le_left) x)

/-- Principal adherence $a(A)(x) = \alpha(\{A\})(x)$ of a subset $A \subseteq X$ at
$x \in X$. -/
@[expose] noncomputable def principalAdherence (A : Set X) (x : X) : ℝ≥0∞ :=
  adherence {A} x

/-- Definitional unfolding of `PreconvergenceApproachSpace.principalAdherence`. -/
lemma principalAdherence_def (A : Set X) (x : X) :
    principalAdherence A x = adherence {A} x :=
  rfl

/-- Grill infimum characterization of `PreconvergenceApproachSpace.principalAdherence`:
$a(A)(x) = \bigwedge_{A \in \mathcal{G}^\#} \lambda(\mathcal{G})(x)$. -/
lemma principalAdherence_eq_iInf_mem_grill (A : Set X) (x : X) :
    principalAdherence A x = ⨅ (G : Filter X) (_ : A ∈ G.grill), approach G x := by
  rw [principalAdherence_def, adherence_def]
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun G hA ↦
      iInf₂_le (f := fun H (_ : Set.Meshes H.sets {A}) ↦ approach H x) G
        (Set.meshes_filter_iff.mpr (Set.singleton_subset_iff.mpr hA))
  · exact le_iInf₂ fun G hG ↦
      iInf₂_le (f := fun H (_ : A ∈ H.grill) ↦ approach H x) G
        (Set.singleton_subset_iff.mp (Set.meshes_filter_iff.mp hG))

/-- Ultrafilter infimum characterization of `PreconvergenceApproachSpace.principalAdherence`:
$a(A)(x) = \bigwedge_{A \in \mathcal{U}} \lambda(\mathcal{U})(x)$. -/
theorem principalAdherence_eq_iInf_ultrafilter (A : Set X) (x : X) :
    principalAdherence A x =
      ⨅ (U : Ultrafilter X) (_ : A ∈ U), approach (U : Filter X) x := by
  rw [principalAdherence_eq_iInf_mem_grill]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun U hAU ↦ iInf₂_le (U : Filter X) ?_
    exact fun S hS ↦ Filter.nonempty_of_mem (Filter.inter_mem hS hAU)
  · refine le_iInf₂ fun G hAG ↦ ?_
    have hne : (G ⊓ 𝓟 A).NeBot := Filter.mem_grill_iff_inf_principal_neBot.mp hAG
    rcases Ultrafilter.exists_le (G ⊓ 𝓟 A) with ⟨U, hU⟩
    have hAU : A ∈ U := Filter.le_principal_iff.mp (hU.trans inf_le_right)
    exact (iInf₂_le U hAU).trans (approach_le_approach (hU.trans inf_le_left) x)

/-- Antitonicity of `PreconvergenceApproachSpace.principalAdherence` with respect to subset
inclusion: if $A \subseteq B$, then $a(B) \le a(A)$. -/
lemma principalAdherence_anti {A B : Set X} (hAB : A ⊆ B) :
    principalAdherence B ≤ principalAdherence A := fun x ↦ by
  rw [principalAdherence_eq_iInf_mem_grill, principalAdherence_eq_iInf_mem_grill]
  exact le_iInf₂ fun G hA ↦ iInf₂_le G (Filter.grill_mono_set hAB hA)

/-- Alias for `PreconvergenceApproachSpace.principalAdherence_anti`. -/
lemma principalAdherence_mono {A B : Set X} (hAB : A ⊆ B) :
    principalAdherence B ≤ principalAdherence A :=
  principalAdherence_anti hAB

/-- Principal adherence of the empty set is $\infty$ at every point. -/
@[simp]
lemma principalAdherence_empty (x : X) :
    principalAdherence (∅ : Set X) x = ⊤ := by
  rw [principalAdherence_eq_iInf_mem_grill]
  refine le_antisymm le_top (le_iInf₂ fun G hG ↦ ?_)
  rcases hG Set.univ Filter.univ_mem with ⟨_, _, h⟩
  exact False.elim h

/-- Principal adherence of a singleton $\{x\}$ at $x$ equals the convergence distance of `pure x`
at $x$: $a(\{x\})(x) = \lambda(\dot{x})(x)$. -/
lemma principalAdherence_singleton_self (x : X) :
    principalAdherence {x} x = approach (pure x) x := by
  rw [principalAdherence_eq_iInf_mem_grill]
  refine le_antisymm (iInf₂_le (pure x) fun S hS ↦ ⟨x, hS, rfl⟩) (le_iInf₂ fun G hG ↦ ?_)
  refine approach_le_approach (fun S hS ↦ ?_) x
  rcases hG S hS with ⟨y, hyS, hyx⟩
  exact Set.mem_singleton_iff.mp hyx ▸ hyS

/-- Principal adherence turns binary unions into binary infima:
$a(A \cup B)(x) = a(A)(x) \wedge a(B)(x)$. -/
lemma principalAdherence_union (A B : Set X) (x : X) :
    principalAdherence (A ∪ B) x = principalAdherence A x ⊓ principalAdherence B x := by
  refine le_antisymm
    (le_inf (principalAdherence_anti Set.subset_union_left x)
      (principalAdherence_anti Set.subset_union_right x)) ?_
  rw [principalAdherence_eq_iInf_mem_grill, principalAdherence_eq_iInf_mem_grill,
    principalAdherence_eq_iInf_mem_grill]
  refine le_iInf₂ fun G hG ↦ ?_
  rcases Filter.union_mem_grill_iff.mp hG with hA | hB
  · exact inf_le_of_left_le (iInf₂_le G hA)
  · exact inf_le_of_right_le (iInf₂_le G hB)

/-- Adherence of the principal filter `𝓟 A` coincides with the principal adherence $a(A)$. -/
lemma adherence_principal_sets (A : Set X) (x : X) :
    adherence (𝓟 A).sets x = principalAdherence A x := by
  rw [adherence_def, principalAdherence_eq_iInf_mem_grill]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun G hAG ↦ iInf₂_le G ?_
    rw [Set.meshes_filter_iff]
    intro S hS
    exact Filter.grill_mono_set (Filter.mem_principal.mp hS) hAG
  · refine le_iInf₂ fun G hG ↦ iInf₂_le G ?_
    exact (Set.meshes_filter_iff.mp hG) (Filter.mem_principal_self A)

/-- Quantitative $\varepsilon$-thickening $A^{(\varepsilon)} = \{x \in X \mid a(A)(x) \le
\varepsilon\}$ of a subset $A \subseteq X$ at radius $\varepsilon \in [0, \infty]$. -/
@[expose] def thickening (A : Set X) (ε : ℝ≥0∞) : Set X :=
  {x : X | principalAdherence A x ≤ ε}

/-- Definitional unfolding of `PreconvergenceApproachSpace.thickening`. -/
lemma thickening_def (A : Set X) (ε : ℝ≥0∞) :
    thickening A ε = {x : X | principalAdherence A x ≤ ε} :=
  rfl

/-- Membership characterization for `PreconvergenceApproachSpace.thickening`. -/
@[simp, grind =]
lemma mem_thickening_iff {A : Set X} {ε : ℝ≥0∞} {x : X} :
    x ∈ thickening A ε ↔ principalAdherence A x ≤ ε :=
  Iff.rfl

/-- Monotonicity of `PreconvergenceApproachSpace.thickening` with respect to the subset
argument: if $A \subseteq B$, then $A^{(\varepsilon)} \subseteq B^{(\varepsilon)}$. -/
lemma thickening_mono_set {A B : Set X} (hAB : A ⊆ B) (ε : ℝ≥0∞) :
    thickening A ε ⊆ thickening B ε := fun _ hx ↦
  (principalAdherence_mono hAB _).trans hx

/-- Monotonicity of `PreconvergenceApproachSpace.thickening` with respect to the radius:
if $\varepsilon_1 \le \varepsilon_2$, then $A^{(\varepsilon_1)} \subseteq A^{(\varepsilon_2)}$. -/
lemma thickening_mono_radius (A : Set X) {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    thickening A ε₁ ⊆ thickening A ε₂ := fun _ hx ↦
  hx.trans hε

end AdherenceAndThickening

section CenteredAndPreApproach

variable {X : Type u} [PreconvergenceApproachSpace X]

/-- A preconvergence approach space `X` is centered if and only if $a(A)(x) \le \chi_A(x)$ for
every subset $A \subseteq X$ and point $x \in X$. -/
theorem isCentered_iff_principalAdherence_le_indicator :
    IsCentered X ↔ ∀ (A : Set X) (x : X), principalAdherence A x ≤ indicator A x := by
  refine ⟨fun h A x ↦ ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · by_cases hx : x ∈ A
    · rw [indicator_apply_of_mem hx, principalAdherence_eq_iInf_mem_grill]
      refine le_trans (iInf₂_le (pure x) fun S hS ↦ ⟨x, hS, hx⟩) ?_
      rw [h.approach_pure]
    · rw [indicator_apply_of_notMem hx]
      exact le_top
  · have hle : principalAdherence {x} x ≤ 0 := by
      simpa using h {x} x
    rw [principalAdherence_singleton_self] at hle
    exact le_antisymm hle bot_le

/-- A preconvergence approach space `X` is centered if and only if $A \subseteq A^{(\varepsilon)}$
for every subset $A \subseteq X$ and every $\varepsilon \in [0, \infty]$. -/
theorem isCentered_iff_forall_subset_thickening :
    IsCentered X ↔ ∀ (A : Set X) (ε : ℝ≥0∞), A ⊆ thickening A ε := by
  rw [isCentered_iff_principalAdherence_le_indicator]
  refine ⟨fun h A ε x hx ↦ ?_, fun h A x ↦ ?_⟩
  · have h0 : principalAdherence A x ≤ 0 := by
      simpa [hx] using h A x
    exact h0.trans bot_le
  · by_cases hx : x ∈ A
    · rw [indicator_apply_of_mem hx]
      exact h A 0 hx
    · rw [indicator_apply_of_notMem hx]
      exact le_top

/-- A preconvergence approach space `X` is centered if and only if $A \subseteq A^{(0)}$ for
every subset $A \subseteq X$. -/
theorem isCentered_iff_forall_subset_thickening_zero :
    IsCentered X ↔ ∀ A : Set X, A ⊆ thickening A 0 := by
  rw [isCentered_iff_forall_subset_thickening]
  exact ⟨fun h A ↦ h A 0, fun h A ε ↦ (h A).trans (thickening_mono_radius A bot_le)⟩

/-- A preconvergence approach space `X` is precentered if and only if
$A \subseteq \bigcup_{\varepsilon < \infty} A^{(\varepsilon)}$ for every subset
$A \subseteq X$. -/
theorem isPrecentered_iff_subset_iUnion_thickening :
    IsPrecentered X ↔ ∀ A : Set X, A ⊆ ⋃ ε < (⊤ : ℝ≥0∞), thickening A ε := by
  refine ⟨fun h A x hx ↦ ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · have hle : principalAdherence A x ≤ approach (pure x) x := by
      rw [← principalAdherence_singleton_self]
      exact principalAdherence_mono (Set.singleton_subset_iff.mpr hx) x
    have hlt : principalAdherence A x < ⊤ := hle.trans_lt (h.approach_pure_lt_top x)
    exact Set.mem_iUnion₂.mpr ⟨principalAdherence A x, hlt, mem_thickening_iff.mpr le_rfl⟩
  · rcases Set.mem_iUnion₂.mp (h {x} rfl) with ⟨ε, hεtop, hxε⟩
    rw [← principalAdherence_singleton_self]
    exact lt_of_le_of_lt hxε hεtop

/-- In a pre-approach space `X`, filter convergence distance is determined by principal
adherence over the filter grill:
$\lambda(\mathcal{F})(x) = \bigvee_{A \in \mathcal{F}^\#} a(A)(x)$. -/
theorem approach_eq_iSup_principalAdherence [IsPreApproach X] (F : Filter X) (x : X) :
    approach F x = ⨆ A ∈ F.grill, principalAdherence A x := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun β hβ ↦ ?_
    let D : Set (Filter X) := {G : Filter X | approach G x ≤ β}
    have hle : F ≤ sSup D := by
      intro S hS
      by_contra hSF
      have hSc : Sᶜ ∈ F.grill := by
        simpa using Filter.mem_grill_iff_compl_notMem.mpr (by simpa using hSF)
      have hlt : principalAdherence Sᶜ x < β :=
        lt_of_le_of_lt (le_iSup₂_of_le Sᶜ hSc le_rfl) hβ
      have hex : ∃ G : Filter X, Sᶜ ∈ G.grill ∧ approach G x < β := by
        by_contra hall
        push Not at hall
        exact not_le_of_gt hlt
          (by rw [principalAdherence_eq_iInf_mem_grill]; exact le_iInf₂ hall)
      rcases hex with ⟨G, hScG, hGβ⟩
      have hnotS : S ∉ G := by
        have h1 : Sᶜᶜ ∉ G := Filter.mem_grill_iff_compl_notMem.mp hScG
        simpa using h1
      exact hnotS (Filter.mem_sSup.mp hS G hGβ.le)
    calc
      approach F x ≤ approach (sSup D) x := approach_le_approach hle x
      _ = ⨆ G ∈ D, approach G x := approach_sSup D x
      _ ≤ β := iSup₂_le fun _ hG ↦ hG
  · refine iSup₂_le fun A hAF ↦ ?_
    rw [principalAdherence_eq_iInf_mem_grill]
    exact iInf₂_le F hAF

/-- In a pre-approach space `X`, the adherence of a filter $\mathcal{F}$ equals the supremum of
principal adherences over members of $\mathcal{F}$:
$\alpha(\mathcal{F})(x) = \bigvee_{S \in \mathcal{F}} a(S)(x)$. -/
theorem adherence_filter_eq_iSup_principalAdherence [IsPreApproach X] (F : Filter X) (x : X) :
    adherence F.sets x = ⨆ S ∈ F, principalAdherence S x := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun β hβ ↦ ?_
    let D : Set (Filter X) := {G : Filter X | approach G x ≤ β}
    have hmesh : Set.Meshes (sSup D).sets F.sets := by
      rw [Set.meshes_filter_iff]
      intro S hSF
      have hlt : principalAdherence S x < β :=
        lt_of_le_of_lt (le_iSup₂_of_le S hSF le_rfl) hβ
      have hex : ∃ G : Filter X, S ∈ G.grill ∧ approach G x < β := by
        by_contra hall
        push Not at hall
        exact not_le_of_gt hlt
          (by rw [principalAdherence_eq_iInf_mem_grill]; exact le_iInf₂ hall)
      rcases hex with ⟨G, hSG, hGβ⟩
      exact Filter.grill_mono_filter (le_sSup (hGβ.le : G ∈ D)) hSG
    rw [adherence_def]
    calc
      ⨅ (G : Filter X) (_ : Set.Meshes G.sets F.sets), approach G x
          ≤ approach (sSup D) x := iInf₂_le (sSup D) hmesh
      _ = ⨆ G ∈ D, approach G x := approach_sSup D x
      _ ≤ β := iSup₂_le fun _ hG ↦ hG
  · refine iSup₂_le fun S hSF ↦ ?_
    rw [principalAdherence_eq_iInf_mem_grill, adherence_def]
    refine le_iInf₂ fun G hG ↦ iInf₂_le G ?_
    exact (Set.meshes_filter_iff.mp hG) hSF

end CenteredAndPreApproach

section AdherenceDiagonalAndContractions

variable {X : Type u} [PreconvergenceApproachSpace X]

variable (X) in
/-- A preconvergence approach space `X` satisfies *adherence-diagonality*
(`PreconvergenceApproachSpace.IsAdherenceDiagonal`) if
$a(A)(x) \le a(A^{(\varepsilon)})(x) + \varepsilon$ for every $A \subseteq X$,
$\varepsilon \in [0, \infty]$, and $x \in X$. -/
@[expose] def IsAdherenceDiagonal : Prop :=
  ∀ (A : Set X) (ε : ℝ≥0∞) (x : X),
    principalAdherence A x ≤ principalAdherence (thickening A ε) x + ε

/-- Unfolding characterization of `PreconvergenceApproachSpace.IsAdherenceDiagonal`. -/
lemma isAdherenceDiagonal_iff :
    IsAdherenceDiagonal X ↔
      ∀ (A : Set X) (ε : ℝ≥0∞) (x : X),
        principalAdherence A x ≤ principalAdherence (thickening A ε) x + ε :=
  Iff.rfl

private lemma isAdherenceDiagonal_of_approach_bind_le [IsCentered X]
    (hdiag : ∀ (F : Filter X) (G : X → Filter X) (x₀ : X),
      approach (F.bind G) x₀ ≤ approach F x₀ + ⨆ t : X, approach (G t) t) :
    IsAdherenceDiagonal X := by
  classical
  intro A ε x₀
  by_cases hε : ε = ⊤
  · subst hε
    rw [add_top]
    exact le_top
  by_cases ha : principalAdherence (thickening A ε) x₀ = ⊤
  · rw [ha, top_add]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  set δ₂ : ℝ≥0∞ := (δ : ℝ≥0∞) / 2
  have hδ₂ : 0 < δ₂ :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hδ).ne' (by norm_num)
  have hlt :
      principalAdherence (thickening A ε) x₀ < principalAdherence (thickening A ε) x₀ + δ₂ :=
    ENNReal.lt_add_right ha hδ₂.ne'
  have hexF : ∃ F : Filter X, thickening A ε ∈ F.grill ∧
      approach F x₀ < principalAdherence (thickening A ε) x₀ + δ₂ := by
    by_contra hall
    push Not at hall
    rw [principalAdherence_eq_iInf_mem_grill] at hall hlt
    exact not_le_of_gt hlt (le_iInf₂ hall)
  rcases hexF with ⟨F, hthickF, hFlt⟩
  have hG_ex : ∀ t : X, ∃ G : Filter X,
      (t ∈ thickening A ε → A ∈ G.grill) ∧ approach G t ≤ ε + δ₂ := by
    intro t
    by_cases ht : t ∈ thickening A ε
    · have htlt : principalAdherence A t < ε + δ₂ :=
        lt_of_le_of_lt ht (ENNReal.lt_add_right hε hδ₂.ne')
      have hexG : ∃ G : Filter X, A ∈ G.grill ∧ approach G t < ε + δ₂ := by
        by_contra hall
        push Not at hall
        exact not_le_of_gt htlt
          (by rw [principalAdherence_eq_iInf_mem_grill]; exact le_iInf₂ hall)
      rcases hexG with ⟨G, hAG, hGt⟩
      exact ⟨G, fun _ ↦ hAG, hGt.le⟩
    · refine ⟨pure t, fun h ↦ False.elim (ht h), ?_⟩
      rw [approach_pure]
      exact bot_le
  choose G hG_grill hG_le using hG_ex
  have hAbind : A ∈ (F.bind G).grill := by
    rw [Filter.mem_grill_iff_compl_notMem]
    intro hAc
    rcases Filter.mem_bind.mp hAc with ⟨T, hTF, hT⟩
    rcases hthickF T hTF with ⟨t, htT, htA⟩
    exact Filter.mem_grill_iff_compl_notMem.mp (hG_grill t htA) (hT t htT)
  calc
    principalAdherence A x₀ ≤ approach (F.bind G) x₀ := by
      rw [principalAdherence_eq_iInf_mem_grill]
      exact iInf₂_le (F.bind G) hAbind
    _ ≤ approach F x₀ + ⨆ t : X, approach (G t) t := hdiag F G x₀
    _ ≤ (principalAdherence (thickening A ε) x₀ + δ₂) + (ε + δ₂) :=
      add_le_add hFlt.le (iSup_le hG_le)
    _ = principalAdherence (thickening A ε) x₀ + ε + (δ₂ + δ₂) := by ac_rfl
    _ = principalAdherence (thickening A ε) x₀ + ε + (δ : ℝ≥0∞) := by
      rw [ENNReal.add_halves]

/-- Every approach space satisfies adherence-diagonality (`IsAdherenceDiagonal`). -/
theorem IsApproach.isAdherenceDiagonal [IsApproach X] : IsAdherenceDiagonal X :=
  isAdherenceDiagonal_of_approach_bind_le IsApproach.approach_bind_le

/-- A pre-approach space is an approach space if and only if it satisfies
adherence-diagonality (`IsAdherenceDiagonal`). -/
theorem isApproach_iff_isAdherenceDiagonal [IsPreApproach X] :
    IsApproach X ↔ IsAdherenceDiagonal X := by
  refine ⟨fun h ↦ h.isAdherenceDiagonal, fun hdiag ↦ ⟨fun F G x₀ ↦ ?_⟩⟩
  set ε : ℝ≥0∞ := ⨆ t : X, approach (G t) t
  rw [approach_eq_iSup_principalAdherence]
  refine iSup₂_le fun A hA ↦ ?_
  let H : Set X := {t : X | A ∈ (G t).grill}
  have hHF : H ∈ F.grill := by
    rw [Filter.mem_grill_iff_compl_notMem]
    intro hHc
    refine Filter.mem_grill_iff_compl_notMem.mp hA (Filter.mem_bind.mpr ⟨Hᶜ, hHc, fun t ht ↦ ?_⟩)
    exact by_contra fun hnot ↦ ht (Filter.mem_grill_iff_compl_notMem.mpr hnot)
  have hHsub : H ⊆ thickening A ε := by
    intro t ht
    rw [mem_thickening_iff, principalAdherence_eq_iInf_mem_grill]
    exact (iInf₂_le (G t) ht).trans (le_iSup (fun s ↦ approach (G s) s) t)
  have hthickF : thickening A ε ∈ F.grill := Filter.grill_mono_set hHsub hHF
  calc
    principalAdherence A x₀ ≤ principalAdherence (thickening A ε) x₀ + ε := hdiag A ε x₀
    _ ≤ approach F x₀ + ε := by
      refine add_le_add_left ?_ ε
      rw [principalAdherence_eq_iInf_mem_grill]
      exact iInf₂_le F hthickF

omit [PreconvergenceApproachSpace X] in
private lemma approach_map_indicator_of_mem {A : Set X} (F : Filter X) {x : X} (hx : x ∈ A) :
    approach (Filter.map (indicator A) F) (indicator A x) = 0 := by
  rw [indicator_apply_of_mem hx, ennreal_approach_eq]
  simp

omit [PreconvergenceApproachSpace X] in
private lemma approach_map_indicator_of_notMem_of_mem_grill {A : Set X} {F : Filter X}
    {x : X} (hx : x ∉ A) (hAF : A ∈ F.grill) :
    approach (Filter.map (indicator A) F) (indicator A x) = ⊤ := by
  rw [indicator_apply_of_notMem hx, ennreal_approach_eq]
  refine le_antisymm le_top ?_
  have h0 : ({0} : Set ℝ≥0∞) ∈ (Filter.map (indicator A) F).grill := by
    intro T hT
    rcases hAF ((indicator A) ⁻¹' T) hT with ⟨z, hzT, hzA⟩
    exact ⟨0, indicator_apply_of_mem hzA ▸ hzT, rfl⟩
  exact le_iSup₂_of_le ({0} : Set ℝ≥0∞) h0 (by simp)

omit [PreconvergenceApproachSpace X] in
private lemma approach_map_indicator_of_notMem_of_notMem_grill {A : Set X} {F : Filter X}
    {x : X} (hx : x ∉ A) (hAF : A ∉ F.grill) :
    approach (Filter.map (indicator A) F) (indicator A x) = 0 := by
  rw [indicator_apply_of_notMem hx, ennreal_approach_eq]
  refine le_antisymm (iSup₂_le fun B hB ↦ ?_) bot_le
  have hAc : Aᶜ ∈ F := by
    by_contra hnot
    exact hAF (Filter.mem_grill_iff_compl_notMem.mpr hnot)
  have htopF : ({⊤} : Set ℝ≥0∞) ∈ Filter.map (indicator A) F := by
    rw [Filter.mem_map]
    exact Filter.mem_of_superset hAc fun z hz ↦ by simp [indicator_apply_of_notMem hz]
  rcases hB {⊤} htopF with ⟨y, hytop, hyB⟩
  have htopB : (⊤ : ℝ≥0∞) ∈ B := Set.mem_singleton_iff.mp hytop ▸ hyB
  have hsSup : sSup B = ⊤ := le_antisymm le_top (le_sSup htopB)
  rw [hsSup, tsub_self]

/-- The indicator map $\chi_A : X \to [0, \infty]$ is a contraction if and only if $A$ is
closed in the $\mathbf{Conv}$-reflection $r(\lambda)$. -/
theorem isContraction_indicator_iff (A : Set X) :
    IsContraction (indicator A) ↔ FilterConvergence.IsClosed (reflection X) A := by
  refine ⟨fun hc F hAF x hx ↦ ?_, fun hcl F x ↦ ?_⟩
  · by_contra hxA
    have hle := hc F x
    rw [approach_map_indicator_of_notMem_of_mem_grill hxA hAF] at hle
    exact not_lt_of_ge hle hx
  · by_cases hxA : x ∈ A
    · rw [approach_map_indicator_of_mem F hxA]
      exact bot_le
    · by_cases hAF : A ∈ F.grill
      · rw [approach_map_indicator_of_notMem_of_mem_grill hxA hAF]
        refine le_of_not_gt fun hlt ↦ hxA (hcl hAF hlt)
      · rw [approach_map_indicator_of_notMem_of_notMem_grill hxA hAF]
        exact bot_le

/-- In a centered preconvergence approach space, every subset $A \subseteq X$ closed in the
$\mathbf{Conv}$-reflection satisfies $a(A) = \chi_A$. -/
theorem principalAdherence_eq_indicator_of_isClosed_reflection [IsCentered X] {A : Set X}
    (hA : FilterConvergence.IsClosed (reflection X) A) :
    principalAdherence A = indicator A := by
  ext x
  by_cases hx : x ∈ A
  · rw [indicator_apply_of_mem hx]
    have hle : principalAdherence A x ≤ 0 := by
      simpa [hx] using isCentered_iff_principalAdherence_le_indicator.mp inferInstance A x
    exact le_antisymm hle bot_le
  · rw [indicator_apply_of_notMem hx, principalAdherence_eq_iInf_mem_grill]
    refine le_antisymm le_top (le_iInf₂ fun G hAG ↦ ?_)
    exact le_of_not_gt fun hlt ↦ hx (hA hAG hlt)

end AdherenceDiagonalAndContractions

section UltrafiltersTowersAndReflections

variable {X : Type u} [PreconvergenceApproachSpace X]

/-- In a pre-approach space `X`, the quantitative adherence of any proper filter $\mathcal{F}$
at $x \in X$ is attained by an ultrafilter $\mathcal{U} \le \mathcal{F}$. -/
theorem exists_ultrafilter_approach_eq_adherence [IsPreApproach X] (F : Filter X) [NeBot F]
    (x : X) :
    ∃ U : Ultrafilter X, (U : Filter X) ≤ F ∧ approach (U : Filter X) x = adherence F.sets x := by
  set α : ℝ≥0∞ := adherence F.sets x
  by_cases hα : α = ⊤
  · rcases Ultrafilter.exists_le F with ⟨U, hUF⟩
    refine ⟨U, hUF, le_antisymm (hα ▸ le_top) ?_⟩
    dsimp only [α]
    rw [adherence_filter_eq_iInf_ultrafilter]
    exact iInf₂_le U hUF
  · let ℱ : Filter X :=
      { sets := {S : Set X | α < principalAdherence Sᶜ x}
        univ_sets := by simp [lt_top_iff_ne_top.mpr hα]
        sets_of_superset := fun {S T} hS hST ↦
          lt_of_lt_of_le hS (principalAdherence_mono (Set.compl_subset_compl.mpr hST) x)
        inter_sets := fun {S T} hS hT ↦ by
          change α < principalAdherence (S ∩ T)ᶜ x
          rw [Set.compl_inter, principalAdherence_union]
          exact lt_min hS hT }
    have hne : (ℱ ⊓ F).NeBot := by
      refine Filter.inf_neBot_iff.mpr fun {S} hS {T} hT ↦ ?_
      by_contra hemp
      have hdisj : Disjoint S T :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
      have hsub : T ⊆ Sᶜ := hdisj.subset_compl_left
      have hle1 : principalAdherence Sᶜ x ≤ principalAdherence T x :=
        principalAdherence_mono hsub x
      have hle2 : principalAdherence T x ≤ α := by
        dsimp only [α]
        rw [adherence_filter_eq_iSup_principalAdherence]
        exact le_iSup₂_of_le T hT le_rfl
      exact not_lt_of_ge (hle1.trans hle2) hS
    rcases Ultrafilter.exists_le (ℱ ⊓ F) with ⟨U, hU⟩
    have hUF : (U : Filter X) ≤ F := hU.trans inf_le_right
    have hUℱ : (U : Filter X) ≤ ℱ := hU.trans inf_le_left
    refine ⟨U, hUF, le_antisymm ?_ ?_⟩
    · rw [approach_eq_iSup_principalAdherence]
      refine iSup₂_le fun B hBU ↦ by_contra fun hgt ↦ ?_
      push Not at hgt
      have hBcℱ : Bᶜ ∈ ℱ := by
        change α < principalAdherence Bᶜᶜ x
        simpa using hgt
      exact Filter.mem_grill_iff_compl_notMem.mp hBU (hUℱ hBcℱ)
    · dsimp only [α]
      rw [adherence_filter_eq_iInf_ultrafilter]
      exact iInf₂_le U hUF

/-- In a pre-approach space `X`, $\alpha(\mathcal{F})(x) \le \alpha$ holds for a proper filter
$\mathcal{F}$ if and only if some ultrafilter $\mathcal{U} \le \mathcal{F}$ satisfies
$\lambda(\mathcal{U})(x) \le \alpha$. -/
theorem adherence_filter_le_iff_exists_ultrafilter [IsPreApproach X] (F : Filter X) [NeBot F]
    (x : X) (α : ℝ≥0∞) :
    adherence F.sets x ≤ α ↔
      ∃ U : Ultrafilter X, (U : Filter X) ≤ F ∧ approach (U : Filter X) x ≤ α := by
  refine ⟨fun h ↦ ?_, fun ⟨U, hUF, hU⟩ ↦ ?_⟩
  · rcases exists_ultrafilter_approach_eq_adherence F x with ⟨U, hUF, hU⟩
    exact ⟨U, hUF, hU.trans_le h⟩
  · rw [adherence_filter_eq_iInf_ultrafilter]
    exact (iInf₂_le U hUF).trans hU

variable (X) in
/-- The $\varepsilon$-tower limit operator $L_\varepsilon(\mathcal{F}) = \{x \in X \mid
\lambda(\mathcal{F})(x) \le \varepsilon\}$ at level $\varepsilon \in [0, \infty]$. -/
@[expose] def tower (ε : ℝ≥0∞) (F : Filter X) : Set X :=
  {x : X | approach F x ≤ ε}

variable (X) in
/-- Definitional unfolding of `PreconvergenceApproachSpace.tower`. -/
lemma tower_def (ε : ℝ≥0∞) (F : Filter X) :
    tower X ε F = {x : X | approach F x ≤ ε} :=
  rfl

/-- Membership characterization for `PreconvergenceApproachSpace.tower`. -/
@[simp, grind =]
lemma mem_tower_iff {ε : ℝ≥0∞} {F : Filter X} {x : X} :
    x ∈ tower X ε F ↔ approach F x ≤ ε :=
  Iff.rfl

/-- In a pre-approach space `X`, the sublevel set $\{x \in X \mid \alpha(\mathcal{F})(x) \le
\varepsilon\}$ of a proper filter $\mathcal{F}$ coincides with the filter adherence of
$\mathcal{F}$ with respect to the $\varepsilon$-tower limit operator `tower X ε`. -/
theorem adherence_tower_eq [IsPreApproach X] (ε : ℝ≥0∞) (F : Filter X) [NeBot F] :
    {x : X | adherence F.sets x ≤ ε} =
      ⋂ S ∈ F, FilterConvergence.adherence (tower X ε) S := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, FilterConvergence.mem_adherence_iff, mem_tower_iff]
  refine ⟨fun hx S hSF ↦ ?_, fun h ↦ ?_⟩
  · have hne : (𝓟 S).NeBot := Filter.principal_neBot_iff.mpr (Filter.nonempty_of_mem hSF)
    rcases exists_ultrafilter_approach_eq_adherence (𝓟 S) x with ⟨U, hUS, hU⟩
    refine ⟨(U : Filter X), fun T hT ↦ Filter.nonempty_of_mem
      (Filter.inter_mem hT (Filter.le_principal_iff.mp hUS)), ?_⟩
    rw [hU, adherence_principal_sets]
    have hle : principalAdherence S x ≤ adherence F.sets x := by
      rw [adherence_filter_eq_iSup_principalAdherence]
      exact le_iSup₂_of_le S hSF le_rfl
    exact hle.trans hx
  · rw [adherence_filter_eq_iSup_principalAdherence]
    refine iSup₂_le fun S hSF ↦ ?_
    rcases h S hSF with ⟨G, hSG, hGε⟩
    rw [principalAdherence_eq_iInf_mem_grill]
    exact (iInf₂_le G hSG).trans hGε

/-- Adherence of a subset $A \subseteq X$ under the $\mathbf{Conv}$-reflection $r(\lambda)$
equals $\{x \in X \mid a(A)(x) < \infty\}$. -/
theorem adherence_reflection_eq (A : Set X) :
    FilterConvergence.adherence (reflection X) A = {x : X | principalAdherence A x < ⊤} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨G, hAG, hxG⟩
    rw [Set.mem_ofPred_eq, principalAdherence_eq_iInf_mem_grill]
    exact lt_of_le_of_lt (iInf₂_le G hAG) hxG
  · intro x hx
    by_contra hnot
    simp only [FilterConvergence.mem_adherence_iff, mem_reflection_iff, not_exists, not_and,
      not_lt, top_le_iff] at hnot
    have htop : principalAdherence A x = ⊤ := by
      rw [principalAdherence_eq_iInf_mem_grill]
      exact le_antisymm le_top (le_iInf₂ fun G hAG ↦ (hnot G hAG).ge)
    exact ne_of_lt hx htop

/-- For every filter $\mathcal{F}$ on $X$, $\{x \in X \mid \alpha(\mathcal{F})(x) < \infty\}$
is contained in the filter adherence of $\mathcal{F}$ under $r(\lambda)$. -/
theorem adherence_reflection_filter_subset (F : Filter X) :
    {x : X | adherence F.sets x < ⊤} ⊆
      ⋂ S ∈ F, FilterConvergence.adherence (reflection X) S := by
  intro x hx
  simp only [Set.mem_iInter, FilterConvergence.mem_adherence_iff, mem_reflection_iff]
  intro S hSF
  by_contra hnot
  simp only [not_exists, not_and, not_lt, top_le_iff] at hnot
  have htop : adherence F.sets x = ⊤ := by
    rw [adherence_def]
    refine le_antisymm le_top (le_iInf₂ fun G hG ↦ ?_)
    exact (hnot G ((Set.meshes_filter_iff.mp hG) hSF)).ge
  exact ne_of_lt hx htop

/-- Adherence of a subset $A \subseteq X$ under the $\mathbf{Conv}$-coreflection $c(\lambda)$
is contained in $\{x \in X \mid a(A)(x) = 0\}$. -/
theorem adherence_coreflection_subset (A : Set X) :
    FilterConvergence.adherence (coreflection X) A ⊆ {x : X | principalAdherence A x = 0} := by
  rintro x ⟨G, hAG, hxG⟩
  rw [Set.mem_ofPred_eq, principalAdherence_eq_iInf_mem_grill]
  exact le_antisymm ((iInf₂_le G hAG).trans hxG.le) bot_le

/-- In a pre-approach space `X`, adherence of a subset $A \subseteq X$ under the
$\mathbf{Conv}$-coreflection $c(\lambda)$ equals $\{x \in X \mid a(A)(x) = 0\}$. -/
theorem adherence_coreflection_eq [IsPreApproach X] (A : Set X) :
    FilterConvergence.adherence (coreflection X) A = {x : X | principalAdherence A x = 0} := by
  refine Set.Subset.antisymm (adherence_coreflection_subset A) fun x hx ↦ ?_
  by_cases hA : A = ∅
  · subst hA
    simp at hx
  · have hne : (𝓟 A).NeBot :=
      Filter.principal_neBot_iff.mpr (Set.nonempty_iff_ne_empty.mpr hA)
    rcases exists_ultrafilter_approach_eq_adherence (𝓟 A) x with ⟨U, hUA, hU⟩
    refine ⟨(U : Filter X), fun T hT ↦ Filter.nonempty_of_mem
      (Filter.inter_mem hT (Filter.le_principal_iff.mp hUA)), ?_⟩
    rw [mem_coreflection_iff, hU, adherence_principal_sets]
    exact hx

/-- In a pre-approach space `X`, the filter adherence of $\mathcal{F}$ under the
$\mathbf{Conv}$-coreflection $c(\lambda)$ equals $\{x \in X \mid \alpha(\mathcal{F})(x) = 0\}$. -/
theorem adherence_coreflection_filter_eq [IsPreApproach X] (F : Filter X) :
    (⋂ S ∈ F, FilterConvergence.adherence (coreflection X) S) =
      {x : X | adherence F.sets x = 0} := by
  ext x
  simp only [Set.mem_iInter, adherence_coreflection_eq, Set.mem_ofPred_eq,
    adherence_filter_eq_iSup_principalAdherence, ENNReal.iSup_eq_zero]

/-- Adherence of $A \subseteq X$ under the $\mathbf{Conv}$-reflection $r(\lambda)$ equals the
union of all finite-radius thickenings $\bigcup_{\varepsilon < \infty} A^{(\varepsilon)}$. -/
theorem adherence_reflection_principal (A : Set X) :
    FilterConvergence.adherence (reflection X) A = ⋃ ε < (⊤ : ℝ≥0∞), thickening A ε := by
  rw [adherence_reflection_eq]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, mem_thickening_iff]
  exact ⟨fun h ↦ ⟨principalAdherence A x, h, le_rfl⟩, fun ⟨ε, hε, hle⟩ ↦ lt_of_le_of_lt hle hε⟩

/-- In a pre-approach space `X`, adherence of $A \subseteq X$ under the
$\mathbf{Conv}$-coreflection $c(\lambda)$ equals the zero-thickening $A^{(0)}$. -/
theorem adherence_coreflection_principal [IsPreApproach X] (A : Set X) :
    FilterConvergence.adherence (coreflection X) A = thickening A 0 := by
  rw [adherence_coreflection_eq]
  ext x
  simp only [Set.mem_ofPred_eq, mem_thickening_iff, nonpos_iff_eq_zero]

/-- In a centered preconvergence approach space `X`, a subset $A \subseteq X$ is closed in
$r(\lambda)$ if and only if $A^{(\varepsilon)} = A$ for every $\varepsilon < \infty$. -/
theorem isClosed_reflection_iff_forall_thickening_eq [IsCentered X] (A : Set X) :
    FilterConvergence.IsClosed (reflection X) A ↔ ∀ ε < (⊤ : ℝ≥0∞), thickening A ε = A := by
  rw [FilterConvergence.isClosed_iff_adherence_subset, adherence_reflection_principal,
    Set.iUnion₂_subset_iff]
  refine ⟨fun h ε hε ↦ Set.Subset.antisymm (h ε hε) ?_, fun h ε hε ↦ (h ε hε).subset⟩
  exact isCentered_iff_forall_subset_thickening.mp inferInstance A ε

/-- In a pre-approach space `X`, a subset $A \subseteq X$ is closed in $c(\lambda)$ if and
only if $A^{(0)} = A$. -/
theorem isClosed_coreflection_iff_thickening_zero_eq [IsPreApproach X] (A : Set X) :
    FilterConvergence.IsClosed (coreflection X) A ↔ thickening A 0 = A := by
  rw [FilterConvergence.isClosed_iff_adherence_subset, adherence_coreflection_principal]
  refine ⟨fun h ↦ Set.Subset.antisymm h ?_, fun h ↦ h.subset⟩
  exact isCentered_iff_forall_subset_thickening_zero.mp inferInstance A

/-- Every subset closed in the $\mathbf{Conv}$-reflection $r(\lambda)$ is closed in the
$\mathbf{Conv}$-coreflection $c(\lambda)$. -/
lemma isClosed_coreflection_of_isClosed_reflection {A : Set X}
    (hA : FilterConvergence.IsClosed (reflection X) A) :
    FilterConvergence.IsClosed (coreflection X) A :=
  fun _ hAF _ hx ↦ hA hAF (isFiner_coreflection_reflection X _ hx)

/-- Monotonicity of thickening from the strict adherence sublevel set
$\{x \in X \mid \alpha(\mathcal{F})(x) < \varepsilon\}$ to the non-strict sublevel set
$\{x \in X \mid \alpha(\mathcal{F})(x) \le \varepsilon\}$. -/
lemma thickening_adherence_lt_subset (F : Filter X) (ε α : ℝ≥0∞) :
    thickening {x : X | adherence F.sets x < ε} α ⊆
      thickening {x : X | adherence F.sets x ≤ ε} α :=
  thickening_mono_set (fun _ hx ↦ show adherence F.sets _ ≤ ε from le_of_lt hx) α

/-- In an approach space `X`, the $\alpha$-thickening of the adherence sublevel set
$\{x \in X \mid \alpha(\mathcal{F})(x) \le \varepsilon\}$ is contained in the
$(\varepsilon + \alpha)$-sublevel set $\{x \in X \mid \alpha(\mathcal{F})(x) \le
\varepsilon + \alpha\}$. -/
theorem thickening_adherence_le_subset [IsApproach X] (F : Filter X) (ε α : ℝ≥0∞) :
    thickening {x : X | adherence F.sets x ≤ ε} α ⊆
      {x : X | adherence F.sets x ≤ ε + α} := by
  intro x₀ hx₀
  rw [Set.mem_ofPred_eq, adherence_filter_eq_iSup_principalAdherence]
  refine iSup₂_le fun S hSF ↦ ?_
  have hsub : {x : X | adherence F.sets x ≤ ε} ⊆ thickening S ε := by
    intro y hy
    rw [mem_thickening_iff]
    rw [Set.mem_ofPred_eq, adherence_filter_eq_iSup_principalAdherence] at hy
    exact (le_iSup₂_of_le S hSF le_rfl).trans hy
  calc
    principalAdherence S x₀ ≤ principalAdherence (thickening S ε) x₀ + ε :=
      IsApproach.isAdherenceDiagonal S ε x₀
    _ ≤ principalAdherence {x : X | adherence F.sets x ≤ ε} x₀ + ε :=
      add_le_add_left (principalAdherence_mono hsub x₀) ε
    _ ≤ α + ε := add_le_add_left hx₀ ε
    _ = ε + α := add_comm α ε

end UltrafiltersTowersAndReflections

end PreconvergenceApproachSpace
