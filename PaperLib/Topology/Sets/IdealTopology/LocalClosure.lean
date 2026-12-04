module

public import PaperLib.Topology.Sets.IdealTopology.LocalFunction
public import PaperLib.Topology.Sets.IdealTopology.ThetaOpen

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Local Closure Functions and Associated Topologies

This module develops the Al-Omari--Noiri local closure function
`PaperLib.TopologicalSpace.localClosureFn` ($\Gamma_{(\tau, \mathcal{I})}$), its complementary
operator `PaperLib.TopologicalSpace.psiGamma` ($\psi_\Gamma$), the associated topologies
`PaperLib.TopologicalSpace.sigmaTopology` ($\sigma(\mathcal{I})$) and
`PaperLib.TopologicalSpace.sigmaZeroTopology` ($\sigma_0(\mathcal{I})$), their fundamental order
comparisons with $\tau_\theta$ and $\tau^*(\mathcal{I})$, and explicit separation witnesses:

1. **Local closure function (`PaperLib.TopologicalSpace.localClosureFn`)**: defines
   $\Gamma_{(\tau, \mathcal{I})}(A) = \{x \in X \mid \forall U \in \tau(x),\, A \cap \overline{U}
   \notin \mathcal{I}\}$ and proves monotonicity, ideal antitonicity, $A^* \subseteq \Gamma(A) =
   \overline{\Gamma(A)} \subseteq \mathrm{Cl}_\theta(A)$, finite-union additivity, ideal
   invariance, extremal evaluations at $\bot$ and $\top$, and equality $\Gamma = (\cdot)^*$ on
   regular spaces.
2. **Complementary operator $\psi_\Gamma$ (`PaperLib.TopologicalSpace.psiGamma`)**: defines
   $\psi_\Gamma(A) = (\Gamma(A^c))^c$, proves $\psi_\Gamma(A)$ is $\tau$-open and equals
   $\{x \in X \mid \exists U \in \tau(x),\, \overline{U} \setminus A \in \mathcal{I}\}$, finite
   intersection preservation, ideal invariance, comparison chain
   $\mathrm{Int}_\theta(A) \subseteq \mathrm{Int}_\theta^{\mathrm{V}}(A) \subseteq \psi_\Gamma(A)
   \subseteq (A^{c *})^c$, and regular-space simplification.
3. **Topologies $\sigma(\mathcal{I})$ and $\sigma_0(\mathcal{I})$**: proves the open-set
   intersection lemma $\mathrm{Int}(\overline{U \cap V}) = \mathrm{Int}(\overline{U}) \cap
   \mathrm{Int}(\overline{V})$, constructs `sigmaTopology` and `sigmaZeroTopology`, proves
   $\tau_\theta \subseteq \sigma(\mathcal{I}) \subseteq \sigma_0(\mathcal{I})$ and
   $\sigma(\mathcal{I}) \subseteq \tau^*(\mathcal{I})$, and proves $\sigma(\mathcal{I}) =
   \tau^*(\mathcal{I})$ on regular spaces.
4. **Non-idempotence and separation witnesses**: exhibits both strict inclusions
   $\Gamma(\Gamma(A)) \subsetneq \Gamma(A)$ (on Euclidean $\mathbb{R}$ with
   `PaperLib.Order.Ideal.finite ℝ`) and $\Gamma(A) \subsetneq \Gamma(\Gamma(A))$ (both with
   $\bot$ on a 3-point non-regular space and with a nontrivial proper principal ideal on a 4-point
   space), as well as $\sigma_0(\bot) \not\subseteq \tau^*(\bot)$ on Euclidean $\mathbb{R}$.

## Main declarations

- `PaperLib.TopologicalSpace.localClosureFn`, `PaperLib.TopologicalSpace.localClosureFn_def`,
  `PaperLib.TopologicalSpace.mem_localClosureFn_iff`,
  `PaperLib.TopologicalSpace.localClosureFn_empty`,
  `PaperLib.TopologicalSpace.localClosureFn_mono`,
  `PaperLib.TopologicalSpace.localClosureFn_antitone_ideal`,
  `PaperLib.TopologicalSpace.localFunction_subset_localClosureFn`,
  `PaperLib.TopologicalSpace.isClosed_localClosureFn`,
  `PaperLib.TopologicalSpace.closure_localClosureFn_eq`,
  `PaperLib.TopologicalSpace.localClosureFn_subset_thetaClosure`,
  `PaperLib.TopologicalSpace.localClosureFn_union`,
  `PaperLib.TopologicalSpace.localClosureFn_mem_eq_empty`,
  `PaperLib.TopologicalSpace.localClosureFn_union_of_mem`,
  `PaperLib.TopologicalSpace.localClosureFn_sdiff_of_mem`,
  `PaperLib.TopologicalSpace.localClosureFn_bot`, `PaperLib.TopologicalSpace.localClosureFn_top`,
  `PaperLib.TopologicalSpace.localClosureFn_eq_localFunction`.
- `PaperLib.TopologicalSpace.psiGamma`, `PaperLib.TopologicalSpace.psiGamma_def`,
  `PaperLib.TopologicalSpace.mem_psiGamma_iff`, `PaperLib.TopologicalSpace.psiGamma_eq_sUnion`,
  `PaperLib.TopologicalSpace.isOpen_psiGamma`, `PaperLib.TopologicalSpace.interior_psiGamma_eq`,
  `PaperLib.TopologicalSpace.psiGamma_univ`, `PaperLib.TopologicalSpace.psiGamma_mono`,
  `PaperLib.TopologicalSpace.psiGamma_mono_ideal`, `PaperLib.TopologicalSpace.psiGamma_inter`,
  `PaperLib.TopologicalSpace.psiGamma_union_of_mem`,
  `PaperLib.TopologicalSpace.psiGamma_sdiff_of_mem`,
  `PaperLib.TopologicalSpace.psiGamma_compl_of_mem`,
  `PaperLib.TopologicalSpace.velickoThetaInterior_subset_psiGamma`,
  `PaperLib.TopologicalSpace.IsThetaOpen.subset_psiGamma`,
  `PaperLib.TopologicalSpace.psiGamma_subset_compl_localFunction_compl`,
  `PaperLib.TopologicalSpace.psiGamma_eq_of_regularSpace`.
- `PaperLib.TopologicalSpace.interior_closure_inter_of_isOpen`,
  `PaperLib.TopologicalSpace.sigmaTopology`, `PaperLib.TopologicalSpace.sigmaTopology_def`,
  `PaperLib.TopologicalSpace.isOpen_sigmaTopology_iff`,
  `PaperLib.TopologicalSpace.isOpen_sigmaTopology_iff_localClosureFn_subset`,
  `PaperLib.TopologicalSpace.sigmaZeroTopology`,
  `PaperLib.TopologicalSpace.sigmaZeroTopology_def`,
  `PaperLib.TopologicalSpace.isOpen_sigmaZeroTopology_iff`,
  `PaperLib.TopologicalSpace.sigmaZeroTopology_le_sigmaTopology`,
  `PaperLib.TopologicalSpace.sigmaTopology_le_thetaTopology`,
  `PaperLib.TopologicalSpace.sigmaZeroTopology_le_thetaTopology`,
  `PaperLib.TopologicalSpace.idealTopology_le_sigmaTopology`,
  `PaperLib.TopologicalSpace.sigmaTopology_eq_idealTopology`.
- `PaperLib.TopologicalSpace.exists_nontrivial_localClosureFn_idem_ssubset`,
  `PaperLib.TopologicalSpace.exists_nontrivial_ssubset_localClosureFn_idem`,
  `PaperLib.TopologicalSpace.exists_nontrivial_proper_ssubset_localClosureFn_idem`,
  `PaperLib.TopologicalSpace.not_idealTopology_bot_le_sigmaZeroTopology_bot_real`.

## References

- A. Al-Omari and T. Noiri, *Local closure functions in ideal topological spaces*, Novi Sad J.
  Math. **43** (2013), no. 2, 139–149.
- D. Janković and T. R. Hamlett, *New Topologies from Old via Ideals*, Amer. Math. Monthly
  **97** (1990), no. 4, 295–310, `doi:10.2307/2324512`.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN `3-88538-006-4`.
-/

public section

open Set

namespace PaperLib

namespace TopologicalSpace

section LocalClosureFunction

variable {X : Type*} [_root_.TopologicalSpace X]

/-- The Al-Omari--Noiri **local closure function** $\Gamma_{(\tau, \mathcal{I})}(A) :=
\{x \in X \mid \forall U \in \tau(x),\, \overline{U} \cap A \notin \mathcal{I}\}$. -/
def localClosureFn (I : _root_.Order.Ideal (Set X)) (A : Set X) : Set X :=
  {x : X | ∀ U : Set X, IsOpen U → x ∈ U → closure U ∩ A ∉ I}

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.localClosureFn`. -/
lemma localClosureFn_def (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    localClosureFn I A = {x : X | ∀ U : Set X, IsOpen U → x ∈ U → closure U ∩ A ∉ I} := by
  rfl

/-- Membership characterization of `PaperLib.TopologicalSpace.localClosureFn`. -/
lemma mem_localClosureFn_iff {I : _root_.Order.Ideal (Set X)} {A : Set X} {x : X} :
    x ∈ localClosureFn I A ↔ ∀ U : Set X, IsOpen U → x ∈ U → closure U ∩ A ∉ I :=
  Iff.rfl

/-- Negated membership characterization of `PaperLib.TopologicalSpace.localClosureFn`. -/
lemma notMem_localClosureFn_iff {I : _root_.Order.Ideal (Set X)} {A : Set X} {x : X} :
    x ∉ localClosureFn I A ↔ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure U ∩ A ∈ I := by
  simp only [mem_localClosureFn_iff, not_forall, not_not, exists_prop]

/-- The local closure function of the empty set is empty. -/
@[simp]
theorem localClosureFn_empty (I : _root_.Order.Ideal (Set X)) :
    localClosureFn I (∅ : Set X) = ∅ := by
  ext x
  simp only [mem_localClosureFn_iff, Set.inter_empty, Set.mem_empty_iff_false, iff_false,
    not_forall, not_not]
  exact ⟨Set.univ, isOpen_univ, trivial, by simpa using I.bot_mem⟩

/-- Monotonicity of `PaperLib.TopologicalSpace.localClosureFn` in the subset argument. -/
theorem localClosureFn_mono (I : _root_.Order.Ideal (Set X)) {A B : Set X} (hAB : A ⊆ B) :
    localClosureFn I A ⊆ localClosureFn I B :=
  fun _ hx U hU hxU hclB ↦ hx U hU hxU (I.lower (Set.inter_subset_inter_right _ hAB) hclB)

/-- Antitonicity of `PaperLib.TopologicalSpace.localClosureFn` in the ideal argument. -/
theorem localClosureFn_antitone_ideal {I J : _root_.Order.Ideal (Set X)} (hIJ : I ≤ J)
    (A : Set X) : localClosureFn J A ⊆ localClosureFn I A :=
  fun _ hx U hU hxU hclI ↦ hx U hU hxU (hIJ hclI)

/-- The local function is always contained in the local closure function:
$A^*_{(\tau, \mathcal{I})} \subseteq \Gamma_{(\tau, \mathcal{I})}(A)$. -/
theorem localFunction_subset_localClosureFn (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    localFunction I A ⊆ localClosureFn I A := by
  intro x hx U hU hxU hcl
  rw [mem_localFunction_iff] at hx
  have hsub : A ∩ U ⊆ closure U ∩ A := by
    rintro y ⟨hyA, hyU⟩
    exact ⟨subset_closure hyU, hyA⟩
  exact hx U hU hxU (I.lower hsub hcl)

/-- For every ideal $\mathcal{I}$ and subset $A \subseteq X$, `localClosureFn I A` is closed. -/
theorem isClosed_localClosureFn (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    IsClosed (localClosureFn I A) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  rcases notMem_localClosureFn_iff.mp hx with ⟨U, hU, hxU, hcl⟩
  exact ⟨U, fun y hyU hyG ↦ hyG U hU hyU hcl, hU, hxU⟩

/-- The closure of `localClosureFn I A` equals `localClosureFn I A`. -/
@[simp]
theorem closure_localClosureFn_eq (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    closure (localClosureFn I A) = localClosureFn I A :=
  (isClosed_localClosureFn I A).closure_eq

/-- The local closure function is contained in the $\theta$-closure:
$\Gamma_{(\tau, \mathcal{I})}(A) \subseteq \mathrm{Cl}_\theta(A)$. -/
theorem localClosureFn_subset_thetaClosure (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    localClosureFn I A ⊆ thetaClosure A := by
  intro x hx
  rw [mem_thetaClosure_iff]
  intro U hU hxU
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have hmem : closure U ∩ A ∈ I := by
    rw [h_empty]
    exact I.bot_mem
  exact hx U hU hxU hmem

/-- Finite-union additivity of `PaperLib.TopologicalSpace.localClosureFn`:
$\Gamma(A \cup B) = \Gamma(A) \cup \Gamma(B)$. -/
@[simp]
theorem localClosureFn_union (I : _root_.Order.Ideal (Set X)) (A B : Set X) :
    localClosureFn I (A ∪ B) = localClosureFn I A ∪ localClosureFn I B := by
  refine Set.Subset.antisymm ?_
    (Set.union_subset (localClosureFn_mono I Set.subset_union_left)
      (localClosureFn_mono I Set.subset_union_right))
  intro x hx
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  rcases notMem_localClosureFn_iff.mp hnot.1 with ⟨U, hU, hxU, hAU⟩
  rcases notMem_localClosureFn_iff.mp hnot.2 with ⟨V, hV, hxV, hBV⟩
  have hW : closure (U ∩ V) ∩ (A ∪ B) ∈ I := by
    have hcl_sub : closure (U ∩ V) ⊆ closure U ∩ closure V :=
      closure_inter_subset_inter_closure U V
    have hsub : closure (U ∩ V) ∩ (A ∪ B) ⊆ (closure U ∩ A) ∪ (closure V ∩ B) := by
      rintro y ⟨hyW, hyA | hyB⟩
      · exact Or.inl ⟨(hcl_sub hyW).1, hyA⟩
      · exact Or.inr ⟨(hcl_sub hyW).2, hyB⟩
    exact I.lower hsub (I.sup_mem hAU hBV)
  exact hx (U ∩ V) (hU.inter hV) ⟨hxU, hxV⟩ hW

/-- Intersection upper bound $\Gamma(A \cap B) \subseteq \Gamma(A) \cap \Gamma(B)$. -/
theorem localClosureFn_inter_subset (I : _root_.Order.Ideal (Set X)) (A B : Set X) :
    localClosureFn I (A ∩ B) ⊆ localClosureFn I A ∩ localClosureFn I B :=
  Set.subset_inter (localClosureFn_mono I Set.inter_subset_left)
    (localClosureFn_mono I Set.inter_subset_right)

/-- Difference lower bound $\Gamma(A) \setminus \Gamma(B) \subseteq \Gamma(A \setminus B)$. -/
theorem localClosureFn_sdiff_subset (I : _root_.Order.Ideal (Set X)) (A B : Set X) :
    localClosureFn I A \ localClosureFn I B ⊆ localClosureFn I (A \ B) := by
  intro x ⟨hxA, hxB⟩
  have hmem : x ∈ localClosureFn I ((A \ B) ∪ B) :=
    localClosureFn_mono I (Set.subset_sdiff_union A B) hxA
  rw [localClosureFn_union] at hmem
  exact hmem.resolve_right hxB

/-- Every ideal member $K \in \mathcal{I}$ has empty local closure function: $\Gamma(K) =
\emptyset$. -/
theorem localClosureFn_mem_eq_empty {I : _root_.Order.Ideal (Set X)} {K : Set X} (hK : K ∈ I) :
    localClosureFn I K = ∅ := by
  ext x
  simp only [mem_localClosureFn_iff, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
  exact ⟨Set.univ, isOpen_univ, trivial, I.lower Set.inter_subset_right hK⟩

/-- Adding an ideal member leaves `localClosureFn` unchanged: $\Gamma(A \cup K) = \Gamma(A)$. -/
theorem localClosureFn_union_of_mem {I : _root_.Order.Ideal (Set X)} (A : Set X) {K : Set X}
    (hK : K ∈ I) : localClosureFn I (A ∪ K) = localClosureFn I A := by
  rw [localClosureFn_union, localClosureFn_mem_eq_empty hK, Set.union_empty]

/-- Subtracting an ideal member leaves `localClosureFn` unchanged: $\Gamma(A \setminus K) =
\Gamma(A)$. -/
theorem localClosureFn_sdiff_of_mem {I : _root_.Order.Ideal (Set X)} (A : Set X) {K : Set X}
    (hK : K ∈ I) : localClosureFn I (A \ K) = localClosureFn I A := by
  refine Set.Subset.antisymm (localClosureFn_mono I Set.sdiff_subset) ?_
  calc
    localClosureFn I A ⊆ localClosureFn I ((A \ K) ∪ K) :=
      localClosureFn_mono I (Set.subset_sdiff_union A K)
    _ = localClosureFn I (A \ K) := localClosureFn_union_of_mem (A \ K) hK

/-- For the bottom ideal $\bot = \{\emptyset\}$, `localClosureFn ⊥ A = thetaClosure A`. -/
@[simp]
theorem localClosureFn_bot (A : Set X) :
    localClosureFn (⊥ : _root_.Order.Ideal (Set X)) A = thetaClosure A := by
  ext x
  rw [mem_localClosureFn_iff, mem_thetaClosure_iff]
  refine forall₃_congr fun U _ _ ↦ ?_
  rw [← _root_.Order.Ideal.principal_bot, _root_.Order.Ideal.mem_principal, le_bot_iff,
    Set.bot_eq_empty, Set.nonempty_iff_ne_empty]

/-- For the top ideal $\top = \mathcal{P}(X)$, `localClosureFn ⊤ A = ∅`. -/
@[simp]
theorem localClosureFn_top (A : Set X) :
    localClosureFn (⊤ : _root_.Order.Ideal (Set X)) A = ∅ :=
  localClosureFn_mem_eq_empty trivial

/-- In any regular space, the local closure function coincides with the local function:
$\Gamma_{(\tau, \mathcal{I})}(A) = A^*_{(\tau, \mathcal{I})}$. -/
theorem localClosureFn_eq_localFunction [RegularSpace X] (I : _root_.Order.Ideal (Set X))
    (A : Set X) : localClosureFn I A = localFunction I A := by
  refine Set.Subset.antisymm ?_ (localFunction_subset_localClosureFn I A)
  intro x hx
  rw [mem_localFunction_iff]
  intro U hU hxU hAU
  obtain ⟨F, hF_nhds, hF_closed, hFU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
  obtain ⟨V, hVF, hV_open, hxV⟩ := mem_nhds_iff.mp hF_nhds
  have hV_cl : closure V ⊆ U := (closure_minimal hVF hF_closed).trans hFU
  exact hx V hV_open hxV
    (I.lower (show closure V ∩ A ⊆ A ∩ U from fun y ⟨hyV, hyA⟩ ↦ ⟨hyA, hV_cl hyV⟩) hAU)

end LocalClosureFunction

section PsiGamma

variable {X : Type*} [_root_.TopologicalSpace X]

/-- The dual operator $\psi_\Gamma(A) := (\Gamma(A^c))^c$ associated with `localClosureFn`. -/
def psiGamma (I : _root_.Order.Ideal (Set X)) (A : Set X) : Set X :=
  (localClosureFn I Aᶜ)ᶜ

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.psiGamma`. -/
lemma psiGamma_def (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    psiGamma I A = (localClosureFn I Aᶜ)ᶜ := by
  rfl

/-- Membership characterization of `PaperLib.TopologicalSpace.psiGamma`:
$x \in \psi_\Gamma(A) \iff \exists U \in \tau(x),\, \overline{U} \setminus A \in \mathcal{I}$. -/
theorem mem_psiGamma_iff {I : _root_.Order.Ideal (Set X)} {A : Set X} {x : X} :
    x ∈ psiGamma I A ↔ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure U \ A ∈ I := by
  rw [psiGamma_def, Set.mem_compl_iff, notMem_localClosureFn_iff]
  simp only [Set.sdiff_eq]

/-- Union characterization of `PaperLib.TopologicalSpace.psiGamma`:
$\psi_\Gamma(A) = \bigcup \{U \in \tau \mid \overline{U} \setminus A \in \mathcal{I}\}$. -/
theorem psiGamma_eq_sUnion (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    psiGamma I A = ⋃₀ {U : Set X | IsOpen U ∧ closure U \ A ∈ I} := by
  ext x
  simp only [mem_psiGamma_iff, Set.mem_sUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨U, hU, hxU, hcl⟩ ↦ ⟨U, ⟨hU, hcl⟩, hxU⟩,
    fun ⟨U, ⟨hU, hcl⟩, hxU⟩ ↦ ⟨U, hU, hxU, hcl⟩⟩

/-- For every subset $A \subseteq X$, `psiGamma I A` is open in $\tau$. -/
theorem isOpen_psiGamma (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    IsOpen (psiGamma I A) :=
  (isClosed_localClosureFn I Aᶜ).isOpen_compl

/-- The interior of `psiGamma I A` equals `psiGamma I A`. -/
@[simp]
theorem interior_psiGamma_eq (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    interior (psiGamma I A) = psiGamma I A :=
  (isOpen_psiGamma I A).interior_eq

/-- The whole space is fixed by `psiGamma`: $\psi_\Gamma(X) = X$. -/
@[simp]
theorem psiGamma_univ (I : _root_.Order.Ideal (Set X)) :
    psiGamma I (Set.univ : Set X) = Set.univ := by
  simp [psiGamma_def]

/-- Monotonicity of `PaperLib.TopologicalSpace.psiGamma` in the subset argument. -/
theorem psiGamma_mono (I : _root_.Order.Ideal (Set X)) {A B : Set X} (hAB : A ⊆ B) :
    psiGamma I A ⊆ psiGamma I B :=
  Set.compl_subset_compl.mpr (localClosureFn_mono I (Set.compl_subset_compl.mpr hAB))

/-- Monotonicity of `PaperLib.TopologicalSpace.psiGamma` in the ideal argument. -/
theorem psiGamma_mono_ideal {I J : _root_.Order.Ideal (Set X)} (hIJ : I ≤ J) (A : Set X) :
    psiGamma I A ⊆ psiGamma J A :=
  Set.compl_subset_compl.mpr (localClosureFn_antitone_ideal hIJ Aᶜ)

/-- Finite-intersection additivity of `PaperLib.TopologicalSpace.psiGamma`:
$\psi_\Gamma(A \cap B) = \psi_\Gamma(A) \cap \psi_\Gamma(B)$. -/
@[simp]
theorem psiGamma_inter (I : _root_.Order.Ideal (Set X)) (A B : Set X) :
    psiGamma I (A ∩ B) = psiGamma I A ∩ psiGamma I B := by
  simp only [psiGamma_def, Set.compl_inter, localClosureFn_union, Set.compl_union]

/-- Union inclusion $\psi_\Gamma(A) \cup \psi_\Gamma(B) \subseteq \psi_\Gamma(A \cup B)$. -/
theorem psiGamma_union_subset (I : _root_.Order.Ideal (Set X)) (A B : Set X) :
    psiGamma I A ∪ psiGamma I B ⊆ psiGamma I (A ∪ B) :=
  Set.union_subset (psiGamma_mono I Set.subset_union_left) (psiGamma_mono I Set.subset_union_right)

/-- Adding an ideal member leaves `psiGamma` unchanged: $\psi_\Gamma(A \cup K) = \psi_\Gamma(A)$. -/
theorem psiGamma_union_of_mem {I : _root_.Order.Ideal (Set X)} (A : Set X) {K : Set X}
    (hK : K ∈ I) : psiGamma I (A ∪ K) = psiGamma I A := by
  simp only [psiGamma_def, Set.compl_union]
  rw [← Set.sdiff_eq, localClosureFn_sdiff_of_mem Aᶜ hK]

/-- Subtracting an ideal member leaves `psiGamma` unchanged: $\psi_\Gamma(A \setminus K) =
\psi_\Gamma(A)$. -/
theorem psiGamma_sdiff_of_mem {I : _root_.Order.Ideal (Set X)} (A : Set X) {K : Set X}
    (hK : K ∈ I) : psiGamma I (A \ K) = psiGamma I A := by
  simp only [psiGamma_def, Set.sdiff_eq, Set.compl_inter, compl_compl]
  rw [localClosureFn_union_of_mem Aᶜ hK]

/-- For every ideal member $K \in \mathcal{I}$, $\psi_\Gamma(K^c) = X$. -/
theorem psiGamma_compl_of_mem {I : _root_.Order.Ideal (Set X)} {K : Set X} (hK : K ∈ I) :
    psiGamma I Kᶜ = Set.univ := by
  simp [psiGamma_def, localClosureFn_mem_eq_empty hK]

/-- Veličko's pointwise $\theta$-interior is contained in `psiGamma I A`. -/
theorem velickoThetaInterior_subset_psiGamma (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    velickoThetaInterior A ⊆ psiGamma I A := by
  have h_eq : velickoThetaInterior A = (thetaClosure Aᶜ)ᶜ := by
    simpa [compl_compl] using (compl_thetaClosure_eq_velickoThetaInterior_compl Aᶜ).symm
  rw [psiGamma_def, h_eq]
  exact Set.compl_subset_compl.mpr (localClosureFn_subset_thetaClosure I Aᶜ)

/-- For every $\theta$-open subset $U$, $U \subseteq \psi_\Gamma(U)$. -/
theorem IsThetaOpen.subset_psiGamma {I : _root_.Order.Ideal (Set X)} {U : Set X}
    (hU : IsThetaOpen U) : U ⊆ psiGamma I U := by
  intro x hxU
  rw [mem_psiGamma_iff]
  obtain ⟨V, hV, hxV, hVU⟩ := (isThetaOpen_iff.mp hU) x hxU
  refine ⟨V, hV, hxV, ?_⟩
  rw [Set.sdiff_eq_empty.mpr hVU]
  exact I.bot_mem

/-- Upper comparison $\psi_\Gamma(A) \subseteq (A^{c *})^c$. -/
theorem psiGamma_subset_compl_localFunction_compl (I : _root_.Order.Ideal (Set X)) (A : Set X) :
    psiGamma I A ⊆ (localFunction I Aᶜ)ᶜ :=
  Set.compl_subset_compl.mpr (localFunction_subset_localClosureFn I Aᶜ)

/-- In any regular space, $\psi_\Gamma(A) = (A^{c *})^c$. -/
theorem psiGamma_eq_of_regularSpace [RegularSpace X] (I : _root_.Order.Ideal (Set X))
    (A : Set X) : psiGamma I A = (localFunction I Aᶜ)ᶜ := by
  rw [psiGamma_def, localClosureFn_eq_localFunction]

end PsiGamma

section SigmaAndSigmaZero

variable {X : Type*} [_root_.TopologicalSpace X]

/-- Open-set intersection lemma: for subsets $U, V \subseteq X$ with $U$ open,
$\mathrm{Int}(\overline{U \cap V}) = \mathrm{Int}(\overline{U}) \cap \mathrm{Int}(\overline{V})$. -/
theorem interior_closure_inter_of_isOpen {U V : Set X} (hU : IsOpen U) :
    interior (closure (U ∩ V)) = interior (closure U) ∩ interior (closure V) := by
  refine Set.Subset.antisymm
    (Set.subset_inter (interior_mono (closure_mono Set.inter_subset_left))
      (interior_mono (closure_mono Set.inter_subset_right))) ?_
  have hW_open : IsOpen (interior (closure U) ∩ interior (closure V)) :=
    isOpen_interior.inter isOpen_interior
  refine interior_maximal (fun y ⟨hyU, hyV⟩ ↦ ?_) hW_open
  rw [mem_closure_iff]
  intro O hO hyO
  have hOU : (O ∩ interior (closure V) ∩ U).Nonempty :=
    mem_closure_iff.mp (interior_subset hyU) (O ∩ interior (closure V))
      (hO.inter isOpen_interior) ⟨hyO, hyV⟩
  obtain ⟨z, ⟨hzO, hzV⟩, hzU⟩ := hOU
  have hOV : (O ∩ U ∩ V).Nonempty :=
    mem_closure_iff.mp (interior_subset hzV) (O ∩ U) (hO.inter hU) ⟨hzO, hzU⟩
  obtain ⟨w, ⟨hwO, hwU⟩, hwV⟩ := hOV
  exact ⟨w, hwO, hwU, hwV⟩

/-- The Al-Omari--Noiri topology $\sigma(\mathcal{I})$ consisting of sets $A \subseteq X$
satisfying $A \subseteq \psi_\Gamma(A)$. -/
@[instance_reducible]
def sigmaTopology (I : _root_.Order.Ideal (Set X)) : _root_.TopologicalSpace X where
  IsOpen A := A ⊆ psiGamma I A
  isOpen_univ := by simp
  isOpen_inter A B hA hB := by
    rw [psiGamma_inter]
    exact Set.inter_subset_inter hA hB
  isOpen_sUnion S hS := Set.sUnion_subset fun A hAS ↦
    (hS A hAS).trans (psiGamma_mono I (Set.subset_sUnion_of_mem hAS))

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.sigmaTopology`. -/
lemma sigmaTopology_def (I : _root_.Order.Ideal (Set X)) :
    sigmaTopology I =
      { IsOpen := fun A ↦ A ⊆ psiGamma I A
        isOpen_univ := by simp
        isOpen_inter := fun A B hA hB ↦ by
          rw [psiGamma_inter]
          exact Set.inter_subset_inter hA hB
        isOpen_sUnion := fun S hS ↦ Set.sUnion_subset fun A hAS ↦
          (hS A hAS).trans (psiGamma_mono I (Set.subset_sUnion_of_mem hAS)) } := by
  rfl

/-- Membership characterization of `sigmaTopology I`: $A$ is open in $\sigma(\mathcal{I})$ iff
$A \subseteq \psi_\Gamma(A)$. -/
theorem isOpen_sigmaTopology_iff {I : _root_.Order.Ideal (Set X)} {A : Set X} :
    @IsOpen X (sigmaTopology I) A ↔ A ⊆ psiGamma I A :=
  Iff.rfl

/-- Local-closure characterization of `sigmaTopology I`: $A$ is open in $\sigma(\mathcal{I})$ iff
$\Gamma(A^c) \subseteq A^c$. -/
theorem isOpen_sigmaTopology_iff_localClosureFn_subset {I : _root_.Order.Ideal (Set X)}
    {A : Set X} : @IsOpen X (sigmaTopology I) A ↔ localClosureFn I Aᶜ ⊆ Aᶜ := by
  rw [isOpen_sigmaTopology_iff, psiGamma_def, Set.subset_compl_comm]

/-- The Al-Omari--Noiri topology $\sigma_0(\mathcal{I})$ consisting of sets $A \subseteq X$
satisfying $A \subseteq \mathrm{Int}(\overline{\psi_\Gamma(A)})$. -/
@[instance_reducible]
def sigmaZeroTopology (I : _root_.Order.Ideal (Set X)) : _root_.TopologicalSpace X where
  IsOpen A := A ⊆ interior (closure (psiGamma I A))
  isOpen_univ := by simp
  isOpen_inter A B hA hB := by
    rw [psiGamma_inter, interior_closure_inter_of_isOpen (isOpen_psiGamma I A)]
    exact Set.inter_subset_inter hA hB
  isOpen_sUnion S hS := Set.sUnion_subset fun A hAS ↦
    (hS A hAS).trans (interior_mono (closure_mono (psiGamma_mono I (Set.subset_sUnion_of_mem hAS))))

/-- Definitional equality unfolding `PaperLib.TopologicalSpace.sigmaZeroTopology`. -/
lemma sigmaZeroTopology_def (I : _root_.Order.Ideal (Set X)) :
    sigmaZeroTopology I =
      { IsOpen := fun A ↦ A ⊆ interior (closure (psiGamma I A))
        isOpen_univ := by simp
        isOpen_inter := fun A B hA hB ↦ by
          rw [psiGamma_inter, interior_closure_inter_of_isOpen (isOpen_psiGamma I A)]
          exact Set.inter_subset_inter hA hB
        isOpen_sUnion := fun S hS ↦ Set.sUnion_subset fun A hAS ↦
          (hS A hAS).trans
            (interior_mono (closure_mono (psiGamma_mono I (Set.subset_sUnion_of_mem hAS)))) } := by
  rfl

/-- Membership characterization of `sigmaZeroTopology I`: $A$ is open in $\sigma_0(\mathcal{I})$
iff $A \subseteq \mathrm{Int}(\overline{\psi_\Gamma(A)})$. -/
theorem isOpen_sigmaZeroTopology_iff {I : _root_.Order.Ideal (Set X)} {A : Set X} :
    @IsOpen X (sigmaZeroTopology I) A ↔ A ⊆ interior (closure (psiGamma I A)) :=
  Iff.rfl

/-- $\sigma_0(\mathcal{I})$ refines $\sigma(\mathcal{I})$ (`sigmaZeroTopology I ≤ sigmaTopology I`,
i.e. $\sigma(\mathcal{I}) \subseteq \sigma_0(\mathcal{I})$). -/
theorem sigmaZeroTopology_le_sigmaTopology (I : _root_.Order.Ideal (Set X)) :
    sigmaZeroTopology I ≤ sigmaTopology I := fun A hA ↦ by
  rw [isOpen_sigmaZeroTopology_iff]
  rw [isOpen_sigmaTopology_iff] at hA
  exact hA.trans (isOpen_psiGamma I A).subset_interior_closure

/-- $\sigma(\mathcal{I})$ refines $\tau_\theta$ (`sigmaTopology I ≤ thetaTopology X`, i.e.
$\tau_\theta \subseteq \sigma(\mathcal{I})$). -/
theorem sigmaTopology_le_thetaTopology (I : _root_.Order.Ideal (Set X)) :
    sigmaTopology I ≤ thetaTopology X := fun U hU ↦ by
  rw [isOpen_thetaTopology_iff] at hU
  exact isOpen_sigmaTopology_iff.mpr hU.subset_psiGamma

/-- $\sigma_0(\mathcal{I})$ refines $\tau_\theta$ (`sigmaZeroTopology I ≤ thetaTopology X`, i.e.
$\tau_\theta \subseteq \sigma_0(\mathcal{I})$). -/
theorem sigmaZeroTopology_le_thetaTopology (I : _root_.Order.Ideal (Set X)) :
    sigmaZeroTopology I ≤ thetaTopology X :=
  (sigmaZeroTopology_le_sigmaTopology I).trans (sigmaTopology_le_thetaTopology I)

/-- $\tau^*(\mathcal{I})$ refines $\sigma(\mathcal{I})$ (`idealTopology I ≤ sigmaTopology I`,
i.e. $\sigma(\mathcal{I}) \subseteq \tau^*(\mathcal{I})$). -/
theorem idealTopology_le_sigmaTopology (I : _root_.Order.Ideal (Set X)) :
    idealTopology I ≤ sigmaTopology I := fun A hA ↦ by
  rw [isOpen_idealTopology_iff]
  rw [isOpen_sigmaTopology_iff_localClosureFn_subset] at hA
  exact (localFunction_subset_localClosureFn I Aᶜ).trans hA

/-- In any regular space, $\sigma(\mathcal{I}) = \tau^*(\mathcal{I})$. -/
theorem sigmaTopology_eq_idealTopology [RegularSpace X] (I : _root_.Order.Ideal (Set X)) :
    sigmaTopology I = idealTopology I := by
  refine le_antisymm ?_ (idealTopology_le_sigmaTopology I)
  intro A hA
  rw [isOpen_idealTopology_iff] at hA
  rw [isOpen_sigmaTopology_iff_localClosureFn_subset, localClosureFn_eq_localFunction]
  exact hA

end SigmaAndSigmaZero

section Witnesses

/-- Strict inclusion $\Gamma(\Gamma(A)) \subsetneq \Gamma(A)$ on Euclidean $\mathbb{R}$ with
the finite ideal `PaperLib.Order.Ideal.finite ℝ`, taking
$A = \{(n + 1)^{-1} \mid n \in \mathbb{N}\}$. -/
theorem exists_nontrivial_localClosureFn_idem_ssubset :
    ∃ (X : Type) (_ : Nontrivial X) (_ : _root_.TopologicalSpace X)
      (I : _root_.Order.Ideal (Set X)) (A : Set X),
      localClosureFn I (localClosureFn I A) ⊂ localClosureFn I A := by
  let I : _root_.Order.Ideal (Set ℝ) := PaperLib.Order.Ideal.finite ℝ
  let f : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let A : Set ℝ := Set.range f
  have h0_mem : (0 : ℝ) ∈ localFunction I A := by
    rw [mem_localFunction_iff]
    intro U hU h0U hfin
    rw [PaperLib.Order.Ideal.mem_finite] at hfin
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hf_inj : Function.Injective f := fun m n hmn ↦ by
      have h1 : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective hmn
      exact_mod_cast add_right_cancel h1
    have hsub : f '' Set.Ici N ⊆ A ∩ U := by
      rintro y ⟨n, hn, rfl⟩
      refine ⟨⟨n, rfl⟩, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have hle : ((N : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      calc
        ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hle
        _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
        _ < ε := hN
    have hinf : (Set.Ici N).Infinite := Set.infinite_iff_exists_gt.mpr fun m ↦
      ⟨max m N + 1, le_trans (le_max_right _ _) (Nat.le_succ _),
        Nat.lt_succ_of_le (le_max_left _ _)⟩
    exact (hinf.image hf_inj.injOn).not_finite (hfin.subset hsub)
  have hsub_zero : localFunction I A ⊆ ({0} : Set ℝ) := by
    intro x hx
    rw [mem_localFunction_iff] at hx
    by_contra hx0
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · have hIio : A ∩ Set.Iio 0 ∈ I := by
        rw [PaperLib.Order.Ideal.mem_finite]
        have hem : A ∩ Set.Iio 0 = ∅ := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨n, rfl⟩ hy
          have hnonneg : (0 : ℝ) ≤ f n := by positivity
          linarith
        rw [hem]
        exact Set.finite_empty
      exact hx (Set.Iio 0) isOpen_Iio hneg hIio
    · have hIoi : A ∩ Set.Ioi (x / 2) ∈ I := by
        rw [PaperLib.Order.Ideal.mem_finite]
        obtain ⟨M, hM⟩ := exists_nat_gt (2 / x)
        have hsub : A ∩ Set.Ioi (x / 2) ⊆ f '' (Finset.range M : Set ℕ) := by
          rintro y ⟨⟨n, rfl⟩, hy⟩
          refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
          have hpos_x2 : 0 < x / 2 := half_pos hpos
          have hlt_inv : (n : ℝ) + 1 < (x / 2)⁻¹ :=
            (lt_inv_comm₀ hpos_x2 (by positivity)).mp hy
          have hinv_eq : (x / 2)⁻¹ = 2 / x := by ring
          have hlt_M : (n : ℝ) < M := by linarith
          exact_mod_cast hlt_M
        exact ((Finset.finite_toSet (Finset.range M)).image f).subset hsub
      exact hx (Set.Ioi (x / 2)) isOpen_Ioi (half_lt_self hpos) hIoi
  have heq : localClosureFn I A = {0} := by
    rw [localClosureFn_eq_localFunction]
    exact Set.Subset.antisymm hsub_zero (Set.singleton_subset_iff.mpr h0_mem)
  refine ⟨ℝ, inferInstance, inferInstance, I, A, ?_⟩
  rw [heq, localClosureFn_mem_eq_empty
    (PaperLib.Order.Ideal.mem_finite.mpr (Set.finite_singleton (0 : ℝ)))]
  exact ⟨Set.empty_subset {0}, fun h ↦ absurd (h (Set.mem_singleton 0)) (Set.notMem_empty 0)⟩

@[instance_reducible]
private def finThreeLocalTopology : _root_.TopologicalSpace (Fin 3) where
  IsOpen U := (2 : Fin 3) ∈ U → U = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht h2 := by rw [hs h2.1, ht h2.2, Set.univ_inter]
  isOpen_sUnion S hS := fun ⟨s, hsS, h2s⟩ ↦
    Set.univ_subset_iff.mp ((hS s hsS h2s) ▸ Set.subset_sUnion_of_mem hsS)

/-- Strict inclusion $\Gamma(A) \subsetneq \Gamma(\Gamma(A))$ with the minimal ideal $\bot$ on a
3-point non-regular space. -/
theorem exists_nontrivial_ssubset_localClosureFn_idem :
    ∃ (X : Type) (_ : Nontrivial X) (_ : _root_.TopologicalSpace X)
      (I : _root_.Order.Ideal (Set X)) (A : Set X),
      localClosureFn I A ⊂ localClosureFn I (localClosureFn I A) := by
  let _ : _root_.TopologicalSpace (Fin 3) := finThreeLocalTopology
  refine ⟨Fin 3, inferInstance, finThreeLocalTopology, ⊥, {0}, ?_⟩
  simp only [localClosureFn_bot]
  have h1_not : (1 : Fin 3) ∉ thetaClosure ({0} : Set (Fin 3)) := by
    intro h1
    rw [mem_thetaClosure_iff] at h1
    have h1_open : IsOpen ({1} : Set (Fin 3)) := fun h2 ↦ by simp at h2
    obtain ⟨z, hzcl, hz0⟩ := h1 {1} h1_open rfl
    have hz0' : z = 0 := hz0
    subst hz0'
    have h0_cl : (0 : Fin 3) ∉ closure ({1} : Set (Fin 3)) := by
      have hcl : IsClosed ({1, 2} : Set (Fin 3)) := by
        rw [← isOpen_compl_iff]
        intro h2
        simp at h2
      exact fun h0 ↦ by simpa using closure_minimal (by simp : ({1} : Set (Fin 3)) ⊆ {1, 2}) hcl h0
    exact h0_cl hzcl
  have h0_mem : (0 : Fin 3) ∈ thetaClosure ({0} : Set (Fin 3)) :=
    subset_thetaClosure {0} rfl
  have h2_mem : (2 : Fin 3) ∈ thetaClosure ({0} : Set (Fin 3)) := by
    rw [mem_thetaClosure_iff]
    intro U hU h2U
    have hU_univ : U = Set.univ := hU h2U
    rw [hU_univ, closure_univ]
    exact ⟨0, trivial, rfl⟩
  have h1_idem : (1 : Fin 3) ∈ thetaClosure (thetaClosure ({0} : Set (Fin 3))) := by
    rw [mem_thetaClosure_iff]
    intro U hU h1U
    by_cases h2U : (2 : Fin 3) ∈ U
    · rw [hU h2U, closure_univ]
      exact ⟨0, trivial, h0_mem⟩
    · have h2_cl : (2 : Fin 3) ∈ closure U := by
        rw [mem_closure_iff]
        intro V hV h2V
        rw [hV h2V]
        exact ⟨1, trivial, h1U⟩
      exact ⟨2, h2_cl, h2_mem⟩
  exact ⟨thetaClosure_mono (subset_thetaClosure {0}), fun h ↦ h1_not (h h1_idem)⟩

@[instance_reducible]
private def finFourLocalTopology : _root_.TopologicalSpace (Fin 4) where
  IsOpen U := (2 : Fin 4) ∈ U → U = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht h2 := by rw [hs h2.1, ht h2.2, Set.univ_inter]
  isOpen_sUnion S hS := fun ⟨s, hsS, h2s⟩ ↦
    Set.univ_subset_iff.mp ((hS s hsS h2s) ▸ Set.subset_sUnion_of_mem hsS)

/-- Strict inclusion $\Gamma(A) \subsetneq \Gamma(\Gamma(A))$ with a nontrivial proper ideal
`_root_.Order.Ideal.principal {3}` on a 4-point space. -/
theorem exists_nontrivial_proper_ssubset_localClosureFn_idem :
    ∃ (X : Type) (_ : Nontrivial X) (_ : _root_.TopologicalSpace X)
      (I : _root_.Order.Ideal (Set X)) (A : Set X),
      I ≠ ⊥ ∧ I.IsProper ∧ localClosureFn I A ⊂ localClosureFn I (localClosureFn I A) := by
  let _ : _root_.TopologicalSpace (Fin 4) := finFourLocalTopology
  let I : _root_.Order.Ideal (Set (Fin 4)) := _root_.Order.Ideal.principal {3}
  have hI_ne : I ≠ ⊥ := by
    intro h
    have h3 : ({3} : Set (Fin 4)) ∈ (⊥ : _root_.Order.Ideal (Set (Fin 4))) :=
      h ▸ _root_.Order.Ideal.mem_principal_self
    rw [← _root_.Order.Ideal.principal_bot, _root_.Order.Ideal.mem_principal, le_bot_iff,
      Set.bot_eq_empty] at h3
    exact Set.singleton_ne_empty (3 : Fin 4) h3
  have hIp : I.IsProper := _root_.Order.Ideal.isProper_principal_iff.mpr fun h ↦ by
    have h0 : (0 : Fin 4) ∈ ({3} : Set (Fin 4)) := h.symm ▸ Set.mem_univ 0
    simp at h0
  refine ⟨Fin 4, inferInstance, finFourLocalTopology, I, {0, 3}, hI_ne, hIp, ?_⟩
  have heq : localClosureFn I ({0, 3} : Set (Fin 4)) = localClosureFn I {0} := by
    have h03 : ({0, 3} : Set (Fin 4)) = {0} ∪ {3} := by ext i; simp [or_comm]
    rw [h03]
    exact localClosureFn_union_of_mem {0} (_root_.Order.Ideal.mem_principal_self)
  rw [heq]
  have h1_not : (1 : Fin 4) ∉ localClosureFn I ({0} : Set (Fin 4)) := by
    intro h1
    have h1_open : IsOpen ({1} : Set (Fin 4)) := fun h2 ↦ by simp at h2
    have hcl_closed : IsClosed ({1, 2} : Set (Fin 4)) := by
      rw [← isOpen_compl_iff]
      intro h2
      simp at h2
    have hcl_sub : closure ({1} : Set (Fin 4)) ⊆ {1, 2} :=
      closure_minimal (by simp) hcl_closed
    have hdisj : closure ({1} : Set (Fin 4)) ∩ {0} = ∅ := by
      ext i
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hi hi0
      subst hi0
      have := hcl_sub hi
      simp at this
    exact h1 {1} h1_open rfl (by rw [hdisj]; exact I.bot_mem)
  have h0_mem : (0 : Fin 4) ∈ localClosureFn I ({0} : Set (Fin 4)) := by
    intro U _hU h0U hmem
    have h0_in : (0 : Fin 4) ∈ closure U ∩ {0} := ⟨subset_closure h0U, rfl⟩
    have h0_in_3 : (0 : Fin 4) ∈ ({3} : Set (Fin 4)) :=
      (_root_.Order.Ideal.mem_principal.mp hmem) h0_in
    simp at h0_in_3
  have h2_mem : (2 : Fin 4) ∈ localClosureFn I ({0} : Set (Fin 4)) := by
    intro U hU h2U hmem
    rw [hU h2U, closure_univ, Set.univ_inter] at hmem
    have h0_in_3 : (0 : Fin 4) ∈ ({3} : Set (Fin 4)) :=
      (_root_.Order.Ideal.mem_principal.mp hmem) rfl
    simp at h0_in_3
  have hsub : localClosureFn I ({0} : Set (Fin 4)) ⊆
      localClosureFn I (localClosureFn I ({0} : Set (Fin 4))) := by
    intro x hx U _hU hxU hmem
    have hx_eq : x = 0 ∨ x = 2 := by
      by_contra hnot
      push Not at hnot
      rcases x with ⟨_ | _ | _ | _ | k, hk⟩
      · exact hnot.1 rfl
      · exact h1_not hx
      · exact hnot.2 rfl
      · have h3_open : IsOpen ({3} : Set (Fin 4)) := fun h2 ↦ by simp at h2
        have hcl_closed : IsClosed ({2, 3} : Set (Fin 4)) := by
          rw [← isOpen_compl_iff]
          intro h2
          simp at h2
        have hcl_sub : closure ({3} : Set (Fin 4)) ⊆ {2, 3} :=
          closure_minimal (by simp) hcl_closed
        have hdisj : closure ({3} : Set (Fin 4)) ∩ {0} = ∅ := by
          ext i
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
            not_and]
          intro hi hi0
          subst hi0
          have := hcl_sub hi
          simp at this
        exact hx {3} h3_open rfl (by rw [hdisj]; exact I.bot_mem)
      · omega
    rcases hx_eq with rfl | rfl
    · have h0_in : (0 : Fin 4) ∈ closure U ∩ localClosureFn I {0} :=
        ⟨subset_closure hxU, h0_mem⟩
      have h0_in_3 := (_root_.Order.Ideal.mem_principal.mp hmem) h0_in
      simp at h0_in_3
    · have h2_in : (2 : Fin 4) ∈ closure U ∩ localClosureFn I {0} :=
        ⟨subset_closure hxU, h2_mem⟩
      have h2_in_3 := (_root_.Order.Ideal.mem_principal.mp hmem) h2_in
      simp at h2_in_3
  have h1_idem : (1 : Fin 4) ∈ localClosureFn I (localClosureFn I ({0} : Set (Fin 4))) := by
    intro U _hU h1U hmem
    have h2_cl : (2 : Fin 4) ∈ closure U := by
      by_cases h2U : (2 : Fin 4) ∈ U
      · exact subset_closure h2U
      · rw [mem_closure_iff]
        intro V hV h2V
        rw [hV h2V]
        exact ⟨1, trivial, h1U⟩
    have h2_in : (2 : Fin 4) ∈ closure U ∩ localClosureFn I {0} := ⟨h2_cl, h2_mem⟩
    have h2_in_3 := (_root_.Order.Ideal.mem_principal.mp hmem) h2_in
    simp at h2_in_3
  exact ⟨hsub, fun h ↦ h1_not (h h1_idem)⟩

/-- On Euclidean $\mathbb{R}$ with the minimal ideal $\bot$, $\sigma_0(\bot)$ is not contained
in $\tau^*(\bot) = \tau_{\mathrm{Eucl}}$, witnessed by
$\mathbb{R} \setminus \{(n + 1)^{-1} \mid n \in \mathbb{N}\}$. -/
theorem not_idealTopology_bot_le_sigmaZeroTopology_bot_real :
    ¬ idealTopology (⊥ : _root_.Order.Ideal (Set ℝ)) ≤
        sigmaZeroTopology (⊥ : _root_.Order.Ideal (Set ℝ)) := by
  intro hle
  let f : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let A : Set ℝ := (Set.range f)ᶜ
  have hA_sig0 : @IsOpen ℝ (sigmaZeroTopology (⊥ : _root_.Order.Ideal (Set ℝ))) A := by
    rw [isOpen_sigmaZeroTopology_iff]
    have hpsi : psiGamma (⊥ : _root_.Order.Ideal (Set ℝ)) A = interior A := by
      rw [psiGamma_eq_of_regularSpace, localFunction_bot, closure_compl, compl_compl]
    rw [hpsi]
    have hd : Dense (interior A) := by
      rw [dense_iff_inter_open]
      intro U hU hUne
      obtain ⟨x, hxU⟩ := hUne
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      have hIoo_sub : Set.Ioo x (x + ε) ⊆ U := fun y hy ↦ hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
        linarith [hy.2]
      have hcount : (insert (0 : ℝ) (Set.range f)).Countable :=
        (Set.countable_range f).insert 0
      have hdiff : (Set.Ioo x (x + ε) \ insert (0 : ℝ) (Set.range f)).Nonempty := by
        by_contra hem
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
        exact (Cardinal.Real.Ioo_countable_iff.mp (hcount.mono hem)).not_gt (by linarith)
      obtain ⟨y, hyIoo, hyA⟩ := hdiff
      have hf_closed : IsClosed (insert (0 : ℝ) (Set.range f)) := by
        rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
        intro z hz
        by_cases hz0 : z < 0
        · refine ⟨Set.Iio 0, fun w hw hw0 ↦ ?_, isOpen_Iio, hz0⟩
          rcases hw0 with rfl | ⟨n, rfl⟩
          · exact lt_irrefl 0 hw
          · have : (0 : ℝ) < f n := by positivity
            linarith [Set.mem_Iio.mp hw]
        · have hz_pos : 0 < z := lt_of_le_of_ne (not_lt.mp hz0) (fun h ↦ hz (Or.inl h.symm))
          obtain ⟨M, hM⟩ := exists_nat_gt (2 / z)
          let S : Finset ℕ := Finset.range M
          let K : Set ℝ := insert (0 : ℝ) (f '' (S : Set ℕ))
          have hK_closed : IsClosed K :=
            (Finset.finite_toSet S |>.image f |>.insert 0).isClosed
          have hz_notK : z ∉ K := by
            rintro (rfl | ⟨n, _, rfl⟩)
            · exact lt_irrefl 0 hz_pos
            · exact hz (Or.inr ⟨n, rfl⟩)
          refine ⟨Set.Ioi (z / 2) ∩ Kᶜ, fun w ⟨hw1, hw2⟩ hw_ins ↦ ?_,
            isOpen_Ioi.inter hK_closed.isOpen_compl, ⟨half_lt_self hz_pos, hz_notK⟩⟩
          rcases hw_ins with rfl | ⟨n, rfl⟩
          · linarith [Set.mem_Ioi.mp hw1]
          · have hn_lt : (n : ℝ) < M := by
              have h1 : z / 2 < ((n : ℝ) + 1)⁻¹ := hw1
              have h2 : (n : ℝ) + 1 < (z / 2)⁻¹ :=
                (lt_inv_comm₀ (half_pos hz_pos) (by positivity)).mp h1
              have hinv : (z / 2)⁻¹ = 2 / z := by ring
              linarith
            exact hw2 (Or.inr ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr
              (by exact_mod_cast hn_lt)), rfl⟩)
      have hy_int : y ∈ interior A := mem_interior.mpr
        ⟨(insert (0 : ℝ) (Set.range f))ᶜ, fun z hz hzf ↦ hz (Or.inr hzf),
          hf_closed.isOpen_compl, hyA⟩
      exact ⟨y, hIoo_sub hyIoo, hy_int⟩
    rw [hd.closure_eq, interior_univ]
    exact Set.subset_univ _
  have hA_open := hle A hA_sig0
  rw [idealTopology_bot] at hA_open
  have h0A : (0 : ℝ) ∈ A := by
    rintro ⟨n, hn⟩
    have : (0 : ℝ) < f n := by positivity
    linarith [hn]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA_open 0 h0A
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hmem : f N ∈ A := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    simpa [f, one_div] using hN)
  exact hmem ⟨N, rfl⟩

end Witnesses

end TopologicalSpace

end PaperLib
