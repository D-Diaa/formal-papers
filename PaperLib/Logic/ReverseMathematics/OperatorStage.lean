module

public import Mathlib.Order.FixedPoints
public import Mathlib.Order.WellFoundedSet

/-!
# Relative Well-Foundedness, Knaster–Tarski Fixed Points, and Bourbaki–Witt Operator Stages

This module develops the order-theoretic and recursion-theoretic infrastructure connecting monotone
inductive definitions on $\mathcal{P}(\mathbb{N})$ with relative well-foundedness over collections
$\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$:
- coded binary relations `codedRel` via Cantor pairing `Nat.pair`, relative well-foundedness
  `IsRelWellFounded` over $\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$, monotonicity and
  antitonicity laws, equivalence with `WellFounded` and `Relation.TransGen` over `Set.univ`, and the
  parameterized progressive-accessibility bridge `IsParamProgressive` between least-fixed-point
  induction and `IsRelWellFounded`;
- the Knaster–Tarski least fixed point `opLfp` on `Set ℕ`, its fixed-point and leastness properties
  for monotone operators, concrete evaluations, non-monotone sharpness, and bridge to
  `OrderHom.lfp`;
- Bourbaki–Witt inductive operator stages `IsOperatorStage`, stage progressiveness, Bourbaki–Witt
  comparability (`T ⊆ S ∨ Φ S ⊆ T` and `S ⊆ T ∨ T ⊆ S`), and well-foundedness of strict inclusion
  `⊂` restricted to stages of any monotone operator;
- Bourbaki–Witt pre-stages `operatorPreStage` ($P_\Phi(x)$), global stage union
  `operatorStageUnion` ($I_\Phi$), strict-inclusion equivalence
  $P_\Phi(x) \subset P_\Phi(y) \iff x \in P_\Phi(y)$, union decompositions, and
  $I_\Phi = \mathrm{lfp}(\Phi)$;
- the coded Bourbaki–Witt stage relation `operatorStageRel` ($R_\Phi \subseteq \mathbb{N}$), its
  odd/top evaluations, parity exclusions, transitivity, well-foundedness on $\mathbb{N}$, and
  relative well-foundedness over arbitrary collections $\mathcal{M}$.

## Main declarations

- `codedRel`, `IsRelWellFounded`, `IsRelWellFounded.mono_rel`, `IsRelWellFounded.anti_model`,
  `isRelWellFounded_univ_iff_wellFounded`, `isRelWellFounded_univ_transGen_iff`,
  `isRelWellFounded_lt`, `not_isRelWellFounded_univ_top`: coded relations and relative
  well-foundedness.
- `IsParamProgressive`, `isRelWellFounded_of_forall_pair_mem`,
  `forall_pair_mem_of_isRelWellFounded`, `forall_pair_mem_iff_isRelWellFounded`,
  `forall_pair_mem_iff_isRelWellFounded_univ`, `forall_pair_mem_iff_wellFounded`: progressive
  closure and inductive accessibility bridge.
- `opLfp`, `apply_opLfp_eq`, `isLeast_opLfp`, `exists_fixedPoint_of_monotone`,
  `opLfp_eq_orderHom_lfp`: Knaster–Tarski least fixed point on `Set ℕ` and bridge to `OrderHom.lfp`.
- `IsOperatorStage`, `IsOperatorStage.subset_apply`, `IsOperatorStage.subset_or_apply_subset`,
  `IsOperatorStage.subset_or_subset`, `wellFoundedOn_isOperatorStage_ssubset`: Bourbaki–Witt stages,
  comparability, and well-foundedness of strict inclusion.
- `operatorPreStage`, `operatorStageUnion`, `mem_apply_operatorPreStage_of_mem_stageUnion`,
  `operatorPreStage_ssubset_iff`, `apply_operatorStageUnion_eq`, `operatorStageUnion_eq_opLfp`:
  Bourbaki–Witt pre-stages and global stage union.
- `operatorStageRel`, `codedRel_operatorStageRel_iff`, `codedRel_operatorStageRel_trans`,
  `wellFounded_codedRel_operatorStageRel`, `isRelWellFounded_codedRel_operatorStageRel`: coded
  Bourbaki–Witt stage relation, transitivity, and well-foundedness.
-/

@[expose] public section

section RelWellFoundedAndCodedRel

/-- Binary relation on $\mathbb{N}$ coded by $R \subseteq \mathbb{N}$ via `Nat.pair a b ∈ R`. -/
def codedRel (R : Set ℕ) (a b : ℕ) : Prop := Nat.pair a b ∈ R

/-- Definitional unfolding of `codedRel`. -/
theorem codedRel_def (R : Set ℕ) (a b : ℕ) : codedRel R a b = (Nat.pair a b ∈ R) := rfl

/-- Logical characterization of `codedRel` via `Nat.pair` membership. -/
@[simp, grind =]
theorem codedRel_iff {R : Set ℕ} {a b : ℕ} : codedRel R a b ↔ Nat.pair a b ∈ R := Iff.rfl

/-- The empty set $\emptyset \subseteq \mathbb{N}$ codes the empty binary relation. -/
theorem codedRel_empty (a b : ℕ) : ¬ codedRel ∅ a b := Set.notMem_empty _

/-- `Set.univ` codes the universal binary relation on $\mathbb{N}$. -/
theorem codedRel_univ (a b : ℕ) : codedRel Set.univ a b := Set.mem_univ _

/-- Monotonicity of `codedRel` in the coding set $R \subseteq \mathbb{N}$. -/
theorem codedRel_mono {R₁ R₂ : Set ℕ} (h : R₁ ⊆ R₂) {a b : ℕ} (hab : codedRel R₁ a b) :
    codedRel R₂ a b := h hab

/-- Evaluating `codedRel` on a singleton pair code $\{\langle a_0, b_0 \rangle\}$. -/
theorem codedRel_singleton_pair_iff {a₀ b₀ a b : ℕ} :
    codedRel {Nat.pair a₀ b₀} a b ↔ a = a₀ ∧ b = b₀ := by simp

/-- A binary relation $r$ on $\mathbb{N}$ is well-founded relative to
$\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$ if every nonempty $U \in \mathcal{M}$ has an
$r$-minimal element. -/
def IsRelWellFounded (M : Set (Set ℕ)) (r : ℕ → ℕ → Prop) : Prop :=
  ∀ U ∈ M, U.Nonempty → ∃ y ∈ U, ∀ y' ∈ U, ¬ r y' y

/-- Definitional unfolding of `IsRelWellFounded`. -/
theorem isRelWellFounded_def (M : Set (Set ℕ)) (r : ℕ → ℕ → Prop) :
    IsRelWellFounded M r = (∀ U ∈ M, U.Nonempty → ∃ y ∈ U, ∀ y' ∈ U, ¬ r y' y) := rfl

/-- Logical characterization of `IsRelWellFounded`. -/
@[simp, grind =]
theorem isRelWellFounded_iff {M : Set (Set ℕ)} {r : ℕ → ℕ → Prop} :
    IsRelWellFounded M r ↔ ∀ U ∈ M, U.Nonempty → ∃ y ∈ U, ∀ y' ∈ U, ¬ r y' y := Iff.rfl

namespace IsRelWellFounded

/-- Extracts an $r$-minimal element of any nonempty $U \in \mathcal{M}$. -/
theorem exists_minimal {M : Set (Set ℕ)} {r : ℕ → ℕ → Prop} (h : IsRelWellFounded M r)
    {U : Set ℕ} (hUM : U ∈ M) (hU : U.Nonempty) : ∃ y ∈ U, ∀ y' ∈ U, ¬ r y' y := h U hUM hU

/-- If $\{x\} \in \mathcal{M}$ and $r$ is $\mathcal{M}$-well-founded, then $\neg r(x, x)$. -/
theorem irrefl_of_singleton_mem {M : Set (Set ℕ)} {r : ℕ → ℕ → Prop}
    (h : IsRelWellFounded M r) {x : ℕ} (hx : ({x} : Set ℕ) ∈ M) : ¬ r x x := by
  obtain ⟨y, hy, hmin⟩ := h {x} hx ⟨x, Set.mem_singleton x⟩
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact hmin y (Set.mem_singleton y)

/-- Downward closure of `IsRelWellFounded` in the binary relation $r$. -/
theorem mono_rel {M : Set (Set ℕ)} {r₁ r₂ : ℕ → ℕ → Prop} (h₂ : IsRelWellFounded M r₂)
    (hr : ∀ a b : ℕ, r₁ a b → r₂ a b) : IsRelWellFounded M r₁ := by
  intro U hUM hU
  obtain ⟨y, hyU, hmin⟩ := h₂ U hUM hU
  exact ⟨y, hyU, fun y' hy' h1 ↦ hmin y' hy' (hr y' y h1)⟩

/-- Antitonicity of `IsRelWellFounded` in the collection $\mathcal{M}$. -/
theorem anti_model {M₁ M₂ : Set (Set ℕ)} {r : ℕ → ℕ → Prop} (h₂ : IsRelWellFounded M₂ r)
    (hM : M₁ ⊆ M₂) : IsRelWellFounded M₁ r := fun U hU₁ ↦ h₂ U (hM hU₁)

end IsRelWellFounded

/-- Every binary relation on $\mathbb{N}$ is well-founded relative to $\emptyset$. -/
theorem isRelWellFounded_empty (r : ℕ → ℕ → Prop) : IsRelWellFounded ∅ r :=
  fun _ hU ↦ False.elim hU

/-- The empty relation on $\mathbb{N}$ is well-founded relative to every $\mathcal{M}$. -/
theorem isRelWellFounded_bot (M : Set (Set ℕ)) : IsRelWellFounded M (fun _ _ ↦ False) :=
  fun _ _ ⟨y, hy⟩ ↦ ⟨y, hy, fun _ _ h ↦ h⟩

/-- Every `WellFounded` relation on $\mathbb{N}$ is well-founded relative to any $\mathcal{M}$. -/
theorem isRelWellFounded_of_wellFounded {M : Set (Set ℕ)} {r : ℕ → ℕ → Prop}
    (hr : WellFounded r) : IsRelWellFounded M r := fun U _ hU ↦ hr.has_min U hU

/-- Relative well-foundedness over `Set.univ` coincides with `WellFounded`. -/
theorem isRelWellFounded_univ_iff_wellFounded {r : ℕ → ℕ → Prop} :
    IsRelWellFounded Set.univ r ↔ WellFounded r := by
  rw [isRelWellFounded_iff, WellFounded.wellFounded_iff_has_min]
  exact ⟨fun h s hs ↦ h s (Set.mem_univ s) hs, fun h U _ hU ↦ h U hU⟩

/-- Over `Set.univ`, relative well-foundedness of `Relation.TransGen r` is equivalent to
`WellFounded r`. -/
theorem isRelWellFounded_univ_transGen_iff {r : ℕ → ℕ → Prop} :
    IsRelWellFounded Set.univ (Relation.TransGen r) ↔ WellFounded r := by
  rw [isRelWellFounded_univ_iff_wellFounded]
  exact ⟨fun h ↦ h.mono fun _ _ ↦ Relation.TransGen.single, WellFounded.transGen⟩

/-- Standard strict inequality $<$ on $\mathbb{N}$ is $\mathcal{M}$-well-founded for all
$\mathcal{M}$. -/
theorem isRelWellFounded_lt (M : Set (Set ℕ)) : IsRelWellFounded M (· < ·) :=
  isRelWellFounded_of_wellFounded Nat.lt_wfRel.wf

/-- If $\mathcal{M}$ contains a nonempty set $U$, the universal relation is not
$\mathcal{M}$-well-founded. -/
theorem not_isRelWellFounded_top_of_nonempty_mem {M : Set (Set ℕ)} {U : Set ℕ}
    (hUM : U ∈ M) (hU : U.Nonempty) : ¬ IsRelWellFounded M (fun _ _ ↦ True) := by
  intro h; obtain ⟨y, hyU, hmin⟩ := h U hUM hU; exact hmin y hyU trivial

/-- The universal relation $\mathbb{N} \times \mathbb{N}$ is not `Set.univ`-well-founded. -/
theorem not_isRelWellFounded_univ_top : ¬ IsRelWellFounded Set.univ (fun _ _ ↦ True) :=
  not_isRelWellFounded_top_of_nonempty_mem (Set.mem_univ Set.univ) ⟨0, Set.mem_univ 0⟩

/-- Every $\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$ admits an $\mathcal{M}$-well-founded
relation on $\mathbb{N}$. -/
theorem exists_isRelWellFounded (M : Set (Set ℕ)) : ∃ r : ℕ → ℕ → Prop, IsRelWellFounded M r :=
  ⟨(· < ·), isRelWellFounded_lt M⟩

/-- Nontrivial positive witness for `IsRelWellFounded` on `Set.univ`. -/
theorem exists_nontrivial_isRelWellFounded :
    ∃ (M : Set (Set ℕ)) (r : ℕ → ℕ → Prop), M.Nontrivial ∧ IsRelWellFounded M r :=
  ⟨Set.univ, (· < ·), ⟨∅, Set.mem_univ ∅, Set.univ, Set.mem_univ Set.univ,
    fun h ↦ Set.notMem_empty 0 (h ▸ Set.mem_univ 0)⟩, isRelWellFounded_lt Set.univ⟩

/-- Nontrivial negative witness for `IsRelWellFounded` on `Set.univ`. -/
theorem exists_nontrivial_not_isRelWellFounded :
    ∃ (M : Set (Set ℕ)) (r : ℕ → ℕ → Prop), M.Nontrivial ∧ ¬ IsRelWellFounded M r :=
  ⟨Set.univ, fun _ _ ↦ True, ⟨∅, Set.mem_univ ∅, Set.univ, Set.mem_univ Set.univ,
    fun h ↦ Set.notMem_empty 0 (h ▸ Set.mem_univ 0)⟩, not_isRelWellFounded_univ_top⟩

/-- Parameterized progressive closure of $U \subseteq \mathbb{N}$ along $(R_x)_{x \in \mathbb{N}}$.
-/
def IsParamProgressive (R : ℕ → ℕ → ℕ → Prop) (U : Set ℕ) : Prop :=
  ∀ x y : ℕ, (∀ y' : ℕ, R x y' y → Nat.pair x y' ∈ U) → Nat.pair x y ∈ U

/-- Definitional unfolding of `IsParamProgressive`. -/
theorem isParamProgressive_def (R : ℕ → ℕ → ℕ → Prop) (U : Set ℕ) :
    IsParamProgressive R U =
      (∀ x y : ℕ, (∀ y' : ℕ, R x y' y → Nat.pair x y' ∈ U) → Nat.pair x y ∈ U) := rfl

/-- Logical characterization of `IsParamProgressive`. -/
@[simp, grind =]
theorem isParamProgressive_iff {R : ℕ → ℕ → ℕ → Prop} {U : Set ℕ} :
    IsParamProgressive R U ↔
      ∀ x y : ℕ, (∀ y' : ℕ, R x y' y → Nat.pair x y' ∈ U) → Nat.pair x y ∈ U := Iff.rfl

/-- `Set.univ` is progressively closed along every parameterized family $R$. -/
theorem isParamProgressive_univ (R : ℕ → ℕ → ℕ → Prop) : IsParamProgressive R Set.univ :=
  fun _ _ _ ↦ Set.mem_univ _

/-- The empty set $\emptyset$ is not progressively closed along the empty relation family. -/
theorem not_isParamProgressive_empty_bot : ¬ IsParamProgressive (fun _ _ _ ↦ False) ∅ :=
  fun h ↦ h 0 0 fun _ hf ↦ False.elim hf

/-- Binary intersection preserves `IsParamProgressive`. -/
theorem IsParamProgressive.inter {R : ℕ → ℕ → ℕ → Prop} {U₁ U₂ : Set ℕ}
    (h₁ : IsParamProgressive R U₁) (h₂ : IsParamProgressive R U₂) :
    IsParamProgressive R (U₁ ∩ U₂) :=
  fun x y ih ↦ ⟨h₁ x y fun y' hr ↦ (ih y' hr).1, h₂ x y fun y' hr ↦ (ih y' hr).2⟩

/-- Arbitrary set intersection preserves `IsParamProgressive`. -/
theorem IsParamProgressive.sInter {R : ℕ → ℕ → ℕ → Prop} {C : Set (Set ℕ)}
    (hC : ∀ U ∈ C, IsParamProgressive R U) : IsParamProgressive R (⋂₀ C) :=
  fun x y ih _ hUC ↦ hC _ hUC x y fun y' hr ↦ ih y' hr _ hUC

/-- Nontrivial proper positive witness for `IsParamProgressive`. -/
theorem exists_nontrivial_isParamProgressive :
    ∃ (R : ℕ → ℕ → ℕ → Prop) (U : Set ℕ), U.Nontrivial ∧ U ≠ Set.univ ∧ IsParamProgressive R U := by
  refine ⟨fun _ _ _ ↦ True, {p : ℕ | p.unpair.1 = 0},
    ⟨Nat.pair 0 0, by simp, Nat.pair 0 1, by simp, by simp⟩, fun huniv ↦ ?_, fun x y ih ↦ ?_⟩
  · have hmem : Nat.pair 1 0 ∈ ({p : ℕ | p.unpair.1 = 0} : Set ℕ) :=
      huniv ▸ Set.mem_univ (Nat.pair 1 0)
    simp at hmem
  · have h0 := ih 0 trivial
    rw [Set.mem_ofPred, Nat.unpair_pair] at h0 ⊢; exact h0

/-- Nontrivial negative witness for `IsParamProgressive`. -/
theorem exists_nontrivial_not_isParamProgressive :
    ∃ (R : ℕ → ℕ → ℕ → Prop) (U : Set ℕ), U.Nontrivial ∧ ¬ IsParamProgressive R U := by
  refine ⟨fun _ y' y ↦ y' < y, {Nat.pair 0 1, Nat.pair 0 2},
    ⟨Nat.pair 0 1, Set.mem_insert _ _, Nat.pair 0 2,
      Set.mem_insert_of_mem _ (Set.mem_singleton _), by simp⟩, fun hprog ↦ ?_⟩
  have h00 := hprog 0 0 fun _ hy' ↦ absurd hy' (Nat.not_lt_zero _)
  simp at h00

/-- Forward direction of the inductive accessibility bridge under minimal complement-cylinder
closure of $\mathcal{M}$. -/
theorem isRelWellFounded_of_forall_pair_mem {M : Set (Set ℕ)} {R : ℕ → ℕ → ℕ → Prop}
    {W : Set ℕ} {x : ℕ} (hW_ind : ∀ U ∈ M, IsParamProgressive R U → W ⊆ U)
    (hM_compl : ∀ V ∈ M, {p : ℕ | p.unpair.1 = x → p.unpair.2 ∉ V} ∈ M)
    (hx : ∀ y : ℕ, Nat.pair x y ∈ W) : IsRelWellFounded M (R x) := by
  intro V hVM ⟨y₀, hy₀⟩
  by_contra hno_min
  push Not at hno_min
  let U : Set ℕ := {p : ℕ | p.unpair.1 = x → p.unpair.2 ∉ V}
  have hU_prog : IsParamProgressive R U := by
    intro x' y ih
    rw [Set.mem_ofPred, Nat.unpair_pair]
    rintro rfl hyV
    obtain ⟨y', hy'V, hry'⟩ := hno_min y hyV
    have hy'U := ih y' hry'
    rw [Set.mem_ofPred, Nat.unpair_pair] at hy'U
    exact hy'U rfl hy'V
  have hy₀U : Nat.pair x y₀ ∈ U := hW_ind U (hM_compl V hVM) hU_prog (hx y₀)
  rw [Set.mem_ofPred, Nat.unpair_pair] at hy₀U
  exact hy₀U rfl hy₀

/-- Converse direction of the inductive accessibility bridge under minimal section-complement
membership $\{z \mid \langle x, z \rangle \notin W\} \in \mathcal{M}$. -/
theorem forall_pair_mem_of_isRelWellFounded {M : Set (Set ℕ)} {R : ℕ → ℕ → ℕ → Prop}
    {W : Set ℕ} {x : ℕ} (hW_prog : IsParamProgressive R W)
    (hM_sec : {z : ℕ | Nat.pair x z ∉ W} ∈ M) (hwf : IsRelWellFounded M (R x)) :
    ∀ y : ℕ, Nat.pair x y ∈ W := by
  intro y; by_contra hy
  obtain ⟨y₀, hy₀V, hmin⟩ := hwf {z : ℕ | Nat.pair x z ∉ W} hM_sec ⟨y, hy⟩
  exact hy₀V (hW_prog x y₀ fun y' hry' ↦ by by_contra hy'W; exact hmin y' hy'W hry')

/-- Two-way inductive least-fixed-point and $\mathcal{M}$-well-foundedness bridge. -/
theorem forall_pair_mem_iff_isRelWellFounded {M : Set (Set ℕ)} {R : ℕ → ℕ → ℕ → Prop}
    {W : Set ℕ} {x : ℕ} (hW_prog : IsParamProgressive R W)
    (hW_ind : ∀ U ∈ M, IsParamProgressive R U → W ⊆ U)
    (hM_compl : ∀ V ∈ M, {p : ℕ | p.unpair.1 = x → p.unpair.2 ∉ V} ∈ M)
    (hM_sec : {z : ℕ | Nat.pair x z ∉ W} ∈ M) :
    (∀ y : ℕ, Nat.pair x y ∈ W) ↔ IsRelWellFounded M (R x) :=
  ⟨isRelWellFounded_of_forall_pair_mem hW_ind hM_compl,
    forall_pair_mem_of_isRelWellFounded hW_prog hM_sec⟩

/-- Unconditional inductive accessibility equivalence over `Set.univ`. -/
theorem forall_pair_mem_iff_isRelWellFounded_univ {R : ℕ → ℕ → ℕ → Prop} {W : Set ℕ} {x : ℕ}
    (hW_prog : IsParamProgressive R W) (hW_ind : ∀ U : Set ℕ, IsParamProgressive R U → W ⊆ U) :
    (∀ y : ℕ, Nat.pair x y ∈ W) ↔ IsRelWellFounded Set.univ (R x) :=
  forall_pair_mem_iff_isRelWellFounded hW_prog (fun U _ hU ↦ hW_ind U hU)
    (fun _ _ ↦ Set.mem_univ _) (Set.mem_univ _)

/-- Unconditional inductive accessibility equivalence with `WellFounded` over `Set.univ`. -/
theorem forall_pair_mem_iff_wellFounded {R : ℕ → ℕ → ℕ → Prop} {W : Set ℕ} {x : ℕ}
    (hW_prog : IsParamProgressive R W) (hW_ind : ∀ U : Set ℕ, IsParamProgressive R U → W ⊆ U) :
    (∀ y : ℕ, Nat.pair x y ∈ W) ↔ WellFounded (R x) :=
  (forall_pair_mem_iff_isRelWellFounded_univ hW_prog hW_ind).trans
    isRelWellFounded_univ_iff_wellFounded

end RelWellFoundedAndCodedRel

section KnasterTarskiOpLfp

/-- The Knaster–Tarski least pre-fixed point $\bigcap \{S \subseteq \mathbb{N} \mid
\Phi(S) \subseteq S\}$ on `Set ℕ`. -/
def opLfp (Φ : Set ℕ → Set ℕ) : Set ℕ := ⋂₀ {S : Set ℕ | Φ S ⊆ S}

/-- Definitional unfolding of `opLfp`. -/
theorem opLfp_def (Φ : Set ℕ → Set ℕ) : opLfp Φ = ⋂₀ {S : Set ℕ | Φ S ⊆ S} := rfl

/-- Membership characterization of `opLfp Φ` across pre-fixed points of $\Phi$. -/
@[grind =]
theorem mem_opLfp_iff {Φ : Set ℕ → Set ℕ} {x : ℕ} :
    x ∈ opLfp Φ ↔ ∀ S : Set ℕ, Φ S ⊆ S → x ∈ S := Set.mem_sInter

/-- Every pre-fixed point $S$ ($\Phi(S) \subseteq S$) contains `opLfp Φ`. -/
theorem opLfp_subset_of_apply_subset {Φ : Set ℕ → Set ℕ} {S : Set ℕ} (hS : Φ S ⊆ S) :
    opLfp Φ ⊆ S := Set.sInter_subset_of_mem hS

/-- Subset characterization of `opLfp Φ` across pre-fixed points of $\Phi$. -/
theorem subset_opLfp_iff {Φ : Set ℕ → Set ℕ} {T : Set ℕ} :
    T ⊆ opLfp Φ ↔ ∀ S : Set ℕ, Φ S ⊆ S → T ⊆ S := Set.subset_sInter_iff

/-- Every fixed point $S$ ($\Phi(S) = S$) contains `opLfp Φ`. -/
theorem opLfp_subset_of_fixed {Φ : Set ℕ → Set ℕ} {S : Set ℕ} (hS : Φ S = S) : opLfp Φ ⊆ S :=
  opLfp_subset_of_apply_subset hS.subset

/-- Pointwise operator monotonicity of `opLfp`. -/
theorem opLfp_mono {Φ Ψ : Set ℕ → Set ℕ} (h : ∀ S : Set ℕ, Φ S ⊆ Ψ S) : opLfp Φ ⊆ opLfp Ψ :=
  Set.subset_sInter fun S hS ↦ opLfp_subset_of_apply_subset ((h S).trans hS)

/-- For monotone $\Phi$, `opLfp Φ` satisfies $\Phi(\mathrm{lfp}(\Phi)) \subseteq
\mathrm{lfp}(\Phi)$. -/
theorem apply_opLfp_subset {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) : Φ (opLfp Φ) ⊆ opLfp Φ :=
  Set.subset_sInter fun _ hS ↦ (hΦ (opLfp_subset_of_apply_subset hS)).trans hS

/-- For monotone $\Phi$, `opLfp Φ` satisfies $\mathrm{lfp}(\Phi) \subseteq
\Phi(\mathrm{lfp}(\Phi))$. -/
theorem opLfp_subset_apply_opLfp {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) : opLfp Φ ⊆ Φ (opLfp Φ) :=
  opLfp_subset_of_apply_subset (hΦ (apply_opLfp_subset hΦ))

/-- Knaster–Tarski fixed-point equation $\Phi(\mathrm{lfp}(\Phi)) = \mathrm{lfp}(\Phi)$. -/
theorem apply_opLfp_eq {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) : Φ (opLfp Φ) = opLfp Φ :=
  Set.Subset.antisymm (apply_opLfp_subset hΦ) (opLfp_subset_apply_opLfp hΦ)

/-- For monotone $\Phi$, `opLfp Φ` satisfies `Function.IsFixedPt Φ`. -/
theorem isFixedPt_opLfp {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) : Function.IsFixedPt Φ (opLfp Φ) :=
  apply_opLfp_eq hΦ

/-- For monotone $\Phi$ on `Set ℕ`, `opLfp Φ` is the least element of `Function.fixedPoints Φ`. -/
theorem isLeast_opLfp {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) :
    IsLeast (Function.fixedPoints Φ) (opLfp Φ) :=
  ⟨apply_opLfp_eq hΦ, fun _ hS ↦ opLfp_subset_of_fixed hS⟩

/-- Every monotone operator $\Phi : \mathcal{P}(\mathbb{N}) \to \mathcal{P}(\mathbb{N})$ admits a
fixed point $\Phi(X) = X$. -/
theorem exists_fixedPoint_of_monotone {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) :
    ∃ X : Set ℕ, Φ X = X := ⟨opLfp Φ, apply_opLfp_eq hΦ⟩

/-- Canonical bridge from `opLfp` to Mathlib's `OrderHom.lfp` on `Set ℕ`. -/
theorem opLfp_eq_orderHom_lfp {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) :
    opLfp Φ = OrderHom.lfp ⟨Φ, hΦ⟩ := rfl

/-- Coercing $\Phi : \mathrm{Set}\;\mathbb{N} \to_{\mathrm{o}} \mathrm{Set}\;\mathbb{N}$ to `opLfp`
agrees with `Φ.lfp`. -/
@[simp, grind =]
theorem OrderHom.opLfp_coe (Φ : Set ℕ →o Set ℕ) : opLfp Φ = Φ.lfp := rfl

/-- `opLfp` of a constant operator $X \mapsto A$ equals $A$. -/
@[simp]
theorem opLfp_const (A : Set ℕ) : opLfp (fun _ ↦ A) = A :=
  Set.Subset.antisymm (opLfp_subset_of_apply_subset Set.Subset.rfl)
    (Set.subset_sInter fun _ hS ↦ hS)

/-- `opLfp` of the identity operator on `Set ℕ` is $\emptyset$. -/
@[simp, grind =]
theorem opLfp_id : opLfp id = ∅ :=
  Set.Subset.antisymm (opLfp_subset_of_apply_subset Set.Subset.rfl) (Set.empty_subset _)

/-- Complementation $X \mapsto X^{\mathrm{c}}$ on `Set ℕ` is not monotone. -/
theorem not_monotone_compl_set_nat : ¬ Monotone (fun X : Set ℕ ↦ Xᶜ) := by
  intro hmono
  have h := hmono (Set.empty_subset (Set.univ : Set ℕ)) (by simp : 0 ∈ (∅ : Set ℕ)ᶜ)
  simp at h

/-- Complementation on `Set ℕ` admits no fixed point. -/
theorem not_exists_fixedPoint_compl_set_nat : ¬ ∃ X : Set ℕ, Xᶜ = X := by
  rintro ⟨X, hX⟩; by_cases h0 : 0 ∈ X
  · exact (hX.symm ▸ h0 : 0 ∈ Xᶜ) h0
  · exact h0 (hX ▸ h0)

end KnasterTarskiOpLfp

section BourbakiWittStages

/-- Inductive family of Bourbaki–Witt stages of an operator
$\Phi : \mathcal{P}(\mathbb{N}) \to \mathcal{P}(\mathbb{N})$. -/
inductive IsOperatorStage (Φ : Set ℕ → Set ℕ) : Set ℕ → Prop
  /-- Applying $\Phi$ to a stage produces a stage. -/
  | step {S : Set ℕ} : IsOperatorStage Φ S → IsOperatorStage Φ (Φ S)
  /-- The union $\bigcup \mathcal{C}$ of any family $\mathcal{C}$ of stages is a stage. -/
  | sUnion {C : Set (Set ℕ)} : (∀ S ∈ C, IsOperatorStage Φ S) → IsOperatorStage Φ (⋃₀ C)

namespace IsOperatorStage

/-- $\emptyset = \bigcup \emptyset$ is a Bourbaki–Witt stage of every operator $\Phi$. -/
theorem empty (Φ : Set ℕ → Set ℕ) : IsOperatorStage Φ ∅ :=
  Set.sUnion_empty ▸ IsOperatorStage.sUnion fun _ h ↦ False.elim h

/-- $\Phi(\emptyset)$ is a Bourbaki–Witt stage of every operator $\Phi$. -/
theorem apply_empty (Φ : Set ℕ → Set ℕ) : IsOperatorStage Φ (Φ ∅) := (IsOperatorStage.empty Φ).step

/-- Any indexed union $\bigcup_i f(i)$ of stages of $\Phi$ is a stage of $\Phi$. -/
theorem iUnion {ι : Sort*} {Φ : Set ℕ → Set ℕ} {f : ι → Set ℕ}
    (hf : ∀ i, IsOperatorStage Φ (f i)) : IsOperatorStage Φ (⋃ i, f i) := by
  rw [← Set.sUnion_range]; exact IsOperatorStage.sUnion fun _ ⟨i, hi⟩ ↦ hi ▸ hf i

/-- Binary union of two Bourbaki–Witt stages of $\Phi$ is a stage of $\Phi$. -/
theorem union {Φ : Set ℕ → Set ℕ} {S T : Set ℕ}
    (hS : IsOperatorStage Φ S) (hT : IsOperatorStage Φ T) : IsOperatorStage Φ (S ∪ T) := by
  rw [show S ∪ T = ⋃₀ ({S, T} : Set (Set ℕ)) by simp]
  refine IsOperatorStage.sUnion fun U hU ↦ ?_
  rcases Set.mem_insert_iff.mp hU with rfl | hUT
  · exact hS
  · exact (Set.mem_singleton_iff.mp hUT) ▸ hT

/-- Every stage of $X \mapsto \emptyset$ equals $\emptyset$. -/
theorem eq_empty_of_const_empty {S : Set ℕ} (hS : IsOperatorStage (fun _ ↦ ∅) S) : S = ∅ := by
  induction hS with
  | step _ _ => rfl
  | sUnion _ ih => exact Set.sUnion_eq_empty.mpr ih

end IsOperatorStage

/-- $\{0\}$ is a Bourbaki–Witt stage of $X \mapsto \{0\} \cup \{n + 1 \mid n \in X\}$. -/
theorem isOperatorStage_singleton_zero_succ :
    IsOperatorStage (fun X : Set ℕ ↦ {0} ∪ (· + 1) '' X) {0} := by
  simpa using IsOperatorStage.apply_empty (fun X : Set ℕ ↦ {0} ∪ (· + 1) '' X)

/-- $\{0, 1\}$ is a Bourbaki–Witt stage of $X \mapsto \{0\} \cup \{n + 1 \mid n \in X\}$. -/
theorem isOperatorStage_pair_zero_one_succ :
    IsOperatorStage (fun X : Set ℕ ↦ {0} ∪ (· + 1) '' X) {0, 1} := by
  have heq : (fun X : Set ℕ ↦ {0} ∪ (· + 1) '' X) {0} = {0, 1} := by ext n; simp [or_comm]
  exact heq ▸ isOperatorStage_singleton_zero_succ.step

/-- `Set.univ` is not a Bourbaki–Witt stage of $X \mapsto \emptyset$. -/
theorem not_isOperatorStage_univ_const_empty : ¬ IsOperatorStage (fun _ ↦ ∅) Set.univ :=
  fun h ↦ Set.notMem_empty 0 (h.eq_empty_of_const_empty ▸ Set.mem_univ 0)

/-- Nontrivial positive witness for `IsOperatorStage`. -/
theorem exists_nontrivial_isOperatorStage :
    ∃ (Φ : Set ℕ → Set ℕ) (S : Set ℕ), S.Nontrivial ∧ IsOperatorStage Φ S :=
  ⟨fun X ↦ {0} ∪ (· + 1) '' X, {0, 1},
    ⟨0, Set.mem_insert 0 {1}, 1, Set.mem_insert_of_mem 0 (Set.mem_singleton 1), Nat.zero_ne_one⟩,
    isOperatorStage_pair_zero_one_succ⟩

/-- Nontrivial negative witness for `IsOperatorStage`. -/
theorem exists_nontrivial_not_isOperatorStage :
    ∃ (Φ : Set ℕ → Set ℕ) (S : Set ℕ), S.Nontrivial ∧ ¬ IsOperatorStage Φ S :=
  ⟨fun _ ↦ ∅, Set.univ, ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, Nat.zero_ne_one⟩,
    not_isOperatorStage_univ_const_empty⟩

namespace IsOperatorStage

/-- Every stage $S$ of monotone $\Phi$ is contained in every pre-fixed point $T$. -/
theorem subset_of_apply_subset {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) {S T : Set ℕ}
    (hS : IsOperatorStage Φ S) (hT : Φ T ⊆ T) : S ⊆ T := by
  induction hS with
  | step _ ih => exact (hΦ ih).trans hT
  | sUnion _ ih => exact Set.sUnion_subset ih

/-- Stage progressiveness: every stage $S$ of monotone $\Phi$ satisfies $S \subseteq \Phi(S)$. -/
theorem subset_apply {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) {S : Set ℕ}
    (hS : IsOperatorStage Φ S) : S ⊆ Φ S := by
  induction hS with
  | step _ ih => exact hΦ ih
  | sUnion _ ih =>
    exact Set.sUnion_subset fun A hAC ↦ (ih A hAC).trans (hΦ (Set.subset_sUnion_of_mem hAC))

private lemma subset_or_apply_subset_of_extreme {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ)
    {X : Set ℕ} (hX : ∀ ⦃B : Set ℕ⦄, IsOperatorStage Φ B → X ⊆ B ∨ Φ B ⊆ X)
    {T : Set ℕ} (hT : IsOperatorStage Φ T) : T ⊆ X ∨ Φ X ⊆ T := by
  induction hT with
  | step hB _ => exact (hX hB).elim (fun hXB ↦ Or.inr (hΦ hXB)) Or.inl
  | @sUnion D _ ihD =>
    by_cases hall : ∀ B ∈ D, B ⊆ X
    · exact Or.inl (Set.sUnion_subset hall)
    · push Not at hall
      obtain ⟨B, hBD, hBnot⟩ := hall
      exact (ihD B hBD).elim (fun hBX ↦ False.elim (hBnot hBX))
        fun hXB ↦ Or.inr (hXB.trans (Set.subset_sUnion_of_mem hBD))

/-- Bourbaki–Witt stage comparability: for monotone $\Phi$ and stages $S, T$, either
$T \subseteq S$ or $\Phi(S) \subseteq T$. -/
theorem subset_or_apply_subset {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) {S T : Set ℕ}
    (hS : IsOperatorStage Φ S) (hT : IsOperatorStage Φ T) : T ⊆ S ∨ Φ S ⊆ T := by
  suffices hboth : ∀ ⦃U : Set ℕ⦄, IsOperatorStage Φ U → (U ⊆ S ∨ Φ S ⊆ U) ∧ (S ⊆ U ∨ Φ U ⊆ S) from
    (hboth hT).1
  induction hS with
  | @step A _ ihA =>
    have hX : ∀ ⦃B : Set ℕ⦄, IsOperatorStage Φ B → Φ A ⊆ B ∨ Φ B ⊆ Φ A := fun B hB ↦
      (ihA hB).1.elim (fun hBA ↦ Or.inr (hΦ hBA)) Or.inl
    exact fun U hU ↦ ⟨subset_or_apply_subset_of_extreme hΦ hX hU, hX hU⟩
  | @sUnion C _ ihC =>
    have hX : ∀ ⦃B : Set ℕ⦄, IsOperatorStage Φ B → ⋃₀ C ⊆ B ∨ Φ B ⊆ ⋃₀ C := by
      intro B hB
      by_cases hall : ∀ A ∈ C, A ⊆ B
      · exact Or.inl (Set.sUnion_subset hall)
      · push Not at hall
        obtain ⟨A, hAC, hAnot⟩ := hall
        exact ((ihC A hAC hB).2).elim (fun hAB ↦ False.elim (hAnot hAB))
          fun hBA ↦ Or.inr (hBA.trans (Set.subset_sUnion_of_mem hAC))
    exact fun U hU ↦ ⟨subset_or_apply_subset_of_extreme hΦ hX hU, hX hU⟩

/-- Linear comparability of Bourbaki–Witt stages: either $S \subseteq T$ or $T \subseteq S$. -/
theorem subset_or_subset {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) {S T : Set ℕ}
    (hS : IsOperatorStage Φ S) (hT : IsOperatorStage Φ T) : S ⊆ T ∨ T ⊆ S :=
  (hS.subset_or_apply_subset hΦ hT).elim Or.inr fun hΦST ↦ Or.inl ((hS.subset_apply hΦ).trans hΦST)

end IsOperatorStage

/-- Strict inclusion $\subset$ restricted to stages of any monotone $\Phi$ is well-founded. -/
theorem wellFoundedOn_isOperatorStage_ssubset {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) :
    {S : Set ℕ | IsOperatorStage Φ S}.WellFoundedOn (· ⊂ ·) := by
  let s := {S : Set ℕ | IsOperatorStage Φ S}
  let r : s → s → Prop := fun a b ↦ a.1 ⊂ b.1
  have hacc_sub : ∀ {S : Set ℕ} (hS : IsOperatorStage Φ S), ∀ T : s, T.1 ⊆ S → Acc r T := by
    intro S hS; induction hS with
    | @step A hA ihA =>
      have hacc_step : Acc r ⟨Φ A, hA.step⟩ := Acc.intro _ fun T hTS ↦
        (hA.subset_or_apply_subset hΦ T.2).elim (ihA T) fun hAT ↦ False.elim (hTS.not_superset hAT)
      intro T hTS; by_cases heq : T.1 = Φ A
      · exact (Subtype.ext heq : T = ⟨Φ A, hA.step⟩) ▸ hacc_step
      · exact hacc_step.inv (ssubset_of_subset_of_ne hTS heq)
    | @sUnion C hC ihC =>
      have hacc_union : Acc r ⟨⋃₀ C, IsOperatorStage.sUnion hC⟩ := Acc.intro _ fun T hTS ↦ by
        have hex : ∃ A ∈ C, ¬ A ⊆ T.1 := by
          by_contra! hall; exact hTS.not_superset (Set.sUnion_subset hall)
        obtain ⟨A, hAC, hAnot⟩ := hex
        exact ((hC A hAC).subset_or_subset hΦ T.2).elim (fun hAT ↦ False.elim (hAnot hAT))
          (ihC A hAC T)
      intro T hTS; by_cases heq : T.1 = ⋃₀ C
      · exact (Subtype.ext heq : T = ⟨⋃₀ C, IsOperatorStage.sUnion hC⟩) ▸ hacc_union
      · exact hacc_union.inv (ssubset_of_subset_of_ne hTS heq)
  exact WellFounded.intro fun T ↦ hacc_sub T.2 T Set.Subset.rfl

end BourbakiWittStages

section PreStagesAndStageUnion

/-- Bourbaki–Witt pre-stage $P_\Phi(x) = \bigcup \{S \mid \mathrm{IsOperatorStage}\;\Phi\;S \land
x \notin S\}$. -/
def operatorPreStage (Φ : Set ℕ → Set ℕ) (x : ℕ) : Set ℕ :=
  ⋃₀ {S : Set ℕ | IsOperatorStage Φ S ∧ x ∉ S}

/-- Definitional unfolding of `operatorPreStage`. -/
theorem operatorPreStage_def (Φ : Set ℕ → Set ℕ) (x : ℕ) :
    operatorPreStage Φ x = ⋃₀ {S : Set ℕ | IsOperatorStage Φ S ∧ x ∉ S} := rfl

/-- Membership characterization of `operatorPreStage Φ x`. -/
@[grind =]
theorem mem_operatorPreStage_iff {Φ : Set ℕ → Set ℕ} {x y : ℕ} :
    y ∈ operatorPreStage Φ x ↔ ∃ S : Set ℕ, IsOperatorStage Φ S ∧ x ∉ S ∧ y ∈ S :=
  ⟨fun ⟨S, ⟨hS, hx⟩, hy⟩ ↦ ⟨S, hS, hx, hy⟩, fun ⟨S, hS, hx, hy⟩ ↦ ⟨S, ⟨hS, hx⟩, hy⟩⟩

/-- Every stage $S$ omitting $x$ is contained in `operatorPreStage Φ x`. -/
theorem subset_operatorPreStage_of_notMem {Φ : Set ℕ → Set ℕ} {S : Set ℕ} {x : ℕ}
    (hS : IsOperatorStage Φ S) (hx : x ∉ S) : S ⊆ operatorPreStage Φ x :=
  Set.subset_sUnion_of_mem ⟨hS, hx⟩

/-- `operatorPreStage Φ x` is a Bourbaki–Witt stage of $\Phi$. -/
theorem isOperatorStage_operatorPreStage (Φ : Set ℕ → Set ℕ) (x : ℕ) :
    IsOperatorStage Φ (operatorPreStage Φ x) := IsOperatorStage.sUnion fun _ h ↦ h.1

/-- No $x \in \mathbb{N}$ belongs to `operatorPreStage Φ x`. -/
@[simp, grind .]
theorem notMem_operatorPreStage (Φ : Set ℕ → Set ℕ) (x : ℕ) : x ∉ operatorPreStage Φ x :=
  fun ⟨_, ⟨_, hx⟩, hxS⟩ ↦ hx hxS

/-- Global stage union $I_\Phi = \bigcup \{S \subseteq \mathbb{N} \mid
\mathrm{IsOperatorStage}\;\Phi\;S\}$. -/
def operatorStageUnion (Φ : Set ℕ → Set ℕ) : Set ℕ := ⋃₀ {S : Set ℕ | IsOperatorStage Φ S}

/-- Definitional unfolding of `operatorStageUnion`. -/
theorem operatorStageUnion_def (Φ : Set ℕ → Set ℕ) :
    operatorStageUnion Φ = ⋃₀ {S : Set ℕ | IsOperatorStage Φ S} := rfl

/-- Membership characterization of `operatorStageUnion Φ`. -/
@[grind =]
theorem mem_operatorStageUnion_iff {Φ : Set ℕ → Set ℕ} {x : ℕ} :
    x ∈ operatorStageUnion Φ ↔ ∃ S : Set ℕ, IsOperatorStage Φ S ∧ x ∈ S := Set.mem_sUnion

/-- Every Bourbaki–Witt stage $S$ of $\Phi$ is contained in `operatorStageUnion Φ`. -/
theorem subset_operatorStageUnion_of_isOperatorStage {Φ : Set ℕ → Set ℕ} {S : Set ℕ}
    (hS : IsOperatorStage Φ S) : S ⊆ operatorStageUnion Φ := Set.subset_sUnion_of_mem hS

/-- Every pre-stage `operatorPreStage Φ x` is contained in `operatorStageUnion Φ`. -/
theorem operatorPreStage_subset_operatorStageUnion (Φ : Set ℕ → Set ℕ) (x : ℕ) :
    operatorPreStage Φ x ⊆ operatorStageUnion Φ :=
  subset_operatorStageUnion_of_isOperatorStage (isOperatorStage_operatorPreStage Φ x)

/-- `operatorStageUnion Φ` is a Bourbaki–Witt stage of $\Phi$. -/
theorem isOperatorStage_operatorStageUnion (Φ : Set ℕ → Set ℕ) :
    IsOperatorStage Φ (operatorStageUnion Φ) := IsOperatorStage.sUnion fun _ h ↦ h

/-- For every $x \in \mathbb{N}$, $\Phi(P_\Phi(x)) \subseteq I_\Phi$. -/
theorem apply_operatorPreStage_subset_operatorStageUnion (Φ : Set ℕ → Set ℕ) (x : ℕ) :
    Φ (operatorPreStage Φ x) ⊆ operatorStageUnion Φ :=
  subset_operatorStageUnion_of_isOperatorStage (isOperatorStage_operatorPreStage Φ x).step

/-- For monotone $\Phi$, every $x \in I_\Phi$ belongs to $\Phi(P_\Phi(x))$. -/
theorem mem_apply_operatorPreStage_of_mem_stageUnion {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ)
    {x : ℕ} (hx : x ∈ operatorStageUnion Φ) : x ∈ Φ (operatorPreStage Φ x) := by
  by_contra hx'
  have hsub := subset_operatorPreStage_of_notMem (isOperatorStage_operatorPreStage Φ x).step hx'
  have hall : operatorStageUnion Φ ⊆ operatorPreStage Φ x :=
    Set.sUnion_subset fun _ hS ↦ hS.subset_of_apply_subset hΦ hsub
  exact notMem_operatorPreStage Φ x (hall hx)

/-- For monotone $\Phi$, $x \in I_\Phi \iff x \in \Phi(P_\Phi(x))$. -/
theorem mem_operatorStageUnion_iff_mem_apply_operatorPreStage {Φ : Set ℕ → Set ℕ}
    (hΦ : Monotone Φ) {x : ℕ} : x ∈ operatorStageUnion Φ ↔ x ∈ Φ (operatorPreStage Φ x) :=
  ⟨mem_apply_operatorPreStage_of_mem_stageUnion hΦ,
    fun hx ↦ apply_operatorPreStage_subset_operatorStageUnion Φ x hx⟩

/-- For monotone $\Phi$, $x \in P_\Phi(y)$ implies $\Phi(P_\Phi(x)) \subseteq P_\Phi(y)$. -/
theorem apply_operatorPreStage_subset_of_mem_operatorPreStage {Φ : Set ℕ → Set ℕ}
    (hΦ : Monotone Φ) {x y : ℕ} (hx : x ∈ operatorPreStage Φ y) :
    Φ (operatorPreStage Φ x) ⊆ operatorPreStage Φ y :=
  ((isOperatorStage_operatorPreStage Φ x).subset_or_apply_subset hΦ
    (isOperatorStage_operatorPreStage Φ y)).elim
    (fun hyx ↦ False.elim (notMem_operatorPreStage Φ x (hyx hx))) id

/-- For monotone $\Phi$ and all $x, y \in \mathbb{N}$, $P_\Phi(x) \subset P_\Phi(y) \iff
x \in P_\Phi(y)$. -/
theorem operatorPreStage_ssubset_iff {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) {x y : ℕ} :
    operatorPreStage Φ x ⊂ operatorPreStage Φ y ↔ x ∈ operatorPreStage Φ y := by
  refine ⟨fun hss ↦ ?_, fun hx ↦ ssubset_iff_subset_not_subset.mpr ⟨?_, ?_⟩⟩
  · by_contra hx
    exact hss.not_superset
      (subset_operatorPreStage_of_notMem (isOperatorStage_operatorPreStage Φ y) hx)
  · exact ((isOperatorStage_operatorPreStage Φ x).subset_apply hΦ).trans
      (apply_operatorPreStage_subset_of_mem_operatorPreStage hΦ hx)
  · exact fun hyx ↦ notMem_operatorPreStage Φ x (hyx hx)

/-- Pre-stage decomposition $P_\Phi(y) = \bigcup_{x \in P_\Phi(y)} \Phi(P_\Phi(x))$ for monotone
$\Phi$. -/
theorem biUnion_apply_operatorPreStage_eq {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) (y : ℕ) :
    (⋃ x ∈ operatorPreStage Φ y, Φ (operatorPreStage Φ x)) = operatorPreStage Φ y :=
  Set.Subset.antisymm
    (Set.iUnion₂_subset fun _ hx ↦ apply_operatorPreStage_subset_of_mem_operatorPreStage hΦ hx)
    fun _ hx ↦ Set.mem_biUnion hx (mem_apply_operatorPreStage_of_mem_stageUnion hΦ
      (operatorPreStage_subset_operatorStageUnion Φ y hx))

/-- For monotone $\Phi$, `operatorStageUnion Φ` is contained in every pre-fixed point $T$. -/
theorem operatorStageUnion_subset_of_apply_subset {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ)
    {T : Set ℕ} (hT : Φ T ⊆ T) : operatorStageUnion Φ ⊆ T :=
  Set.sUnion_subset fun _ hS ↦ hS.subset_of_apply_subset hΦ hT

/-- For monotone $\Phi$, $\Phi(I_\Phi) = I_\Phi$. -/
theorem apply_operatorStageUnion_eq {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) :
    Φ (operatorStageUnion Φ) = operatorStageUnion Φ :=
  Set.Subset.antisymm
    (subset_operatorStageUnion_of_isOperatorStage (isOperatorStage_operatorStageUnion Φ).step)
    ((isOperatorStage_operatorStageUnion Φ).subset_apply hΦ)

/-- For monotone $\Phi$ on `Set ℕ`, $I_\Phi = \mathrm{lfp}(\Phi)$. -/
theorem operatorStageUnion_eq_opLfp {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) :
    operatorStageUnion Φ = opLfp Φ :=
  Set.Subset.antisymm
    (Set.subset_sInter fun _ hT ↦ operatorStageUnion_subset_of_apply_subset hΦ hT)
    (opLfp_subset_of_fixed (apply_operatorStageUnion_eq hΦ))

/-- Global stage-union decomposition $I_\Phi = \bigcup_{x \in I_\Phi} \Phi(P_\Phi(x))$ for monotone
$\Phi$. -/
theorem biUnion_apply_operatorPreStage_stageUnion_eq {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) :
    (⋃ x ∈ operatorStageUnion Φ, Φ (operatorPreStage Φ x)) = operatorStageUnion Φ :=
  Set.Subset.antisymm
    (Set.iUnion₂_subset fun x _ ↦ apply_operatorPreStage_subset_operatorStageUnion Φ x)
    fun _ hx ↦ Set.mem_biUnion hx (mem_apply_operatorPreStage_of_mem_stageUnion hΦ hx)

end PreStagesAndStageUnion

section CodedOperatorStageRel

/-- Coded Bourbaki–Witt stage relation $R_\Phi \subseteq \mathbb{N}$ ordering odd stage codes
$2x + 1$ ($x \in I_\Phi$) by $P_\Phi(x) \subset P_\Phi(y)$ beneath top stage code $0$. -/
def operatorStageRel (Φ : Set ℕ → Set ℕ) : Set ℕ :=
  {p : ℕ |
    (∃ x ∈ operatorStageUnion Φ, ∃ y ∈ operatorStageUnion Φ,
      p.unpair.1 = 2 * x + 1 ∧ p.unpair.2 = 2 * y + 1 ∧
        operatorPreStage Φ x ⊂ operatorPreStage Φ y) ∨
    (∃ x ∈ operatorStageUnion Φ, p.unpair.1 = 2 * x + 1 ∧ p.unpair.2 = 0)}

/-- Definitional unfolding of `operatorStageRel`. -/
theorem operatorStageRel_def (Φ : Set ℕ → Set ℕ) :
    operatorStageRel Φ =
      {p : ℕ |
        (∃ x ∈ operatorStageUnion Φ, ∃ y ∈ operatorStageUnion Φ,
          p.unpair.1 = 2 * x + 1 ∧ p.unpair.2 = 2 * y + 1 ∧
            operatorPreStage Φ x ⊂ operatorPreStage Φ y) ∨
        (∃ x ∈ operatorStageUnion Φ, p.unpair.1 = 2 * x + 1 ∧ p.unpair.2 = 0)} := rfl

/-- Unpaired membership characterization of `operatorStageRel Φ`. -/
@[grind =]
theorem mem_operatorStageRel_iff {Φ : Set ℕ → Set ℕ} {p : ℕ} :
    p ∈ operatorStageRel Φ ↔
      (∃ x ∈ operatorStageUnion Φ, ∃ y ∈ operatorStageUnion Φ,
        p.unpair.1 = 2 * x + 1 ∧ p.unpair.2 = 2 * y + 1 ∧
          operatorPreStage Φ x ⊂ operatorPreStage Φ y) ∨
      (∃ x ∈ operatorStageUnion Φ, p.unpair.1 = 2 * x + 1 ∧ p.unpair.2 = 0) := Iff.rfl

/-- Cantor-pair membership characterization of `operatorStageRel Φ`. -/
@[simp, grind =]
theorem mem_operatorStageRel_pair_iff {Φ : Set ℕ → Set ℕ} {a b : ℕ} :
    Nat.pair a b ∈ operatorStageRel Φ ↔
      (∃ x ∈ operatorStageUnion Φ, ∃ y ∈ operatorStageUnion Φ,
        a = 2 * x + 1 ∧ b = 2 * y + 1 ∧ operatorPreStage Φ x ⊂ operatorPreStage Φ y) ∨
      (∃ x ∈ operatorStageUnion Φ, a = 2 * x + 1 ∧ b = 0) := by simp [mem_operatorStageRel_iff]

/-- Characterization of `codedRel (operatorStageRel Φ) a b`. -/
@[grind =]
theorem codedRel_operatorStageRel_iff {Φ : Set ℕ → Set ℕ} {a b : ℕ} :
    codedRel (operatorStageRel Φ) a b ↔
      (∃ x ∈ operatorStageUnion Φ, ∃ y ∈ operatorStageUnion Φ,
        a = 2 * x + 1 ∧ b = 2 * y + 1 ∧ operatorPreStage Φ x ⊂ operatorPreStage Φ y) ∨
      (∃ x ∈ operatorStageUnion Φ, a = 2 * x + 1 ∧ b = 0) := mem_operatorStageRel_pair_iff

/-- Evaluation of `codedRel (operatorStageRel Φ)` on $(2x + 1, 2y + 1)$. -/
@[grind =]
theorem codedRel_operatorStageRel_odd_odd_iff {Φ : Set ℕ → Set ℕ} {x y : ℕ} :
    codedRel (operatorStageRel Φ) (2 * x + 1) (2 * y + 1) ↔
      x ∈ operatorStageUnion Φ ∧ y ∈ operatorStageUnion Φ ∧
        operatorPreStage Φ x ⊂ operatorPreStage Φ y := by
  rw [codedRel_operatorStageRel_iff]; constructor
  · rintro (⟨x', hx', y', hy', hx_eq, hy_eq, hss⟩ | ⟨_, _, _, h0⟩)
    · obtain rfl : x' = x := by omega
      obtain rfl : y' = y := by omega
      exact ⟨hx', hy', hss⟩
    · omega
  · exact fun ⟨hx, hy, hss⟩ ↦ Or.inl ⟨x, hx, y, hy, rfl, rfl, hss⟩

/-- For monotone $\Phi$, $2x + 1 \prec_{R_\Phi} 2y + 1 \iff y \in I_\Phi \land x \in P_\Phi(y)$. -/
theorem codedRel_operatorStageRel_odd_odd_iff_mem_preStage {Φ : Set ℕ → Set ℕ}
    (hΦ : Monotone Φ) {x y : ℕ} :
    codedRel (operatorStageRel Φ) (2 * x + 1) (2 * y + 1) ↔
      y ∈ operatorStageUnion Φ ∧ x ∈ operatorPreStage Φ y := by
  rw [codedRel_operatorStageRel_odd_odd_iff, operatorPreStage_ssubset_iff hΦ]
  exact ⟨fun ⟨_, hy, hx⟩ ↦ ⟨hy, hx⟩,
    fun ⟨hy, hx⟩ ↦ ⟨operatorPreStage_subset_operatorStageUnion Φ y hx, hy, hx⟩⟩

/-- Predecessors of an odd stage code $2y + 1$ under `codedRel (operatorStageRel Φ)`. -/
@[grind =]
theorem codedRel_operatorStageRel_odd_right_iff {Φ : Set ℕ → Set ℕ} {a y : ℕ} :
    codedRel (operatorStageRel Φ) a (2 * y + 1) ↔
      y ∈ operatorStageUnion Φ ∧ ∃ x ∈ operatorStageUnion Φ,
        a = 2 * x + 1 ∧ operatorPreStage Φ x ⊂ operatorPreStage Φ y := by
  rw [codedRel_operatorStageRel_iff]; constructor
  · rintro (⟨x, hx, y', hy', ha, hy_eq, hss⟩ | ⟨_, _, _, h0⟩)
    · obtain rfl : y' = y := by omega
      exact ⟨hy', x, hx, ha, hss⟩
    · omega
  · exact fun ⟨hy, x, hx, ha, hss⟩ ↦ Or.inl ⟨x, hx, y, hy, ha, rfl, hss⟩

/-- Evaluation of `codedRel (operatorStageRel Φ)` on $(2x + 1, 0)$. -/
@[grind =]
theorem codedRel_operatorStageRel_odd_zero_iff {Φ : Set ℕ → Set ℕ} {x : ℕ} :
    codedRel (operatorStageRel Φ) (2 * x + 1) 0 ↔ x ∈ operatorStageUnion Φ := by
  rw [codedRel_operatorStageRel_iff]; constructor
  · rintro (⟨_, _, _, _, _, h0, _⟩ | ⟨x', hx', hx_eq, _⟩)
    · omega
    · obtain rfl : x' = x := by omega
      exact hx'
  · exact fun hx ↦ Or.inr ⟨x, hx, rfl, rfl⟩

/-- Predecessors of top stage code $0$ under `codedRel (operatorStageRel Φ)`. -/
@[grind =]
theorem codedRel_operatorStageRel_zero_right_iff {Φ : Set ℕ → Set ℕ} {a : ℕ} :
    codedRel (operatorStageRel Φ) a 0 ↔ ∃ x ∈ operatorStageUnion Φ, a = 2 * x + 1 := by
  rw [codedRel_operatorStageRel_iff]; constructor
  · rintro (⟨_, _, _, _, _, h0, _⟩ | ⟨x, hx, ha, _⟩)
    · omega
    · exact ⟨x, hx, ha⟩
  · exact fun ⟨x, hx, ha⟩ ↦ Or.inr ⟨x, hx, ha, rfl⟩

/-- Every predecessor $a$ under `codedRel (operatorStageRel Φ)` equals $2x + 1$ for some
$x \in I_\Phi$. -/
theorem codedRel_operatorStageRel_imp_odd {Φ : Set ℕ → Set ℕ} {a b : ℕ}
    (h : codedRel (operatorStageRel Φ) a b) : ∃ x ∈ operatorStageUnion Φ, a = 2 * x + 1 := by
  rw [codedRel_operatorStageRel_iff] at h
  rcases h with ⟨x, hx, _, _, ha, _, _⟩ | ⟨x, hx, ha, _⟩ <;> exact ⟨x, hx, ha⟩

/-- Top stage code $0$ is never a predecessor under `codedRel (operatorStageRel Φ)`. -/
@[grind .]
theorem not_codedRel_operatorStageRel_zero_left (Φ : Set ℕ → Set ℕ) (b : ℕ) :
    ¬ codedRel (operatorStageRel Φ) 0 b := by
  intro h; obtain ⟨_, _, hx⟩ := codedRel_operatorStageRel_imp_odd h; omega

/-- No even number $2m$ is a predecessor under `codedRel (operatorStageRel Φ)`. -/
@[grind .]
theorem not_codedRel_operatorStageRel_two_mul_left (Φ : Set ℕ → Set ℕ) (m b : ℕ) :
    ¬ codedRel (operatorStageRel Φ) (2 * m) b := by
  intro h; obtain ⟨_, _, hx⟩ := codedRel_operatorStageRel_imp_odd h; omega

/-- No positive even number $2m + 2$ is a predecessor under `codedRel (operatorStageRel Φ)`. -/
@[grind .]
theorem not_codedRel_operatorStageRel_two_mul_add_two (Φ : Set ℕ → Set ℕ) (m b : ℕ) :
    ¬ codedRel (operatorStageRel Φ) (2 * m + 2) b := by
  intro h; obtain ⟨_, _, hx⟩ := codedRel_operatorStageRel_imp_odd h; omega

/-- No positive even number $2m + 2$ has predecessors under `codedRel (operatorStageRel Φ)`. -/
@[grind .]
theorem not_codedRel_operatorStageRel_two_mul_add_two_right (Φ : Set ℕ → Set ℕ) (a m : ℕ) :
    ¬ codedRel (operatorStageRel Φ) a (2 * m + 2) := by
  rw [codedRel_operatorStageRel_iff]
  rintro (⟨_, _, _, _, _, hb, _⟩ | ⟨_, _, _, hb⟩) <;> omega

/-- Irreflexivity of `codedRel (operatorStageRel Φ)`. -/
theorem codedRel_operatorStageRel_irrefl (Φ : Set ℕ → Set ℕ) (a : ℕ) :
    ¬ codedRel (operatorStageRel Φ) a a := by
  rw [codedRel_operatorStageRel_iff]
  rintro (⟨x, _, y, _, ha₁, ha₂, hss⟩ | ⟨_, _, ha₁, ha₂⟩)
  · obtain rfl : x = y := by omega
    exact lt_irrefl _ hss
  · omega

/-- Transitivity of `codedRel (operatorStageRel Φ)`. -/
theorem codedRel_operatorStageRel_trans {Φ : Set ℕ → Set ℕ} {a b c : ℕ}
    (hab : codedRel (operatorStageRel Φ) a b) (hbc : codedRel (operatorStageRel Φ) b c) :
    codedRel (operatorStageRel Φ) a c := by
  rw [codedRel_operatorStageRel_iff] at hab hbc ⊢
  rcases hbc with ⟨y₂, _, z, hz, hb₂, hc, hss₂⟩ | ⟨_, _, _, hc⟩
  · rcases hab with ⟨x, hx, y₁, _, ha, hb₁, hss₁⟩ | ⟨_, _, _, hb₀⟩
    · obtain rfl : y₁ = y₂ := by omega
      exact Or.inl ⟨x, hx, z, hz, ha, hc, hss₁.trans hss₂⟩
    · omega
  · rcases hab with ⟨x, hx, _, _, ha, _, _⟩ | ⟨x, hx, ha, _⟩ <;> exact Or.inr ⟨x, hx, ha, hc⟩

/-- For monotone $\Phi$ on `Set ℕ`, `codedRel (operatorStageRel Φ)` is well-founded on $\mathbb{N}$.
-/
theorem wellFounded_codedRel_operatorStageRel {Φ : Set ℕ → Set ℕ} (hΦ : Monotone Φ) :
    WellFounded (codedRel (operatorStageRel Φ)) := by
  let s := {S : Set ℕ | IsOperatorStage Φ S}
  let r : s → s → Prop := fun u v ↦ u.1 ⊂ v.1
  let pre : ℕ → s := fun x ↦ ⟨operatorPreStage Φ x, isOperatorStage_operatorPreStage Φ x⟩
  have hwf_pre : WellFounded (InvImage r pre) :=
    InvImage.wf pre (wellFoundedOn_isOperatorStage_ssubset hΦ)
  have hacc_odd : ∀ x : ℕ, Acc (codedRel (operatorStageRel Φ)) (2 * x + 1) := fun x ↦
    hwf_pre.induction x fun x ih ↦ Acc.intro (2 * x + 1) fun a ha ↦ by
      obtain ⟨_, x', _, rfl, hss⟩ := codedRel_operatorStageRel_odd_right_iff.mp ha
      exact ih x' hss
  refine WellFounded.intro fun b ↦ Acc.intro b fun a ha ↦ ?_
  obtain ⟨x, _, rfl⟩ := codedRel_operatorStageRel_imp_odd ha
  exact hacc_odd x

/-- For monotone $\Phi$ on `Set ℕ`, `codedRel (operatorStageRel Φ)` is $\mathcal{M}$-well-founded
for every $\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$. -/
theorem isRelWellFounded_codedRel_operatorStageRel {M : Set (Set ℕ)} {Φ : Set ℕ → Set ℕ}
    (hΦ : Monotone Φ) : IsRelWellFounded M (codedRel (operatorStageRel Φ)) :=
  isRelWellFounded_of_wellFounded (wellFounded_codedRel_operatorStageRel hΦ)

/-- For $X \mapsto \emptyset$, `operatorStageUnion` equals $\emptyset$. -/
@[simp]
theorem operatorStageUnion_const_empty : operatorStageUnion (fun _ ↦ ∅) = ∅ :=
  Set.Subset.antisymm (Set.sUnion_subset fun _ hS ↦ hS.eq_empty_of_const_empty.subset)
    (Set.empty_subset _)

/-- For $X \mapsto \emptyset$, `operatorStageRel` equals $\emptyset$. -/
@[simp]
theorem operatorStageRel_const_empty : operatorStageRel (fun _ ↦ ∅) = ∅ := by
  ext p; simp [mem_operatorStageRel_iff]

/-- $X \mapsto \{0\} \cup \{n + 1 \mid n \in X\}$ on `Set ℕ` is monotone. -/
theorem monotone_zero_union_succ_image : Monotone (fun X : Set ℕ ↦ {0} ∪ (· + 1) '' X) :=
  fun _ _ hXY ↦ Set.union_subset_union_right {0} (Set.image_mono hXY)

/-- `operatorStageUnion` of $X \mapsto \{0\} \cup \{n + 1 \mid n \in X\}$ equals `Set.univ`. -/
theorem operatorStageUnion_zero_union_succ_image :
    operatorStageUnion (fun X : Set ℕ ↦ {0} ∪ (· + 1) '' X) = Set.univ := by
  have hfix := apply_operatorStageUnion_eq monotone_zero_union_succ_image
  refine Set.eq_univ_of_forall fun n ↦ ?_
  induction n with
  | zero => rw [← hfix]; exact Or.inl (Set.mem_singleton 0)
  | succ n ih => rw [← hfix]; exact Or.inr ⟨n, ih, rfl⟩

/-- Active witness: $1 \prec_{R_\Phi} 3$ for $\Phi(X) = \{0\} \cup \{n + 1 \mid n \in X\}$. -/
theorem codedRel_operatorStageRel_zero_union_succ_image_one_three :
    codedRel (operatorStageRel (fun X : Set ℕ ↦ {0} ∪ (· + 1) '' X)) 1 3 := by
  have h13 : codedRel (operatorStageRel (fun X : Set ℕ ↦ {0} ∪ (· + 1) '' X))
      (2 * 0 + 1) (2 * 1 + 1) := by
    rw [codedRel_operatorStageRel_odd_odd_iff_mem_preStage monotone_zero_union_succ_image,
      operatorStageUnion_zero_union_succ_image]
    exact ⟨Set.mem_univ 1, subset_operatorPreStage_of_notMem isOperatorStage_singleton_zero_succ
      (by simp) (Set.mem_singleton 0)⟩
  simpa using h13

/-- Active witness: $1 \prec_{R_\Phi} 0$ for $\Phi(X) = \{0\} \cup \{n + 1 \mid n \in X\}$. -/
theorem codedRel_operatorStageRel_zero_union_succ_image_one_zero :
    codedRel (operatorStageRel (fun X : Set ℕ ↦ {0} ∪ (· + 1) '' X)) 1 0 := by
  have h10 : codedRel (operatorStageRel (fun X : Set ℕ ↦ {0} ∪ (· + 1) '' X)) (2 * 0 + 1) 0 := by
    rw [codedRel_operatorStageRel_odd_zero_iff, operatorStageUnion_zero_union_succ_image]
    exact Set.mem_univ 0
  simpa using h10

/-- Nontriviality witness: `operatorStageRel` of $X \mapsto \{0\} \cup \{n + 1 \mid n \in X\}$
contains at least two distinct pair codes $\langle 1, 3 \rangle$ and $\langle 1, 0 \rangle$. -/
theorem nontrivial_operatorStageRel_zero_union_succ_image :
    (operatorStageRel (fun X : Set ℕ ↦ {0} ∪ (· + 1) '' X)).Nontrivial :=
  ⟨Nat.pair 1 3, codedRel_operatorStageRel_zero_union_succ_image_one_three,
    Nat.pair 1 0, codedRel_operatorStageRel_zero_union_succ_image_one_zero, by simp⟩

end CodedOperatorStageRel
