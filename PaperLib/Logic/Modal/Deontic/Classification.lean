module

public import PaperLib.Logic.Modal.Deontic.Defs
public import Mathlib.Data.Set.Subsingleton

/-!
# Classification of Models of Carmo–Jones Dyadic Deontic Logic (CJ97)

This module formalizes Kjos-Hanssen's classification theorem for dyadic obligation operators
satisfying the full Carmo–Jones `1997` system `CJ97` (axioms `5(a)`–`5(e)`) over an arbitrary
world carrier `W : Type w`, without finiteness or decidability hypotheses:

- **Conditional explosion and bad/quasibad worlds**: `PaperLib.Deontic.ConditionalExplosion`
  (including the complement-intersection equivalence
  `PaperLib.Deontic.conditionalExplosion_iff_compl`), `PaperLib.Deontic.IsBad`,
  `PaperLib.Deontic.IsQuasibad`, and the implication `PaperLib.Deontic.IsBad.isQuasibad`.
- **Structural lemmas for `CJ97`**: sharp minimal-axiom derivations of conditional explosion
  (`PaperLib.Deontic.conditionalExplosion_of_axioms`), single-pair and semiglobal/global
  impossibility (`PaperLib.Deontic.single_ob_pair`,
  `PaperLib.Deontic.not_forall_superset_mem_of_pair`,
  `PaperLib.Deontic.not_forall_superset_mem_of_ne`), context invariance and propagation of badness
  and self-obligation (`PaperLib.Deontic.sdiff_singleton_mem_of_isBad`,
  `PaperLib.Deontic.mem_self_of_mem_self`, `PaperLib.Deontic.mem_self_of_sdiff_singleton_mem`,
  `PaperLib.Deontic.univ_mem_univ_of_compl_singleton_mem`,
  `PaperLib.Deontic.singleton_mem_singleton_of_isBad`,
  `PaperLib.Deontic.mem_self_of_isBad_of_ne`, `PaperLib.Deontic.mem_self_of_isBad`), and the
  global/local cosubsingleton and subsingleton laws
  (`PaperLib.Deontic.sdiff_subsingleton_of_global`,
  `PaperLib.Deontic.compl_subsingleton_of_forall_superset_mem`,
  `PaperLib.Deontic.sdiff_subsingleton_of_mem`).
- **Model identification and classification**: equivalence of quasibadness and badness
  (`PaperLib.Deontic.isBad_of_isQuasibad`), uniqueness of bad worlds
  (`PaperLib.Deontic.isBad_unique`), intersection dichotomy
  (`PaperLib.Deontic.inter_eq_self_or_sdiff_singleton_of_isBad`,
  `PaperLib.Deontic.inter_eq_self_or_sdiff_singleton_of_cj97`), identification with `avoidOnly a`
  and `avoidNone` (`PaperLib.Deontic.avoidOnly_subset_of_isBad`,
  `PaperLib.Deontic.subset_avoidOnly_of_isBad`, `PaperLib.Deontic.eq_avoidOnly_of_isBad`,
  `PaperLib.Deontic.eq_avoidNone_of_ne_noObligations_of_not_isQuasibad`), and the full
  classification theorems (`PaperLib.Deontic.cj97_classification`,
  `PaperLib.Deontic.cj97_axioms_iff_classification`).
- **Mutual exclusivity, boundary behavior, and axiom independence**: bad-world separation and
  cardinality edge cases (`PaperLib.Deontic.not_isBad_noObligations`,
  `PaperLib.Deontic.not_isBad_avoidNone`, `PaperLib.Deontic.isBad_avoidOnly_of_ne`,
  `PaperLib.Deontic.nontrivial_of_isBad`, `PaperLib.Deontic.noObligations_ne_avoidNone`,
  `PaperLib.Deontic.noObligations_eq_avoidNone`, `PaperLib.Deontic.avoidOnly_eq_avoidNone`,
  `PaperLib.Deontic.avoidOnly_ne_noObligations`, `PaperLib.Deontic.avoidOnly_ne_avoidNone_of_ne`),
  and finite counterexample witnesses on `Fin 1` and `Fin 2` establishing mutual independence of
  `5(a)`–`5(e)` (`PaperLib.Deontic.exists_not_axiom5a_of_5bcde`,
  `PaperLib.Deontic.exists_not_axiom5b_of_5acde`,
  `PaperLib.Deontic.exists_not_axiom5c_of_5abde`,
  `PaperLib.Deontic.exists_not_axiom5d_of_5abce`,
  `PaperLib.Deontic.exists_not_axiom5e_of_5abcd`).

## Main declarations

- `PaperLib.Deontic.ConditionalExplosion`, `PaperLib.Deontic.conditionalExplosion_def`,
  `PaperLib.Deontic.conditionalExplosion_iff`, `PaperLib.Deontic.conditionalExplosion_iff_compl`,
  `PaperLib.Deontic.IsBad`, `PaperLib.Deontic.isBad_def`, `PaperLib.Deontic.isBad_iff`,
  `PaperLib.Deontic.IsQuasibad`, `PaperLib.Deontic.isQuasibad_def`,
  `PaperLib.Deontic.isQuasibad_iff`, `PaperLib.Deontic.IsBad.isQuasibad`.
- `PaperLib.Deontic.conditionalExplosion_of_axioms`, `PaperLib.Deontic.single_ob_pair`,
  `PaperLib.Deontic.not_forall_superset_mem_of_pair`,
  `PaperLib.Deontic.not_forall_superset_mem_of_ne`,
  `PaperLib.Deontic.sdiff_singleton_mem_of_isBad`, `PaperLib.Deontic.mem_self_of_mem_self`,
  `PaperLib.Deontic.mem_self_of_sdiff_singleton_mem`,
  `PaperLib.Deontic.univ_mem_univ_of_compl_singleton_mem`,
  `PaperLib.Deontic.singleton_mem_singleton_of_isBad`, `PaperLib.Deontic.mem_self_of_isBad_of_ne`,
  `PaperLib.Deontic.mem_self_of_isBad`, `PaperLib.Deontic.sdiff_subsingleton_of_global`,
  `PaperLib.Deontic.compl_subsingleton_of_forall_superset_mem`,
  `PaperLib.Deontic.sdiff_subsingleton_of_mem`.
- `PaperLib.Deontic.isBad_of_isQuasibad`, `PaperLib.Deontic.isBad_unique`,
  `PaperLib.Deontic.inter_eq_self_or_sdiff_singleton_of_isBad`,
  `PaperLib.Deontic.inter_eq_self_or_sdiff_singleton_of_cj97`,
  `PaperLib.Deontic.avoidOnly_subset_of_isBad`, `PaperLib.Deontic.subset_avoidOnly_of_isBad`,
  `PaperLib.Deontic.eq_avoidOnly_of_isBad`,
  `PaperLib.Deontic.eq_avoidNone_of_ne_noObligations_of_not_isQuasibad`.
- `PaperLib.Deontic.cj97_classification`, `PaperLib.Deontic.cj97_axioms_iff_classification`,
  `PaperLib.Deontic.not_isBad_noObligations`, `PaperLib.Deontic.not_isBad_avoidNone`,
  `PaperLib.Deontic.isBad_avoidOnly_of_ne`, `PaperLib.Deontic.nontrivial_of_isBad`,
  `PaperLib.Deontic.noObligations_ne_avoidNone`, `PaperLib.Deontic.noObligations_eq_avoidNone`,
  `PaperLib.Deontic.avoidOnly_eq_avoidNone`, `PaperLib.Deontic.avoidOnly_ne_noObligations`,
  `PaperLib.Deontic.avoidOnly_ne_avoidNone_of_ne`.
- `PaperLib.Deontic.exists_not_axiom5a_of_5bcde`, `PaperLib.Deontic.exists_not_axiom5b_of_5acde`,
  `PaperLib.Deontic.exists_not_axiom5c_of_5abde`, `PaperLib.Deontic.exists_not_axiom5d_of_5abce`,
  `PaperLib.Deontic.exists_not_axiom5e_of_5abcd`.
-/

public section

universe w

namespace PaperLib.Deontic

variable {W : Type w}

/-! ### Conditional Explosion, Bad Worlds, and Quasibad Worlds -/

/-- A dyadic obligation operator $\mathrm{ob}$ satisfies conditional explosion if whenever
$A \in \mathrm{ob}(C)$ and $B \cap (C \setminus A)$ is nonempty, one has
$B \in \mathrm{ob}(C \setminus A)$. -/
@[expose] def ConditionalExplosion (ob : Set W → Set (Set W)) : Prop :=
  ∀ A B C : Set W, A ∈ ob C → (B ∩ (C \ A)).Nonempty → B ∈ ob (C \ A)

/-- Definitional expansion of `PaperLib.Deontic.ConditionalExplosion`. -/
lemma conditionalExplosion_def (ob : Set W → Set (Set W)) :
    ConditionalExplosion ob =
      ∀ A B C : Set W, A ∈ ob C → (B ∩ (C \ A)).Nonempty → B ∈ ob (C \ A) := rfl

/-- Characterization of `PaperLib.Deontic.ConditionalExplosion`. -/
@[grind =] theorem conditionalExplosion_iff {ob : Set W → Set (Set W)} :
    ConditionalExplosion ob ↔
      ∀ A B C : Set W, A ∈ ob C → (B ∩ (C \ A)).Nonempty → B ∈ ob (C \ A) := Iff.rfl

/-- Characterization of `PaperLib.Deontic.ConditionalExplosion` using complement-intersection
`Aᶜ ∩ C` in place of `C \ A`. -/
theorem conditionalExplosion_iff_compl {ob : Set W → Set (Set W)} :
    ConditionalExplosion ob ↔
      ∀ A B C : Set W, A ∈ ob C → (B ∩ (Aᶜ ∩ C)).Nonempty → B ∈ ob (Aᶜ ∩ C) := by
  have h : ∀ A C : Set W, Aᶜ ∩ C = C \ A := fun A C ↦ by rw [Set.inter_comm, Set.sdiff_eq]
  simp only [conditionalExplosion_iff, h]

/-- A world $a \in W$ is bad with respect to $\mathrm{ob}$ if there exists $X \subseteq W$ such
that $a \in X$ and $X \setminus \{a\} \in \mathrm{ob}(X)$. -/
@[expose] def IsBad (ob : Set W → Set (Set W)) (a : W) : Prop :=
  ∃ X : Set W, a ∈ X ∧ X \ {a} ∈ ob X

/-- Definitional expansion of `PaperLib.Deontic.IsBad`. -/
lemma isBad_def (ob : Set W → Set (Set W)) (a : W) :
    IsBad ob a = ∃ X : Set W, a ∈ X ∧ X \ {a} ∈ ob X := rfl

/-- Characterization of `PaperLib.Deontic.IsBad`. -/
@[grind =] theorem isBad_iff {ob : Set W → Set (Set W)} {a : W} :
    IsBad ob a ↔ ∃ X : Set W, a ∈ X ∧ X \ {a} ∈ ob X := Iff.rfl

/-- A world $a \in W$ is quasibad with respect to $\mathrm{ob}$ if there exist
$X, Y \subseteq W$ such that $a \in X$, $a \notin Y$, and $Y \in \mathrm{ob}(X)$. -/
@[expose] def IsQuasibad (ob : Set W → Set (Set W)) (a : W) : Prop :=
  ∃ X Y : Set W, a ∈ X ∧ a ∉ Y ∧ Y ∈ ob X

/-- Definitional expansion of `PaperLib.Deontic.IsQuasibad`. -/
lemma isQuasibad_def (ob : Set W → Set (Set W)) (a : W) :
    IsQuasibad ob a = ∃ X Y : Set W, a ∈ X ∧ a ∉ Y ∧ Y ∈ ob X := rfl

/-- Characterization of `PaperLib.Deontic.IsQuasibad`. -/
@[grind =] theorem isQuasibad_iff {ob : Set W → Set (Set W)} {a : W} :
    IsQuasibad ob a ↔ ∃ X Y : Set W, a ∈ X ∧ a ∉ Y ∧ Y ∈ ob X := Iff.rfl

/-- Every bad world is quasibad. -/
theorem IsBad.isQuasibad {ob : Set W → Set (Set W)} {a : W} (ha : IsBad ob a) :
    IsQuasibad ob a := by
  rcases isBad_iff.mp ha with ⟨X, haX, hX⟩
  exact isQuasibad_iff.mpr ⟨X, X \ {a}, haX, fun h ↦ h.2 rfl, hX⟩

/-! ### Structural Lemmas for `CJ97` -/

/-- Axioms `5(a)`, `5(b)`, `5(d)`, and `5(e)` imply conditional explosion. -/
theorem conditionalExplosion_of_axioms {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hd : Axiom5d ob) (he : Axiom5e ob) :
    ConditionalExplosion ob := by
  classical
  intro A B C hAC hBne
  have hCA : C ∩ A ∈ ob C := hb.inter_mem hAC
  have hCAne : (C ∩ A).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h0 ↦ ha C (h0 ▸ hCA)
  let Y : Set W := C \ (B ∩ (C \ A))
  have hYC : Y ⊆ C := fun _ h ↦ h.1
  have hCAY : C ∩ A ⊆ Y := by
    rintro w ⟨hwC, hwA⟩
    exact ⟨hwC, fun ⟨_, _, hwA'⟩ ↦ hwA' hwA⟩
  have hYCAne : (Y ∩ (C ∩ A)).Nonempty := by
    rwa [Set.inter_eq_right.mpr hCAY]
  have hmemY : C ∩ A ∈ ob Y := he C Y (C ∩ A) hYC hCA hYCAne
  have hmemC : (C \ Y) ∪ (C ∩ A) ∈ ob C := hd Y (C ∩ A) C hCAY hmemY hYC
  let D : Set W := (B ∩ (C \ A)) ∪ (C ∩ A)
  have hDY : (C \ Y) ∪ (C ∩ A) = D := by
    ext w
    constructor
    · rintro (⟨hwC, hnot⟩ | hwCA)
      · by_cases hwA : w ∈ A
        · exact Or.inr ⟨hwC, hwA⟩
        · refine Or.inl ?_
          by_contra hB
          exact hnot ⟨hwC, hB⟩
      · exact Or.inr hwCA
    · rintro (⟨hwB, hwC, hwA⟩ | hwCA)
      · exact Or.inl ⟨hwC, fun h ↦ h.2 ⟨hwB, hwC, hwA⟩⟩
      · exact Or.inr hwCA
  rw [hDY] at hmemC
  have hCADne : ((C \ A) ∩ D).Nonempty := by
    rcases hBne with ⟨x, hxB, hxCA⟩
    exact ⟨x, hxCA, Or.inl ⟨hxB, hxCA⟩⟩
  have hmemCA : D ∈ ob (C \ A) := he C (C \ A) D (fun _ h ↦ h.1) hmemC hCADne
  refine (hb (C \ A) D B ?_).mp hmemCA
  ext w
  constructor
  · rintro ⟨hwD, hwCA⟩
    rcases hwD with ⟨hwB, _⟩ | ⟨_, hwA⟩
    · exact ⟨hwB, hwCA⟩
    · exact False.elim (hwCA.2 hwA)
  · rintro ⟨hwB, hwCA⟩
    exact ⟨Or.inl ⟨hwB, hwCA⟩, hwCA⟩

private lemma single_ob_pair_right {ob : Set W → Set (Set W)}
    (hcw : Axiom5cWeak ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {a₁ a₂ : W} {A : Set W} (hne : a₁ ≠ a₂) (ha₁ : a₁ ∉ A) (ha₂ : a₂ ∉ A)
    (hpair : ({a₁, a₂} : Set W) ∈ ob {a₁, a₂}) (hA : ∀ X : Set W, A ⊆ X → A ∈ ob X) :
    ({a₂} : Set W) ∈ ob {a₁, a₂} := by
  have hAa1 : A ∈ ob (insert a₁ A) := hA (insert a₁ A) (Set.subset_insert a₁ A)
  have hwide : ((insert a₂ (insert a₁ A) \ insert a₁ A) ∪ A) ∈ ob (insert a₂ (insert a₁ A)) :=
    hd (insert a₁ A) A (insert a₂ (insert a₁ A))
      (Set.subset_insert a₁ A) hAa1 (Set.subset_insert a₂ (insert a₁ A))
  have hwide_eq : (insert a₂ (insert a₁ A) \ insert a₁ A) ∪ A = insert a₂ A := by
    ext w
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff]
    constructor
    · rintro (⟨rfl | h | h, hnot⟩ | h)
      · exact Or.inl rfl
      · exact False.elim (hnot (Or.inl h))
      · exact False.elim (hnot (Or.inr h))
      · exact Or.inr h
    · rintro (rfl | h)
      · refine Or.inl ⟨Or.inl rfl, ?_⟩
        rintro (h12 | hA2)
        · exact hne h12.symm
        · exact ha₂ hA2
      · exact Or.inr h
  rw [hwide_eq] at hwide
  have hpair_sub : ({a₁, a₂} : Set W) ⊆ insert a₂ (insert a₁ A) := by
    rintro x (rfl | hx)
    · exact Or.inr (Or.inl rfl)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Or.inl rfl
  have hpair_inter : (({a₁, a₂} : Set W) ∩ insert a₂ A).Nonempty :=
    ⟨a₂, Or.inr rfl, Or.inl rfl⟩
  have hnarrow : insert a₂ A ∈ ob {a₁, a₂} :=
    he (insert a₂ (insert a₁ A)) {a₁, a₂} (insert a₂ A) hpair_sub hwide hpair_inter
  have htriple : (({a₁, a₂} : Set W) ∩ {a₁, a₂} ∩ insert a₂ A).Nonempty :=
    ⟨a₂, ⟨Or.inr rfl, Or.inr rfl⟩, Or.inl rfl⟩
  have hinter : ({a₁, a₂} : Set W) ∩ insert a₂ A ∈ ob {a₁, a₂} :=
    hcw {a₁, a₂} {a₁, a₂} (insert a₂ A) hpair hnarrow htriple
  have hinter_eq : ({a₁, a₂} : Set W) ∩ insert a₂ A = {a₂} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hw1 | hw2, hw2' | hwA⟩
      · exact False.elim (hne (hw1.symm.trans hw2'))
      · exact False.elim (ha₁ (hw1 ▸ hwA))
      · exact hw2
      · exact hw2
    · rintro rfl
      exact ⟨Or.inr rfl, Or.inl rfl⟩
  rwa [hinter_eq] at hinter

/-- Single-pair lemma: under `5(c⁻)`, `5(d)`, and `5(e)`, if `a₁ ≠ a₂` lie outside `A`,
`{a₁, a₂} ∈ ob {a₁, a₂}`, and `A ∈ ob X` for every `X ⊇ A`, then `{a₁} ∈ ob {a₁, a₂}` and
`{a₂} ∈ ob {a₁, a₂}`. -/
theorem single_ob_pair {ob : Set W → Set (Set W)}
    (hcw : Axiom5cWeak ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {a₁ a₂ : W} {A : Set W} (hne : a₁ ≠ a₂) (ha₁ : a₁ ∉ A) (ha₂ : a₂ ∉ A)
    (hpair : ({a₁, a₂} : Set W) ∈ ob {a₁, a₂}) (hA : ∀ X : Set W, A ⊆ X → A ∈ ob X) :
    ({a₁} : Set W) ∈ ob {a₁, a₂} ∧ ({a₂} : Set W) ∈ ob {a₁, a₂} := by
  refine ⟨?_, single_ob_pair_right hcw hd he hne ha₁ ha₂ hpair hA⟩
  have hpair' : ({a₂, a₁} : Set W) ∈ ob {a₂, a₁} := by
    rwa [Set.pair_comm a₂ a₁]
  have h1 := single_ob_pair_right hcw hd he hne.symm ha₂ ha₁ hpair' hA
  rwa [Set.pair_comm a₂ a₁] at h1

/-- Semiglobal impossibility: under `5(a)`, `5(c)`, `5(d)`, and `5(e)`, if `a₁ ≠ a₂` lie
outside `A` and `{a₁, a₂} ∈ ob {a₁, a₂}`, then `A` cannot belong to `ob X` for every
`X ⊇ A`. -/
theorem not_forall_superset_mem_of_pair {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hc : Axiom5c ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {a₁ a₂ : W} {A : Set W} (hne : a₁ ≠ a₂) (ha₁ : a₁ ∉ A) (ha₂ : a₂ ∉ A)
    (hpair : ({a₁, a₂} : Set W) ∈ ob {a₁, a₂}) :
    ¬ ∀ X : Set W, A ⊆ X → A ∈ ob X := by
  intro hA
  obtain ⟨h1, h2⟩ := single_ob_pair hc.to_axiom5cWeak hd he hne ha₁ ha₂ hpair hA
  have hempty : ({a₁} ∩ {a₂} : Set W) ∈ ob {a₁, a₂} := hc {a₁, a₂} {a₁} {a₂} h1 h2
  rw [Set.singleton_inter_eq_empty.mpr (fun h ↦ hne (Set.mem_singleton_iff.mp h))] at hempty
  exact ha {a₁, a₂} hempty

/-- Global impossibility: under `5(a)`–`5(e)`, if `a₁ ≠ a₂` lie outside `A`, then `A` cannot
belong to `ob X` for every `X ⊇ A`. -/
theorem not_forall_superset_mem_of_ne {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hc : Axiom5c ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {a₁ a₂ : W} {A : Set W} (hne : a₁ ≠ a₂) (ha₁ : a₁ ∉ A) (ha₂ : a₂ ∉ A) :
    ¬ ∀ X : Set W, A ⊆ X → A ∈ ob X := by
  intro hA
  let C : Set W := insert a₁ (insert a₂ A)
  have hAC : A ∈ ob C := hA C (Set.subset_insert a₂ A |>.trans (Set.subset_insert a₁ _))
  have hdiff : C \ A = {a₁, a₂} := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, C]
    constructor
    · rintro ⟨rfl | rfl | hwA, hwA'⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hwA' hwA)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, ha₁⟩
      · exact ⟨Or.inr (Or.inl rfl), ha₂⟩
  have hBne : (({a₁, a₂} : Set W) ∩ (C \ A)).Nonempty := by
    rw [hdiff]
    exact ⟨a₁, Or.inl rfl, Or.inl rfl⟩
  have hpair : ({a₁, a₂} : Set W) ∈ ob {a₁, a₂} := by
    have hexpl := conditionalExplosion_of_axioms ha hb hd he A {a₁, a₂} C hAC hBne
    rwa [hdiff] at hexpl
  exact not_forall_superset_mem_of_pair ha hc hd he hne ha₁ ha₂ hpair hA

/-- Context invariance of badness: under `5(b)`, `5(d)`, and `5(e)`, if `a` is bad and
`Y \ {a}` is nonempty, then `Y \ {a} ∈ ob Y`. -/
theorem sdiff_singleton_mem_of_isBad {ob : Set W → Set (Set W)}
    (hb : Axiom5b ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {a : W} (ha : IsBad ob a) {Y : Set W} (hY : (Y \ {a}).Nonempty) :
    Y \ {a} ∈ ob Y := by
  rcases isBad_iff.mp ha with ⟨X, haX, hX⟩
  have hwide : ((X ∪ Y) \ X) ∪ (X \ {a}) ∈ ob (X ∪ Y) :=
    hd X (X \ {a}) (X ∪ Y) (fun _ h ↦ h.1) hX Set.subset_union_left
  have hunion_eq : ((X ∪ Y) \ X) ∪ (X \ {a}) = (X ∪ Y) \ {a} := by
    ext w
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨hwXY, hwX⟩ | ⟨hwX, hwa⟩)
      · exact ⟨hwXY, fun h ↦ hwX (h ▸ haX)⟩
      · exact ⟨Or.inl hwX, hwa⟩
    · rintro ⟨hwX | hwY, hwa⟩
      · exact Or.inr ⟨hwX, hwa⟩
      · classical
        by_cases hwX : w ∈ X
        · exact Or.inr ⟨hwX, hwa⟩
        · exact Or.inl ⟨Or.inr hwY, hwX⟩
  rw [hunion_eq] at hwide
  have hYinter : (Y ∩ ((X ∪ Y) \ {a})).Nonempty := by
    rcases hY with ⟨y, hyY, hya⟩
    exact ⟨y, hyY, Or.inr hyY, hya⟩
  have hnarrow : (X ∪ Y) \ {a} ∈ ob Y :=
    he (X ∪ Y) Y ((X ∪ Y) \ {a}) Set.subset_union_right hwide hYinter
  refine (hb Y ((X ∪ Y) \ {a}) (Y \ {a}) ?_).mp hnarrow
  ext w
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hwa⟩, hwY⟩
    exact ⟨⟨hwY, hwa⟩, hwY⟩
  · rintro ⟨⟨hwY, hwa⟩, _⟩
    exact ⟨⟨Or.inr hwY, hwa⟩, hwY⟩

/-- Propagation of self-obligation: under `5(b)`, `5(d)`, and `5(e)`, if `X ∈ ob X` and `Y`
is nonempty, then `Y ∈ ob Y`. -/
theorem mem_self_of_mem_self {ob : Set W → Set (Set W)}
    (hb : Axiom5b ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {X Y : Set W} (hX : X ∈ ob X) (hY : Y.Nonempty) :
    Y ∈ ob Y := by
  have hwide : ((X ∪ Y) \ X) ∪ X ∈ ob (X ∪ Y) :=
    hd X X (X ∪ Y) Set.Subset.rfl hX Set.subset_union_left
  have hunion_eq : ((X ∪ Y) \ X) ∪ X = X ∪ Y := by
    classical
    ext w
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro (⟨hwXY, _⟩ | hwX)
      · exact hwXY
      · exact Or.inl hwX
    · rintro (hwX | hwY)
      · exact Or.inr hwX
      · by_cases hwX : w ∈ X
        · exact Or.inr hwX
        · exact Or.inl ⟨Or.inr hwY, hwX⟩
  rw [hunion_eq] at hwide
  have hYinter : (Y ∩ (X ∪ Y)).Nonempty := by
    rwa [Set.inter_eq_left.mpr Set.subset_union_right]
  have hnarrow : X ∪ Y ∈ ob Y :=
    he (X ∪ Y) Y (X ∪ Y) Set.subset_union_right hwide hYinter
  refine (hb Y (X ∪ Y) Y ?_).mp hnarrow
  rw [Set.inter_eq_right.mpr Set.subset_union_right, Set.inter_self]

/-- Under `5(b)`, `5(d)`, and `5(e)`, if `X \ {a}` is nonempty and belongs to `ob X`, then
`X ∈ ob X`. -/
theorem mem_self_of_sdiff_singleton_mem {ob : Set W → Set (Set W)}
    (hb : Axiom5b ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {X : Set W} {a : W} (hXne : (X \ {a}).Nonempty) (hX : X \ {a} ∈ ob X) :
    X ∈ ob X := by
  have hself : X \ {a} ∈ ob (X \ {a}) :=
    he X (X \ {a}) (X \ {a}) (fun _ h ↦ h.1) hX (by rwa [Set.inter_self])
  exact mem_self_of_mem_self hb hd he hself (hXne.mono (by rintro _ ⟨hx, _⟩; exact hx))

/-- Under `5(a)`, `5(d)`, and `5(e)`, if `{a}ᶜ ∈ ob Set.univ`, then
`Set.univ ∈ ob Set.univ`. -/
theorem univ_mem_univ_of_compl_singleton_mem {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {a : W} (h : ({a}ᶜ : Set W) ∈ ob Set.univ) :
    Set.univ ∈ ob Set.univ := by
  have hne : ({a}ᶜ : Set W).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h0 ↦ ha Set.univ (h0 ▸ h)
  have hself : ({a}ᶜ : Set W) ∈ ob {a}ᶜ :=
    he Set.univ {a}ᶜ {a}ᶜ (Set.subset_univ _) h (by rwa [Set.inter_self])
  have huniv : (Set.univ \ ({a}ᶜ : Set W)) ∪ {a}ᶜ ∈ ob Set.univ :=
    hd {a}ᶜ {a}ᶜ Set.univ Set.Subset.rfl hself (Set.subset_univ _)
  have huniv_eq : (Set.univ \ ({a}ᶜ : Set W)) ∪ {a}ᶜ = Set.univ := by
    classical
    ext w
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_compl_iff]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    by_cases hw : w ∈ ({a} : Set W)
    · exact Or.inl (not_not.mpr hw)
    · exact Or.inr hw
  rwa [huniv_eq] at huniv

/-- Under `5(a)`, `5(b)`, `5(d)`, and `5(e)`, if `a` is bad then `{a} ∈ ob {a}`. -/
theorem singleton_mem_singleton_of_isBad {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {a : W} (hbad : IsBad ob a) :
    ({a} : Set W) ∈ ob {a} := by
  rcases isBad_iff.mp hbad with ⟨X, _, hX⟩
  have hne : (X \ {a}).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h0 ↦ ha X (h0 ▸ hX)
  have hXX : X ∈ ob X := mem_self_of_sdiff_singleton_mem hb hd he hne hX
  exact mem_self_of_mem_self hb hd he hXX (Set.singleton_nonempty a)

/-- Under `5(b)`, `5(d)`, and `5(e)`, if `a` is bad and `X` is a nonempty set distinct from
`{a}`, then `X ∈ ob X`. -/
theorem mem_self_of_isBad_of_ne {ob : Set W → Set (Set W)}
    (hb : Axiom5b ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {a : W} (hbad : IsBad ob a) {X : Set W} (hXne : X ≠ {a}) (hX : X.Nonempty) :
    X ∈ ob X := by
  have hdiff_ne : (X \ {a}).Nonempty := by
    by_contra h0
    have hsub : X ⊆ {a} := fun x hxX ↦ by
      by_contra hxa
      exact h0 ⟨x, hxX, hxa⟩
    exact hXne (hX.subset_singleton_iff.mp hsub)
  have hmem : X \ {a} ∈ ob X := sdiff_singleton_mem_of_isBad hb hd he hbad hdiff_ne
  exact mem_self_of_sdiff_singleton_mem hb hd he hdiff_ne hmem

/-- Under `5(a)`, `5(b)`, `5(d)`, and `5(e)`, if there exists a bad world then `X ∈ ob X` for
every nonempty `X`. -/
theorem mem_self_of_isBad {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    (hbad : ∃ a : W, IsBad ob a) {X : Set W} (hX : X.Nonempty) :
    X ∈ ob X := by
  rcases hbad with ⟨a, ha_bad⟩
  exact mem_self_of_mem_self hb hd he (singleton_mem_singleton_of_isBad ha hb hd he ha_bad) hX

/-- Global-to-local reduction: under `5(a)`, `5(d)`, and `5(e)`, if every globally
obligatory set has a subsingleton complement, then whenever `B ⊆ C` and `B ∈ ob C`, the
difference `C \ B` is a subsingleton. -/
theorem sdiff_subsingleton_of_global {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    (hglobal : ∀ A : Set W, (∀ X : Set W, A ⊆ X → A ∈ ob X) → Aᶜ.Subsingleton)
    {B C : Set W} (hBC : B ⊆ C) (hmem : B ∈ ob C) :
    (C \ B).Subsingleton := by
  let A : Set W := (Set.univ \ C) ∪ B
  have hAuniv : A ∈ ob Set.univ := hd C B Set.univ hBC hmem (Set.subset_univ C)
  have hBne : B.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h0 ↦ ha C (h0 ▸ hmem)
  have hAne : A.Nonempty := hBne.mono Set.subset_union_right
  have hAall : ∀ X : Set W, A ⊆ X → A ∈ ob X := by
    intro X hAX
    have hXAne : (X ∩ A).Nonempty := by
      rwa [Set.inter_eq_right.mpr hAX]
    exact he Set.univ X A (Set.subset_univ X) hAuniv hXAne
  have hAc : Aᶜ.Subsingleton := hglobal A hAall
  have hAc_eq : Aᶜ = C \ B := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, Set.mem_univ, true_and,
      not_or, not_not, A]
  rwa [← hAc_eq]

/-- Global cosubsingleton law: under `5(a)`–`5(e)`, if `A ∈ ob X` for every `X ⊇ A`, then
`Aᶜ` is a subsingleton. -/
theorem compl_subsingleton_of_forall_superset_mem {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hc : Axiom5c ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {A : Set W} (hA : ∀ X : Set W, A ⊆ X → A ∈ ob X) :
    Aᶜ.Subsingleton := by
  classical
  intro a₁ ha₁ a₂ ha₂
  by_contra hne
  exact not_forall_superset_mem_of_ne ha hb hc hd he hne ha₁ ha₂ hA

/-- Local subsingleton law: under `5(a)`–`5(e)`, if `B ⊆ C` and `B ∈ ob C`, then `C \ B` is a
subsingleton. -/
theorem sdiff_subsingleton_of_mem {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hc : Axiom5c ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {B C : Set W} (hBC : B ⊆ C) (hmem : B ∈ ob C) :
    (C \ B).Subsingleton :=
  sdiff_subsingleton_of_global ha hd he
    (fun _ hA ↦ compl_subsingleton_of_forall_superset_mem ha hb hc hd he hA) hBC hmem

/-! ### Model Identification -/

/-- Under `5(a)`, `5(b)`, and `5(e)`, every quasibad world is bad. -/
theorem isBad_of_isQuasibad {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (he : Axiom5e ob)
    {a : W} (hq : IsQuasibad ob a) :
    IsBad ob a := by
  rcases isQuasibad_iff.mp hq with ⟨X, Y, haX, haY, hYX⟩
  have hXY : X ∩ Y ∈ ob X := hb.inter_mem hYX
  have hXYne : (X ∩ Y).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h0 ↦ ha X (h0 ▸ hXY)
  let Z : Set W := insert a (X ∩ Y)
  have hZX : Z ⊆ X := Set.insert_subset haX Set.inter_subset_left
  have hZYne : (Z ∩ Y).Nonempty := by
    rcases hXYne with ⟨x, hxX, hxY⟩
    exact ⟨x, Or.inr ⟨hxX, hxY⟩, hxY⟩
  have hYZ : Y ∈ ob Z := he X Z Y hZX hYX hZYne
  have hYZeq : Y ∩ Z = (Z \ {a}) ∩ Z := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Z]
    constructor
    · rintro ⟨hwY, rfl | hwXY⟩
      · exact False.elim (haY hwY)
      · exact ⟨⟨Or.inr hwXY, fun h ↦ haY (h ▸ hwY)⟩, Or.inr hwXY⟩
    · rintro ⟨⟨rfl | hwXY, hwa⟩, _⟩
      · exact False.elim (hwa rfl)
      · exact ⟨hwXY.2, Or.inr hwXY⟩
  have hZmem : Z \ {a} ∈ ob Z := (hb Z Y (Z \ {a}) hYZeq).mp hYZ
  exact isBad_iff.mpr ⟨Z, Set.mem_insert a (X ∩ Y), hZmem⟩

/-- Uniqueness of bad worlds: under `5(a)`–`5(e)`, there is at most one bad world. -/
theorem isBad_unique {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hc : Axiom5c ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {a b : W} (ha_bad : IsBad ob a) (hb_bad : IsBad ob b) :
    a = b := by
  classical
  by_contra hab
  let Y : Set W := {a, b}
  have hYa : Y \ {a} = {b} := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Y]
    constructor
    · rintro ⟨rfl | rfl, hwa⟩
      · exact False.elim (hwa rfl)
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, fun h ↦ hab h.symm⟩
  have hYb : Y \ {b} = {a} := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Y]
    constructor
    · rintro ⟨rfl | rfl, hwb⟩
      · rfl
      · exact False.elim (hwb rfl)
    · rintro rfl
      exact ⟨Or.inl rfl, hab⟩
  have hbY : ({b} : Set W) ∈ ob Y := by
    rw [← hYa]
    exact sdiff_singleton_mem_of_isBad hb hd he ha_bad (by rw [hYa]; exact Set.singleton_nonempty b)
  have haY : ({a} : Set W) ∈ ob Y := by
    rw [← hYb]
    exact sdiff_singleton_mem_of_isBad hb hd he hb_bad (by rw [hYb]; exact Set.singleton_nonempty a)
  have hempty : ({a} ∩ {b} : Set W) ∈ ob Y := hc Y {a} {b} haY hbY
  rw [Set.singleton_inter_eq_empty.mpr (fun h ↦ hab (Set.mem_singleton_iff.mp h))] at hempty
  exact ha Y hempty

private lemma isBad_of_mem_sdiff_explosion {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {B X : Set W} (hmem : B ∈ ob X) {b₁ b₂ : W}
    (hb₁ : b₁ ∈ X \ B) (hb₂ : b₂ ∈ X \ B) (hne : b₁ ≠ b₂) :
    IsBad ob b₂ := by
  have hexpl : ({b₁} : Set W) ∈ ob (X \ B) :=
    conditionalExplosion_of_axioms ha hb hd he B {b₁} X hmem ⟨b₁, rfl, hb₁⟩
  have hnarrow : ({b₁} : Set W) ∈ ob {b₁, b₂} :=
    he (X \ B) {b₁, b₂} {b₁} (Set.pair_subset hb₁ hb₂) hexpl ⟨b₁, Or.inl rfl, rfl⟩
  have hdiff : ({b₁, b₂} : Set W) \ {b₂} = {b₁} := by
    ext w
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hwb₂⟩
      · rfl
      · exact False.elim (hwb₂ rfl)
    · rintro rfl
      exact ⟨Or.inl rfl, hne⟩
  exact isBad_iff.mpr ⟨{b₁, b₂}, Or.inr rfl, hdiff.symm ▸ hnarrow⟩

/-- Sharp intersection dichotomy: under `5(a)`, `5(b)`, `5(d)`, `5(e)`, and uniqueness of bad
worlds, if `a` is bad and `X ∩ Y ∈ ob X`, then `X ∩ Y = X` or `X ∩ Y = X \ {a}`. -/
theorem inter_eq_self_or_sdiff_singleton_of_isBad {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    (huniq : ∀ b₁ b₂ : W, IsBad ob b₁ → IsBad ob b₂ → b₁ = b₂)
    {a : W} (ha_bad : IsBad ob a) {X Y : Set W} (hmem : X ∩ Y ∈ ob X) :
    X ∩ Y = X ∨ X ∩ Y = X \ {a} := by
  classical
  have hsub : (X \ (X ∩ Y)).Subsingleton := by
    intro b₁ hb₁ b₂ hb₂
    by_contra hne
    have hb2_bad : IsBad ob b₂ :=
      isBad_of_mem_sdiff_explosion ha hb hd he hmem hb₁ hb₂ hne
    have hb1_bad : IsBad ob b₁ :=
      isBad_of_mem_sdiff_explosion ha hb hd he hmem hb₂ hb₁ (fun h ↦ hne h.symm)
    exact hne (huniq b₁ b₂ hb1_bad hb2_bad)
  rcases hsub.eq_empty_or_singleton with h0 | ⟨b, hb_eq⟩
  · left
    refine Set.Subset.antisymm Set.inter_subset_left fun x hxX ↦ ?_
    by_contra hxXY
    have hx_mem : x ∈ (∅ : Set W) := h0 ▸ ⟨hxX, hxXY⟩
    exact hx_mem
  · right
    have hb_mem : b ∈ X \ (X ∩ Y) := hb_eq ▸ Set.mem_singleton b
    have hXdiff_eq : X \ {b} = X ∩ Y := by
      ext w
      constructor
      · rintro ⟨hwX, hwb⟩
        by_contra hwXY
        have hw_mem : w ∈ ({b} : Set W) := hb_eq ▸ ⟨hwX, hwXY⟩
        exact hwb hw_mem
      · rintro ⟨hwX, hwY⟩
        exact ⟨hwX, fun hwb ↦
          hb_mem.2 ⟨(Set.mem_singleton_iff.mp hwb) ▸ hwX, (Set.mem_singleton_iff.mp hwb) ▸ hwY⟩⟩
    have hb_bad : IsBad ob b := isBad_iff.mpr ⟨X, hb_mem.1, hXdiff_eq.symm ▸ hmem⟩
    have hba : b = a := huniq b a hb_bad ha_bad
    rw [← hba]
    exact hXdiff_eq.symm

/-- Under `5(a)`–`5(e)`, if `a` is bad and `X ∩ Y ∈ ob X`, then `X ∩ Y = X` or
`X ∩ Y = X \ {a}`. -/
theorem inter_eq_self_or_sdiff_singleton_of_cj97 {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hc : Axiom5c ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {a : W} (ha_bad : IsBad ob a) {X Y : Set W} (hmem : X ∩ Y ∈ ob X) :
    X ∩ Y = X ∨ X ∩ Y = X \ {a} :=
  inter_eq_self_or_sdiff_singleton_of_isBad ha hb hd he
    (fun _ _ h₁ h₂ ↦ isBad_unique ha hb hc hd he h₁ h₂) ha_bad hmem

/-- Under `5(a)`, `5(b)`, `5(d)`, and `5(e)`, if `a` is bad then `avoidOnly a X ⊆ ob X` for
every context `X`. -/
theorem avoidOnly_subset_of_isBad {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {a : W} (ha_bad : IsBad ob a) :
    ∀ X : Set W, avoidOnly a X ⊆ ob X := by
  classical
  intro X Y hY
  rw [mem_avoidOnly_iff] at hY
  rcases hY with ⟨hXYne, hsub⟩
  have hXne : X.Nonempty := hXYne.left
  by_cases haY : a ∈ Y
  · have hXY : X ⊆ Y := fun x hxX ↦ by
      by_cases hxa : x = a
      · exact hxa ▸ haY
      · exact (hsub ⟨hxX, hxa⟩).2
    have hXX : X ∈ ob X := mem_self_of_isBad ha hb hd he ⟨a, ha_bad⟩ hXne
    exact (hb X Y X (by rw [Set.inter_eq_right.mpr hXY, Set.inter_self])).mpr hXX
  · have hXdiff : X \ {a} = X ∩ Y := by
      ext x
      constructor
      · exact fun hx ↦ hsub hx
      · rintro ⟨hxX, hxY⟩
        exact ⟨hxX, fun hxa ↦ haY (hxa ▸ hxY)⟩
    have hdiff_ne : (X \ {a}).Nonempty := hXdiff ▸ hXYne
    have hmem : X \ {a} ∈ ob X := sdiff_singleton_mem_of_isBad hb hd he ha_bad hdiff_ne
    refine (hb X Y (X \ {a}) ?_).mpr hmem
    rw [Set.inter_comm Y X, ← hXdiff, Set.inter_eq_left.mpr (by rintro _ ⟨hx, _⟩; exact hx)]

/-- Under `5(a)`–`5(e)`, if `a` is bad then `ob X ⊆ avoidOnly a X` for every context `X`. -/
theorem subset_avoidOnly_of_isBad {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hc : Axiom5c ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {a : W} (ha_bad : IsBad ob a) :
    ∀ X : Set W, ob X ⊆ avoidOnly a X := by
  intro X Y hYX
  have hXY : X ∩ Y ∈ ob X := hb.inter_mem hYX
  have hXYne : (X ∩ Y).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h0 ↦ ha X (h0 ▸ hXY)
  refine mem_avoidOnly_iff.mpr ⟨hXYne, ?_⟩
  rcases inter_eq_self_or_sdiff_singleton_of_cj97 ha hb hc hd he ha_bad hXY with h | h
  · rw [h]
    exact fun _ hx ↦ hx.1
  · rw [h]

/-- Under `5(a)`–`5(e)`, if `a` is bad then `ob = avoidOnly a`. -/
theorem eq_avoidOnly_of_isBad {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hc : Axiom5c ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    {a : W} (ha_bad : IsBad ob a) :
    ob = avoidOnly a :=
  funext fun X ↦ Set.Subset.antisymm
    (subset_avoidOnly_of_isBad ha hb hc hd he ha_bad X)
    (avoidOnly_subset_of_isBad ha hb hd he ha_bad X)

/-- Under `5(a)`, `5(b)`, `5(d)`, and `5(e)`, if `ob ≠ noObligations` and no world is
quasibad, then `ob = avoidNone`. -/
theorem eq_avoidNone_of_ne_noObligations_of_not_isQuasibad {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hd : Axiom5d ob) (he : Axiom5e ob)
    (hne : ob ≠ noObligations) (hnoq : ∀ a : W, ¬ IsQuasibad ob a) :
    ob = avoidNone := by
  have hex : ∃ X₀ Y₀ : Set W, Y₀ ∈ ob X₀ := by
    by_contra h
    push Not at h
    apply hne
    ext X Y
    simp only [mem_noObligations_iff, iff_false]
    exact h X Y
  rcases hex with ⟨X₀, Y₀, hY₀X₀⟩
  have hX₀Y₀ : X₀ ⊆ Y₀ := by
    intro x hxX₀
    by_contra hxY₀
    exact hnoq x (isQuasibad_iff.mpr ⟨X₀, Y₀, hxX₀, hxY₀, hY₀X₀⟩)
  have hX₀X₀ : X₀ ∈ ob X₀ :=
    (hb X₀ Y₀ X₀ (by rw [Set.inter_eq_right.mpr hX₀Y₀, Set.inter_self])).mp hY₀X₀
  ext X Y
  rw [mem_avoidNone_iff]
  constructor
  · intro hYX
    have hXY : X ⊆ Y := by
      intro x hxX
      by_contra hxY
      exact hnoq x (isQuasibad_iff.mpr ⟨X, Y, hxX, hxY, hYX⟩)
    have hXne : X.Nonempty := by
      refine Set.nonempty_iff_ne_empty.mpr fun h0 ↦ ha X ?_
      refine (hb X Y ∅ ?_).mp hYX
      simp only [h0, Set.inter_empty]
    exact ⟨hXne, hXY⟩
  · rintro ⟨hXne, hXY⟩
    have hXX : X ∈ ob X := mem_self_of_mem_self hb hd he hX₀X₀ hXne
    exact (hb X X Y (by rw [Set.inter_self, Set.inter_eq_right.mpr hXY])).mp hXX

/-! ### Classification Theorem, Mutual Exclusivity, and Independence of Axioms -/

/-- Classification of `CJ97` models: every dyadic obligation operator satisfying axioms
`5(a)`–`5(e)` over an arbitrary world carrier `W` equals `noObligations`, `avoidNone`, or
`avoidOnly a` for a bad world `a ∈ W`. -/
theorem cj97_classification {ob : Set W → Set (Set W)}
    (ha : Axiom5a ob) (hb : Axiom5b ob) (hc : Axiom5c ob) (hd : Axiom5d ob) (he : Axiom5e ob) :
    ob = noObligations ∨ ob = avoidNone ∨ ∃ a : W, IsBad ob a ∧ ob = avoidOnly a := by
  classical
  by_cases hbad : ∃ a : W, IsBad ob a
  · rcases hbad with ⟨a, ha_bad⟩
    exact Or.inr (Or.inr ⟨a, ha_bad, eq_avoidOnly_of_isBad ha hb hc hd he ha_bad⟩)
  · have hnoq : ∀ a : W, ¬ IsQuasibad ob a :=
      fun a hq ↦ hbad ⟨a, isBad_of_isQuasibad ha hb he hq⟩
    by_cases hne : ob = noObligations
    · exact Or.inl hne
    · exact Or.inr (Or.inl (eq_avoidNone_of_ne_noObligations_of_not_isQuasibad
        ha hb hd he hne hnoq))

/-- Full characterization of `CJ97` models: an operator satisfies `5(a)`–`5(e)` if and only if
it equals `noObligations`, `avoidNone`, or `avoidOnly a` for some world `a : W`. -/
theorem cj97_axioms_iff_classification {ob : Set W → Set (Set W)} :
    (Axiom5a ob ∧ Axiom5b ob ∧ Axiom5c ob ∧ Axiom5d ob ∧ Axiom5e ob) ↔
      (ob = noObligations ∨ ob = avoidNone ∨ ∃ a : W, ob = avoidOnly a) := by
  constructor
  · rintro ⟨ha, hb, hc, hd, he⟩
    rcases cj97_classification ha hb hc hd he with h | h | ⟨a, _, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨a, h⟩)
  · rintro (rfl | rfl | ⟨a, rfl⟩)
    · exact ⟨axiom5a_noObligations, axiom5b_noObligations, axiom5c_noObligations,
        axiom5d_noObligations, axiom5e_noObligations⟩
    · exact ⟨axiom5a_avoidNone, axiom5b_avoidNone, axiom5c_avoidNone,
        axiom5d_avoidNone, axiom5e_avoidNone⟩
    · exact ⟨axiom5a_avoidOnly a, axiom5b_avoidOnly a, axiom5c_avoidOnly a,
        axiom5d_avoidOnly a, axiom5e_avoidOnly a⟩

/-- `noObligations` admits no bad world. -/
theorem not_isBad_noObligations (a : W) :
    ¬ IsBad (noObligations : Set W → Set (Set W)) a := by
  rintro hbad
  rcases isBad_iff.mp hbad with ⟨_, _, hX⟩
  exact mem_noObligations_iff.mp hX

/-- `avoidNone` admits no bad world. -/
theorem not_isBad_avoidNone (a : W) :
    ¬ IsBad (avoidNone : Set W → Set (Set W)) a := by
  intro hbad
  rcases isBad_iff.mp hbad with ⟨X, haX, hX⟩
  exact ((mem_avoidNone_iff.mp hX).2 haX).2 rfl

/-- Whenever there exists a world `b ≠ a`, `a` is bad for `avoidOnly a`. -/
theorem isBad_avoidOnly_of_ne {a b : W} (hne : b ≠ a) :
    IsBad (avoidOnly a) a := by
  refine isBad_iff.mpr ⟨{a, b}, Or.inl rfl, mem_avoidOnly_iff.mpr ⟨?_, fun x hx ↦ ⟨hx.1, hx⟩⟩⟩
  exact ⟨b, Or.inr rfl, Or.inr rfl, hne⟩

/-- Under `5(a)`, the existence of a bad world forces `Nontrivial W` (`|W| ≥ 2`). -/
theorem nontrivial_of_isBad {ob : Set W → Set (Set W)} (ha : Axiom5a ob)
    {a : W} (hbad : IsBad ob a) : Nontrivial W := by
  rcases isBad_iff.mp hbad with ⟨X, _, hX⟩
  have hne : (X \ {a}).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h0 ↦ ha X (h0 ▸ hX)
  rcases hne with ⟨b, _, hba⟩
  exact ⟨⟨b, a, hba⟩⟩

/-- When `W` is nonempty, `noObligations ≠ avoidNone`. -/
theorem noObligations_ne_avoidNone [Nonempty W] :
    (noObligations : Set W → Set (Set W)) ≠ avoidNone := by
  intro h
  have hmem : Set.univ ∈ (avoidNone : Set W → Set (Set W)) Set.univ :=
    mem_avoidNone_iff.mpr ⟨Set.univ_nonempty, Set.Subset.rfl⟩
  rw [← h] at hmem
  exact mem_noObligations_iff.mp hmem

/-- When `W` is empty, `noObligations = avoidNone`. -/
theorem noObligations_eq_avoidNone [IsEmpty W] :
    (noObligations : Set W → Set (Set W)) = avoidNone := by
  ext X Y
  simp only [mem_noObligations_iff, mem_avoidNone_iff, false_iff, not_and]
  intro hXne _
  rcases hXne with ⟨x, _⟩
  exact IsEmpty.false x

/-- When `W` is a subsingleton, `avoidOnly e = avoidNone` for every `e : W`. -/
theorem avoidOnly_eq_avoidNone [Subsingleton W] (e : W) :
    avoidOnly e = avoidNone := by
  ext X Y
  simp only [mem_avoidOnly_iff, mem_avoidNone_iff]
  constructor
  · rintro ⟨⟨x, hxX, hxY⟩, _⟩
    exact ⟨⟨x, hxX⟩, fun z _ ↦ (Subsingleton.elim z x).symm ▸ hxY⟩
  · rintro ⟨⟨x, hxX⟩, hXY⟩
    exact ⟨⟨x, hxX, hXY hxX⟩, fun z ⟨hzX, _⟩ ↦ ⟨hzX, hXY hzX⟩⟩

/-- For every `a : W`, `avoidOnly a ≠ noObligations`. -/
theorem avoidOnly_ne_noObligations (a : W) :
    avoidOnly a ≠ noObligations := by
  intro h
  have hmem : ({a} : Set W) ∈ avoidOnly a {a} :=
    mem_avoidOnly_iff.mpr ⟨⟨a, rfl, rfl⟩, fun _ hx ↦ False.elim (hx.2 hx.1)⟩
  rw [h] at hmem
  exact mem_noObligations_iff.mp hmem

/-- Whenever `b ≠ a`, `avoidOnly a ≠ avoidNone`. -/
theorem avoidOnly_ne_avoidNone_of_ne {a b : W} (hne : b ≠ a) :
    avoidOnly a ≠ avoidNone := by
  intro h
  have hbad : IsBad (avoidOnly a) a := isBad_avoidOnly_of_ne hne
  rw [h] at hbad
  exact not_isBad_avoidNone a hbad

/-- Independence of `5(a)`: on `Fin 1`, `fun _ ↦ Set.univ` satisfies `5(b)`–`5(e)` and
falsifies `5(a)`. -/
theorem exists_not_axiom5a_of_5bcde :
    ∃ ob : Set (Fin 1) → Set (Set (Fin 1)),
      ¬ Axiom5a ob ∧ Axiom5b ob ∧ Axiom5c ob ∧ Axiom5d ob ∧ Axiom5e ob :=
  ⟨fun _ ↦ Set.univ,
    fun ha ↦ axiom5a_iff.mp ha ∅ trivial,
    axiom5b_iff.mpr fun _ _ _ _ ↦ Iff.rfl,
    axiom5c_iff.mpr fun _ _ _ _ _ ↦ trivial,
    axiom5d_iff.mpr fun _ _ _ _ _ _ ↦ trivial,
    axiom5e_iff.mpr fun _ _ _ _ _ _ ↦ trivial⟩

/-- Independence of `5(b)`: on `Fin 2`, `fun X ↦ {Y | X.Nonempty ∧ Y = Set.univ}` satisfies
`5(a)` and `5(c)`–`5(e)` while falsifying `5(b)`. -/
theorem exists_not_axiom5b_of_5acde :
    ∃ ob : Set (Fin 2) → Set (Set (Fin 2)),
      Axiom5a ob ∧ ¬ Axiom5b ob ∧ Axiom5c ob ∧ Axiom5d ob ∧ Axiom5e ob := by
  let ob : Set (Fin 2) → Set (Set (Fin 2)) := fun X ↦ {Y | X.Nonempty ∧ Y = Set.univ}
  refine ⟨ob, ?_, ?_, ?_, ?_, ?_⟩
  · refine axiom5a_iff.mpr fun X h ↦ ?_
    have h0 : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := h.2 ▸ Set.mem_univ (0 : Fin 2)
    exact h0
  · intro hb
    have hiff := axiom5b_iff.mp hb {0} Set.univ {0} (by rw [Set.univ_inter, Set.inter_self])
    have hmem : ({0} : Set (Fin 2)) ∈ ob {0} :=
      hiff.mp ⟨⟨0, rfl⟩, rfl⟩
    have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hmem.2 ▸ Set.mem_univ (1 : Fin 2)
    exact (by decide : (1 : Fin 2) ≠ 0) h1
  · refine axiom5c_iff.mpr fun _ _ _ ⟨hX, hY⟩ ⟨_, hZ⟩ ↦ ⟨hX, ?_⟩
    rw [hY, hZ, Set.inter_self]
  · refine axiom5d_iff.mpr fun X Y Z hYX ⟨_, hY⟩ hXZ ↦ ?_
    have hZ : Z = Set.univ := Set.univ_subset_iff.mp ((hY ▸ hYX).trans hXZ)
    have hU : (Z \ X) ∪ Y = Set.univ :=
      Set.univ_subset_iff.mp ((hY ▸ Set.subset_union_right))
    exact ⟨hZ ▸ Set.univ_nonempty, hU⟩
  · refine axiom5e_iff.mpr fun _ _ _ _ ⟨_, hZ⟩ hYZ ↦ ⟨hYZ.left, hZ⟩

/-- Independence of `5(c)`: on `Fin 2`, `fun X ↦ {Y | (X ∩ Y).Nonempty}` satisfies `5(a)`,
`5(b)`, weak aggregation `5(c⁻)`, `5(d)`, and `5(e)` while falsifying strong aggregation
`5(c)`. -/
theorem exists_not_axiom5c_of_5abde :
    ∃ ob : Set (Fin 2) → Set (Set (Fin 2)),
      Axiom5a ob ∧ Axiom5b ob ∧ Axiom5cWeak ob ∧ ¬ Axiom5c ob ∧ Axiom5d ob ∧ Axiom5e ob := by
  let ob : Set (Fin 2) → Set (Set (Fin 2)) := fun X ↦ {Y | (X ∩ Y).Nonempty}
  refine ⟨ob, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine axiom5a_iff.mpr fun X ⟨x, _, hx⟩ ↦ hx
  · refine axiom5b_iff.mpr fun X Y Z heq ↦ ?_
    have hXY : X ∩ Y = X ∩ Z := by rw [Set.inter_comm X Y, heq, Set.inter_comm Z X]
    change (X ∩ Y).Nonempty ↔ (X ∩ Z).Nonempty
    rw [hXY]
  · refine axiom5cWeak_iff.mpr fun _ _ _ _ _ ⟨x, ⟨hxX, hxY⟩, hxZ⟩ ↦ ⟨x, hxX, hxY, hxZ⟩
  · intro hc
    have h01 : ({0} ∩ {1} : Set (Fin 2)) ∈ ob Set.univ :=
      axiom5c_iff.mp hc Set.univ {0} {1} ⟨0, trivial, rfl⟩ ⟨1, trivial, rfl⟩
    rcases h01 with ⟨x, _, hx0, hx1⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (hx0.symm.trans hx1)
  · refine axiom5d_iff.mpr fun _ _ _ _ ⟨x, hxX, hxY⟩ hXZ ↦ ⟨x, hXZ hxX, Or.inr hxY⟩
  · refine axiom5e_iff.mpr fun _ _ _ _ _ hYZ ↦ hYZ

/-- Independence of `5(d)`: on `Fin 2`, `fun X ↦ {Y | X = {0} ∧ 0 ∈ Y}` satisfies `5(a)`–`5(c)`
and `5(e)` while falsifying `5(d)`. -/
theorem exists_not_axiom5d_of_5abce :
    ∃ ob : Set (Fin 2) → Set (Set (Fin 2)),
      Axiom5a ob ∧ Axiom5b ob ∧ Axiom5c ob ∧ ¬ Axiom5d ob ∧ Axiom5e ob := by
  let ob : Set (Fin 2) → Set (Set (Fin 2)) := fun X ↦ {Y | X = {0} ∧ (0 : Fin 2) ∈ Y}
  refine ⟨ob, ?_, ?_, ?_, ?_, ?_⟩
  · refine axiom5a_iff.mpr fun _ ⟨_, h0⟩ ↦ h0
  · refine axiom5b_iff.mpr fun X Y Z heq ↦ ?_
    classical
    by_cases hX : X = {0}
    · subst hX
      have h0 : (0 : Fin 2) ∈ Y ↔ (0 : Fin 2) ∈ Z := by
        constructor
        · intro h0Y
          have hmem : (0 : Fin 2) ∈ Y ∩ {0} := ⟨h0Y, rfl⟩
          rw [heq] at hmem
          exact hmem.1
        · intro h0Z
          have hmem : (0 : Fin 2) ∈ Z ∩ {0} := ⟨h0Z, rfl⟩
          rw [← heq] at hmem
          exact hmem.1
      change (({0} : Set (Fin 2)) = {0} ∧ (0 : Fin 2) ∈ Y) ↔
        (({0} : Set (Fin 2)) = {0} ∧ (0 : Fin 2) ∈ Z)
      simp only [true_and, h0]
    · change (X = {0} ∧ (0 : Fin 2) ∈ Y) ↔ (X = {0} ∧ (0 : Fin 2) ∈ Z)
      simp only [hX, false_and]
  · refine axiom5c_iff.mpr fun _ _ _ ⟨hX, h0Y⟩ ⟨_, h0Z⟩ ↦ ⟨hX, h0Y, h0Z⟩
  · intro hd
    have hmem : ((Set.univ \ ({0} : Set (Fin 2))) ∪ {0}) ∈ ob Set.univ :=
      axiom5d_iff.mp hd {0} {0} Set.univ Set.Subset.rfl ⟨rfl, rfl⟩ (Set.subset_univ _)
    have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hmem.1 ▸ Set.mem_univ (1 : Fin 2)
    exact (by decide : (1 : Fin 2) ≠ 0) h1
  · refine axiom5e_iff.mpr fun X Y Z hYX ⟨hX, h0Z⟩ hYZ ↦ ?_
    have hY0 : Y = {0} := (hYZ.left.subset_singleton_iff).mp (hX ▸ hYX)
    exact ⟨hY0, h0Z⟩

/-- Independence of `5(e)`: on `Fin 2`, `fun X ↦ {Y | X = Set.univ ∧ Y = Set.univ}` satisfies
`5(a)`–`5(d)` while falsifying `5(e)`. -/
theorem exists_not_axiom5e_of_5abcd :
    ∃ ob : Set (Fin 2) → Set (Set (Fin 2)),
      Axiom5a ob ∧ Axiom5b ob ∧ Axiom5c ob ∧ Axiom5d ob ∧ ¬ Axiom5e ob := by
  let ob : Set (Fin 2) → Set (Set (Fin 2)) := fun X ↦ {Y | X = Set.univ ∧ Y = Set.univ}
  refine ⟨ob, ?_, ?_, ?_, ?_, ?_⟩
  · refine axiom5a_iff.mpr fun _ ⟨_, h0⟩ ↦ ?_
    have hmem : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := h0 ▸ Set.mem_univ (0 : Fin 2)
    exact hmem
  · refine axiom5b_iff.mpr fun X Y Z heq ↦ ?_
    classical
    by_cases hX : X = Set.univ
    · subst hX
      rw [Set.inter_univ, Set.inter_univ] at heq
      change (Set.univ = (Set.univ : Set (Fin 2)) ∧ Y = Set.univ) ↔
        (Set.univ = (Set.univ : Set (Fin 2)) ∧ Z = Set.univ)
      rw [heq]
    · change (X = Set.univ ∧ Y = Set.univ) ↔ (X = Set.univ ∧ Z = Set.univ)
      simp only [hX, false_and]
  · refine axiom5c_iff.mpr fun _ _ _ ⟨hX, hY⟩ ⟨_, hZ⟩ ↦ ⟨hX, ?_⟩
    rw [hY, hZ, Set.inter_self]
  · refine axiom5d_iff.mpr fun X Y Z hYX ⟨hX, hY⟩ hXZ ↦ ?_
    have hZ : Z = Set.univ := Set.univ_subset_iff.mp (hX ▸ hXZ)
    have hU : (Z \ X) ∪ Y = Set.univ := Set.univ_subset_iff.mp (hY ▸ Set.subset_union_right)
    exact ⟨hZ, hU⟩
  · intro he
    have hmem : Set.univ ∈ ob ({0} : Set (Fin 2)) :=
      axiom5e_iff.mp he Set.univ {0} Set.univ (Set.subset_univ _) ⟨rfl, rfl⟩
        ⟨0, rfl, Set.mem_univ _⟩
    have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := hmem.1 ▸ Set.mem_univ (1 : Fin 2)
    exact (by decide : (1 : Fin 2) ≠ 0) h1

end PaperLib.Deontic
