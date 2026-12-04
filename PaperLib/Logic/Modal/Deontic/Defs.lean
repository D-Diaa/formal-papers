module

public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Bounds.Defs

/-!
# Carmo–Jones Dyadic Deontic Logic: Semantic Conditions, Oughts, and Canonical Models

This module formalizes the set-theoretic semantics of Carmo–Jones dyadic deontic logic over an
arbitrary world carrier `W : Type w`, working directly on obligation maps
$\mathrm{ob} : \mathcal{P}(W) \to \mathcal{P}(\mathcal{P}(W))$:

- **Carmo–Jones semantic conditions**: axioms `5(a)`, `5(b)`, `5(c⁻)`, `5(c)`, `5(d)`, `5(e)`,
  `5(f)`, and `5(g)` (`PaperLib.Deontic.Axiom5a`–`PaperLib.Deontic.Axiom5g`,
  `PaperLib.Deontic.Axiom5cWeak`), together with basic closure properties
  (`PaperLib.Deontic.Axiom5b.mem_iff_inter_mem`, `PaperLib.Deontic.Axiom5b.inter_mem`,
  `PaperLib.Deontic.Axiom5c.to_axiom5cWeak`, and the derivation
  `PaperLib.Deontic.axiom5f_of_axiom5b_axiom5c_axiom5d` of `5(f)` from `5(b)`, `5(c)`, and `5(d)`).
- **Conditional obligations and canonical models**: Carmo–Jones conditional obligation
  `PaperLib.Deontic.Ought`, the three CJ97 classification models `PaperLib.Deontic.noObligations`,
  `PaperLib.Deontic.avoidNone`, and `PaperLib.Deontic.avoidOnly`, and the prioritized
  contrary-to-duty models `PaperLib.Deontic.canon2` (upward-closed) and
  `PaperLib.Deontic.canon2II` (exact intersection).
- **Axiom satisfaction, least-model theorems, and non-vacuity**: axiom satisfaction for each
  canonical model, least-model characterizations `PaperLib.Deontic.isLeast_canon2`,
  `PaperLib.Deontic.isLeast_canon2_abcd`, and `PaperLib.Deontic.isLeast_canon2II`, and concrete
  non-degenerate inhabitation and distinctness witnesses on `Fin 4`.

## Main declarations

- `PaperLib.Deontic.Axiom5a`, `PaperLib.Deontic.Axiom5b`, `PaperLib.Deontic.Axiom5cWeak`,
  `PaperLib.Deontic.Axiom5c`, `PaperLib.Deontic.Axiom5d`, `PaperLib.Deontic.Axiom5e`,
  `PaperLib.Deontic.Axiom5f`, `PaperLib.Deontic.Axiom5g`,
  `PaperLib.Deontic.Axiom5b.mem_iff_inter_mem`, `PaperLib.Deontic.Axiom5b.inter_mem`,
  `PaperLib.Deontic.Axiom5c.to_axiom5cWeak`,
  `PaperLib.Deontic.axiom5f_of_axiom5b_axiom5c_axiom5d`: Carmo–Jones semantic conditions and
  inter-axiom implications.
- `PaperLib.Deontic.Ought`: Carmo–Jones conditional obligation $\mathrm{Ought}(A \mid B)$.
- `PaperLib.Deontic.noObligations`, `PaperLib.Deontic.avoidNone`, `PaperLib.Deontic.avoidOnly`:
  canonical CJ97 models and satisfaction of `5(a)`–`5(g)`.
- `PaperLib.Deontic.canon2`, `PaperLib.Deontic.canon2II`, `PaperLib.Deontic.isLeast_canon2`,
  `PaperLib.Deontic.isLeast_canon2_abcd`, `PaperLib.Deontic.isLeast_canon2II`: prioritized
  contrary-to-duty canonical models, axiom satisfaction, and least-model characterizations.
- `PaperLib.Deontic.exists_nontrivial_cj97_models_fin4`,
  `PaperLib.Deontic.exists_nontrivial_ctd_models_fin4`: concrete non-degenerate `Fin 4`
  inhabitation, axiom satisfaction, and pairwise distinctness.
-/

public section

universe w

namespace PaperLib.Deontic

variable {W : Type w}

/-! ### Carmo–Jones Semantic Conditions -/

/-- Carmo–Jones axiom `5(a)`: no context has the empty set as an obligation
($\emptyset \notin \mathrm{ob}(X)$). -/
@[expose] def Axiom5a (ob : Set W → Set (Set W)) : Prop :=
  ∀ X : Set W, ∅ ∉ ob X

/-- Definitional expansion of `PaperLib.Deontic.Axiom5a`. -/
lemma axiom5a_def (ob : Set W → Set (Set W)) :
    Axiom5a ob = ∀ X : Set W, ∅ ∉ ob X := rfl

/-- Characterization of `PaperLib.Deontic.Axiom5a`. -/
@[grind =] theorem axiom5a_iff {ob : Set W → Set (Set W)} :
    Axiom5a ob ↔ ∀ X : Set W, ∅ ∉ ob X := Iff.rfl

/-- Carmo–Jones axiom `5(b)`: whether a proposition $Y$ is obligatory in context $X$ depends
only on $Y \cap X$. -/
@[expose] def Axiom5b (ob : Set W → Set (Set W)) : Prop :=
  ∀ X Y Z : Set W, Y ∩ X = Z ∩ X → (Y ∈ ob X ↔ Z ∈ ob X)

/-- Definitional expansion of `PaperLib.Deontic.Axiom5b`. -/
lemma axiom5b_def (ob : Set W → Set (Set W)) :
    Axiom5b ob = ∀ X Y Z : Set W, Y ∩ X = Z ∩ X → (Y ∈ ob X ↔ Z ∈ ob X) := rfl

/-- Characterization of `PaperLib.Deontic.Axiom5b`. -/
@[grind =] theorem axiom5b_iff {ob : Set W → Set (Set W)} :
    Axiom5b ob ↔ ∀ X Y Z : Set W, Y ∩ X = Z ∩ X → (Y ∈ ob X ↔ Z ∈ ob X) := Iff.rfl

/-- Under `Axiom5b ob`, $Y$ is obligatory in context $X$ if and only if $X \cap Y$ is. -/
theorem Axiom5b.mem_iff_inter_mem {ob : Set W → Set (Set W)} (h : Axiom5b ob) (X Y : Set W) :
    Y ∈ ob X ↔ X ∩ Y ∈ ob X :=
  h X Y (X ∩ Y) (by rw [Set.inter_comm X Y, Set.inter_assoc, Set.inter_self])

/-- Under `Axiom5b ob`, if $Y \in \mathrm{ob}(X)$ then $X \cap Y \in \mathrm{ob}(X)$. -/
theorem Axiom5b.inter_mem {ob : Set W → Set (Set W)} (h : Axiom5b ob) {X Y : Set W}
    (hY : Y ∈ ob X) : X ∩ Y ∈ ob X :=
  (h.mem_iff_inter_mem X Y).mp hY

/-- Carmo–Jones axiom `5(c⁻)` (weak intersection closure): obligations in context $X$ are
closed under pairwise intersection whenever $X \cap Y \cap Z$ is nonempty. -/
@[expose] def Axiom5cWeak (ob : Set W → Set (Set W)) : Prop :=
  ∀ X Y Z : Set W, Y ∈ ob X → Z ∈ ob X → (X ∩ Y ∩ Z).Nonempty → Y ∩ Z ∈ ob X

/-- Definitional expansion of `PaperLib.Deontic.Axiom5cWeak`. -/
lemma axiom5cWeak_def (ob : Set W → Set (Set W)) :
    Axiom5cWeak ob =
      ∀ X Y Z : Set W, Y ∈ ob X → Z ∈ ob X → (X ∩ Y ∩ Z).Nonempty → Y ∩ Z ∈ ob X := rfl

/-- Characterization of `PaperLib.Deontic.Axiom5cWeak`. -/
@[grind =] theorem axiom5cWeak_iff {ob : Set W → Set (Set W)} :
    Axiom5cWeak ob ↔
      ∀ X Y Z : Set W, Y ∈ ob X → Z ∈ ob X → (X ∩ Y ∩ Z).Nonempty → Y ∩ Z ∈ ob X := Iff.rfl

/-- Carmo–Jones axiom `5(c)` (strong intersection closure): obligations in context $X$ are
closed under pairwise intersection. -/
@[expose] def Axiom5c (ob : Set W → Set (Set W)) : Prop :=
  ∀ X Y Z : Set W, Y ∈ ob X → Z ∈ ob X → Y ∩ Z ∈ ob X

/-- Definitional expansion of `PaperLib.Deontic.Axiom5c`. -/
lemma axiom5c_def (ob : Set W → Set (Set W)) :
    Axiom5c ob = ∀ X Y Z : Set W, Y ∈ ob X → Z ∈ ob X → Y ∩ Z ∈ ob X := rfl

/-- Characterization of `PaperLib.Deontic.Axiom5c`. -/
@[grind =] theorem axiom5c_iff {ob : Set W → Set (Set W)} :
    Axiom5c ob ↔ ∀ X Y Z : Set W, Y ∈ ob X → Z ∈ ob X → Y ∩ Z ∈ ob X := Iff.rfl

/-- Strong intersection closure `Axiom5c` implies weak intersection closure `Axiom5cWeak`. -/
theorem Axiom5c.to_axiom5cWeak {ob : Set W → Set (Set W)} (h : Axiom5c ob) :
    Axiom5cWeak ob :=
  fun X Y Z hY hZ _ ↦ h X Y Z hY hZ

/-- Carmo–Jones axiom `5(d)`: if $Y \subseteq X$ is obligatory in context $X$ and $X \subseteq Z$,
then $(Z \setminus X) \cup Y$ is obligatory in the wider context $Z$. -/
@[expose] def Axiom5d (ob : Set W → Set (Set W)) : Prop :=
  ∀ X Y Z : Set W, Y ⊆ X → Y ∈ ob X → X ⊆ Z → (Z \ X) ∪ Y ∈ ob Z

/-- Definitional expansion of `PaperLib.Deontic.Axiom5d`. -/
lemma axiom5d_def (ob : Set W → Set (Set W)) :
    Axiom5d ob =
      ∀ X Y Z : Set W, Y ⊆ X → Y ∈ ob X → X ⊆ Z → (Z \ X) ∪ Y ∈ ob Z := rfl

/-- Characterization of `PaperLib.Deontic.Axiom5d`. -/
@[grind =] theorem axiom5d_iff {ob : Set W → Set (Set W)} :
    Axiom5d ob ↔
      ∀ X Y Z : Set W, Y ⊆ X → Y ∈ ob X → X ⊆ Z → (Z \ X) ∪ Y ∈ ob Z := Iff.rfl

/-- Carmo–Jones axiom `5(e)`: if $Z$ is obligatory in context $X$, $Y \subseteq X$, and
$Y \cap Z$ is nonempty, then $Z$ remains obligatory in subcontext $Y$. -/
@[expose] def Axiom5e (ob : Set W → Set (Set W)) : Prop :=
  ∀ X Y Z : Set W, Y ⊆ X → Z ∈ ob X → (Y ∩ Z).Nonempty → Z ∈ ob Y

/-- Definitional expansion of `PaperLib.Deontic.Axiom5e`. -/
lemma axiom5e_def (ob : Set W → Set (Set W)) :
    Axiom5e ob =
      ∀ X Y Z : Set W, Y ⊆ X → Z ∈ ob X → (Y ∩ Z).Nonempty → Z ∈ ob Y := rfl

/-- Characterization of `PaperLib.Deontic.Axiom5e`. -/
@[grind =] theorem axiom5e_iff {ob : Set W → Set (Set W)} :
    Axiom5e ob ↔
      ∀ X Y Z : Set W, Y ⊆ X → Z ∈ ob X → (Y ∩ Z).Nonempty → Z ∈ ob Y := Iff.rfl

/-- Carmo–Jones axiom `5(f)`: if $X$ is obligatory in both contexts $Y$ and $Z$, then $X$ is
obligatory in $Y \cup Z$. -/
@[expose] def Axiom5f (ob : Set W → Set (Set W)) : Prop :=
  ∀ X Y Z : Set W, X ∈ ob Y → X ∈ ob Z → X ∈ ob (Y ∪ Z)

/-- Definitional expansion of `PaperLib.Deontic.Axiom5f`. -/
lemma axiom5f_def (ob : Set W → Set (Set W)) :
    Axiom5f ob = ∀ X Y Z : Set W, X ∈ ob Y → X ∈ ob Z → X ∈ ob (Y ∪ Z) := rfl

/-- Characterization of `PaperLib.Deontic.Axiom5f`. -/
@[grind =] theorem axiom5f_iff {ob : Set W → Set (Set W)} :
    Axiom5f ob ↔ ∀ X Y Z : Set W, X ∈ ob Y → X ∈ ob Z → X ∈ ob (Y ∪ Z) := Iff.rfl

/-- Carmo–Jones axiom `5(g)`: if $Y \in \mathrm{ob}(X)$, $Z \in \mathrm{ob}(Y)$, and
$X \cap Y \cap Z$ is nonempty, then $Y \cap Z \in \mathrm{ob}(X)$. -/
@[expose] def Axiom5g (ob : Set W → Set (Set W)) : Prop :=
  ∀ X Y Z : Set W, Y ∈ ob X → Z ∈ ob Y → (X ∩ Y ∩ Z).Nonempty → Y ∩ Z ∈ ob X

/-- Definitional expansion of `PaperLib.Deontic.Axiom5g`. -/
lemma axiom5g_def (ob : Set W → Set (Set W)) :
    Axiom5g ob =
      ∀ X Y Z : Set W, Y ∈ ob X → Z ∈ ob Y → (X ∩ Y ∩ Z).Nonempty → Y ∩ Z ∈ ob X := rfl

/-- Characterization of `PaperLib.Deontic.Axiom5g`. -/
@[grind =] theorem axiom5g_iff {ob : Set W → Set (Set W)} :
    Axiom5g ob ↔
      ∀ X Y Z : Set W, Y ∈ ob X → Z ∈ ob Y → (X ∩ Y ∩ Z).Nonempty → Y ∩ Z ∈ ob X := Iff.rfl

/-- Axioms `5(b)`, `5(c)`, and `5(d)` together imply `5(f)`. -/
theorem axiom5f_of_axiom5b_axiom5c_axiom5d {ob : Set W → Set (Set W)}
    (hb : Axiom5b ob) (hc : Axiom5c ob) (hd : Axiom5d ob) : Axiom5f ob := by
  classical
  intro X Y Z hXY hXZ
  have hYX : Y ∩ X ∈ ob Y := hb.inter_mem hXY
  have hZX : Z ∩ X ∈ ob Z := hb.inter_mem hXZ
  have hU : ((Y ∪ Z) \ Y) ∪ (Y ∩ X) ∈ ob (Y ∪ Z) :=
    hd Y (Y ∩ X) (Y ∪ Z) Set.inter_subset_left hYX Set.subset_union_left
  have hV : ((Y ∪ Z) \ Z) ∪ (Z ∩ X) ∈ ob (Y ∪ Z) :=
    hd Z (Z ∩ X) (Y ∪ Z) Set.inter_subset_left hZX Set.subset_union_right
  have hUV : (((Y ∪ Z) \ Y) ∪ (Y ∩ X)) ∩ (((Y ∪ Z) \ Z) ∪ (Z ∩ X)) ∈ ob (Y ∪ Z) :=
    hc (Y ∪ Z) _ _ hU hV
  refine (hb (Y ∪ Z) X _ ?_).mpr hUV
  ext w
  constructor
  · rintro ⟨hwX, hwYZ⟩
    refine ⟨⟨?_, ?_⟩, hwYZ⟩
    · by_cases hwY : w ∈ Y
      · exact Or.inr ⟨hwY, hwX⟩
      · exact Or.inl ⟨hwYZ, hwY⟩
    · by_cases hwZ : w ∈ Z
      · exact Or.inr ⟨hwZ, hwX⟩
      · exact Or.inl ⟨hwYZ, hwZ⟩
  · rintro ⟨⟨hU_w, hV_w⟩, hwY | hwZ⟩
    · rcases hU_w with ⟨_, hwY'⟩ | ⟨_, hwX⟩
      · exact False.elim (hwY' hwY)
      · exact ⟨hwX, Or.inl hwY⟩
    · rcases hV_w with ⟨_, hwZ'⟩ | ⟨_, hwX⟩
      · exact False.elim (hwZ' hwZ)
      · exact ⟨hwX, Or.inr hwZ⟩

/-! ### Conditional Obligation (`Ought`) and Canonical Models -/

/-- Carmo–Jones conditional obligation $\mathrm{Ought}(A \mid B)$: $A$ is obligatory in every
subcontext $X \subseteq B$ for which $A \cap X$ is nonempty. -/
@[expose] def Ought (ob : Set W → Set (Set W)) (A B : Set W) : Prop :=
  ∀ X ⊆ B, (A ∩ X).Nonempty → A ∈ ob X

/-- Definitional expansion of `PaperLib.Deontic.Ought`. -/
lemma ought_def (ob : Set W → Set (Set W)) (A B : Set W) :
    Ought ob A B = ∀ X ⊆ B, (A ∩ X).Nonempty → A ∈ ob X := rfl

/-- Characterization of `PaperLib.Deontic.Ought`. -/
@[grind =] theorem ought_iff {ob : Set W → Set (Set W)} {A B : Set W} :
    Ought ob A B ↔ ∀ X ⊆ B, (A ∩ X).Nonempty → A ∈ ob X := Iff.rfl

/-- The empty obligation model: $\mathrm{noObligations}(X) = \emptyset$ for every context $X$. -/
@[expose] def noObligations : Set W → Set (Set W) := fun _ ↦ ∅

/-- Definitional expansion of `PaperLib.Deontic.noObligations`. -/
lemma noObligations_def (X : Set W) :
    (noObligations : Set W → Set (Set W)) X = ∅ := rfl

/-- Membership characterization for `PaperLib.Deontic.noObligations`. -/
@[simp, grind =] theorem mem_noObligations_iff {X Y : Set W} :
    Y ∈ (noObligations : Set W → Set (Set W)) X ↔ False := Iff.rfl

/-- `noObligations` satisfies axiom `5(a)`. -/
theorem axiom5a_noObligations : Axiom5a (noObligations : Set W → Set (Set W)) :=
  fun _ h ↦ h

/-- `noObligations` satisfies axiom `5(b)`. -/
theorem axiom5b_noObligations : Axiom5b (noObligations : Set W → Set (Set W)) :=
  fun _ _ _ _ ↦ Iff.rfl

/-- `noObligations` satisfies weak axiom `5(c⁻)`. -/
theorem axiom5cWeak_noObligations : Axiom5cWeak (noObligations : Set W → Set (Set W)) :=
  fun _ _ _ h _ _ ↦ h

/-- `noObligations` satisfies strong axiom `5(c)`. -/
theorem axiom5c_noObligations : Axiom5c (noObligations : Set W → Set (Set W)) :=
  fun _ _ _ h _ ↦ h

/-- `noObligations` satisfies axiom `5(d)`. -/
theorem axiom5d_noObligations : Axiom5d (noObligations : Set W → Set (Set W)) :=
  fun _ _ _ _ h _ ↦ False.elim h

/-- `noObligations` satisfies axiom `5(e)`. -/
theorem axiom5e_noObligations : Axiom5e (noObligations : Set W → Set (Set W)) :=
  fun _ _ _ _ h _ ↦ h

/-- `noObligations` satisfies axiom `5(f)`. -/
theorem axiom5f_noObligations : Axiom5f (noObligations : Set W → Set (Set W)) :=
  fun _ _ _ h _ ↦ h

/-- `noObligations` satisfies axiom `5(g)`. -/
theorem axiom5g_noObligations : Axiom5g (noObligations : Set W → Set (Set W)) :=
  fun _ _ _ h _ _ ↦ h

/-- The permissive identity model:
$\mathrm{avoidNone}(X) = \{Y \mid X.\mathrm{Nonempty} \land X \subseteq Y\}$. -/
@[expose] def avoidNone : Set W → Set (Set W) := fun X ↦ {Y | X.Nonempty ∧ X ⊆ Y}

/-- Definitional expansion of `PaperLib.Deontic.avoidNone`. -/
lemma avoidNone_def (X : Set W) :
    (avoidNone : Set W → Set (Set W)) X = {Y | X.Nonempty ∧ X ⊆ Y} := rfl

/-- Membership characterization for `PaperLib.Deontic.avoidNone`. -/
@[simp, grind =] theorem mem_avoidNone_iff {X Y : Set W} :
    Y ∈ (avoidNone : Set W → Set (Set W)) X ↔ X.Nonempty ∧ X ⊆ Y := Iff.rfl

/-- `avoidNone` satisfies axiom `5(a)`. -/
theorem axiom5a_avoidNone : Axiom5a (avoidNone : Set W → Set (Set W)) := by
  intro X h
  rcases h.1 with ⟨x, hx⟩
  exact h.2 hx

/-- `avoidNone` satisfies axiom `5(b)`. -/
theorem axiom5b_avoidNone : Axiom5b (avoidNone : Set W → Set (Set W)) := by
  intro X Y Z heq
  have hsub : X ⊆ Y ↔ X ⊆ Z := by
    constructor
    · intro hXY x hx
      have hxYX : x ∈ Y ∩ X := ⟨hXY hx, hx⟩
      rw [heq] at hxYX
      exact hxYX.1
    · intro hXZ x hx
      have hxZX : x ∈ Z ∩ X := ⟨hXZ hx, hx⟩
      rw [← heq] at hxZX
      exact hxZX.1
  simp only [mem_avoidNone_iff, hsub]

/-- `avoidNone` satisfies strong axiom `5(c)`. -/
theorem axiom5c_avoidNone : Axiom5c (avoidNone : Set W → Set (Set W)) :=
  fun _ _ _ hY hZ ↦ ⟨hY.1, Set.subset_inter hY.2 hZ.2⟩

/-- `avoidNone` satisfies weak axiom `5(c⁻)`. -/
theorem axiom5cWeak_avoidNone : Axiom5cWeak (avoidNone : Set W → Set (Set W)) :=
  (axiom5c_avoidNone (W := W)).to_axiom5cWeak

/-- `avoidNone` satisfies axiom `5(d)`. -/
theorem axiom5d_avoidNone : Axiom5d (avoidNone : Set W → Set (Set W)) := by
  classical
  rintro X Y Z _ ⟨hXne, hXY⟩ hXZ
  refine ⟨hXne.mono hXZ, fun z hz ↦ ?_⟩
  by_cases hzX : z ∈ X
  · exact Or.inr (hXY hzX)
  · exact Or.inl ⟨hz, hzX⟩

/-- `avoidNone` satisfies axiom `5(e)`. -/
theorem axiom5e_avoidNone : Axiom5e (avoidNone : Set W → Set (Set W)) := by
  rintro X Y Z hYX ⟨_, hXZ⟩ hYZ
  exact ⟨hYZ.mono Set.inter_subset_left, hYX.trans hXZ⟩

/-- `avoidNone` satisfies axiom `5(f)`. -/
theorem axiom5f_avoidNone : Axiom5f (avoidNone : Set W → Set (Set W)) := by
  rintro X Y Z ⟨hYne, hYX⟩ ⟨_, hZX⟩
  exact ⟨hYne.mono Set.subset_union_left, Set.union_subset hYX hZX⟩

/-- `avoidNone` satisfies axiom `5(g)`. -/
theorem axiom5g_avoidNone : Axiom5g (avoidNone : Set W → Set (Set W)) := by
  rintro X Y Z ⟨hXne, hXY⟩ ⟨_, hYZ⟩ _
  exact ⟨hXne, Set.subset_inter hXY (hXY.trans hYZ)⟩

/-- The single-forbidden-world model with forbidden world $e \in W$:
$\mathrm{avoidOnly}_e(X) = \{Y \mid (X \cap Y).\mathrm{Nonempty} \land X \setminus \{e\} \subseteq
X \cap Y\}$. -/
@[expose] def avoidOnly (e : W) : Set W → Set (Set W) :=
  fun X ↦ {Y | (X ∩ Y).Nonempty ∧ X \ {e} ⊆ X ∩ Y}

/-- Definitional expansion of `PaperLib.Deontic.avoidOnly`. -/
lemma avoidOnly_def (e : W) (X : Set W) :
    avoidOnly e X = {Y | (X ∩ Y).Nonempty ∧ X \ {e} ⊆ X ∩ Y} := rfl

/-- Membership characterization for `PaperLib.Deontic.avoidOnly`. -/
@[simp, grind =] theorem mem_avoidOnly_iff {e : W} {X Y : Set W} :
    Y ∈ avoidOnly e X ↔ (X ∩ Y).Nonempty ∧ X \ {e} ⊆ X ∩ Y := Iff.rfl

/-- `avoidOnly e` satisfies axiom `5(a)`. -/
theorem axiom5a_avoidOnly (e : W) : Axiom5a (avoidOnly e) := by
  intro X h
  rcases h.1 with ⟨_, _, h2⟩
  exact h2

/-- `avoidOnly e` satisfies axiom `5(b)`. -/
theorem axiom5b_avoidOnly (e : W) : Axiom5b (avoidOnly e) := by
  intro X Y Z heq
  have hXY : X ∩ Y = X ∩ Z := by rw [Set.inter_comm X Y, heq, Set.inter_comm Z X]
  simp only [mem_avoidOnly_iff, hXY]

/-- `avoidOnly e` satisfies strong axiom `5(c)`. -/
theorem axiom5c_avoidOnly (e : W) : Axiom5c (avoidOnly e) := by
  classical
  rintro X Y Z ⟨hXY_ne, hXY_sub⟩ ⟨hXZ_ne, hXZ_sub⟩
  refine ⟨?_, fun x hx ↦ ⟨(hXY_sub hx).1, (hXY_sub hx).2, (hXZ_sub hx).2⟩⟩
  rcases hXY_ne with ⟨x, hxX, hxY⟩
  by_cases hxe : x = e
  · rcases hXZ_ne with ⟨z, hzX, hzZ⟩
    by_cases hze : z = e
    · exact ⟨e, hxe ▸ hxX, hxe ▸ hxY, hze ▸ hzZ⟩
    · exact ⟨z, hzX, (hXY_sub ⟨hzX, hze⟩).2, hzZ⟩
  · exact ⟨x, hxX, hxY, (hXZ_sub ⟨hxX, hxe⟩).2⟩

/-- `avoidOnly e` satisfies weak axiom `5(c⁻)`. -/
theorem axiom5cWeak_avoidOnly (e : W) : Axiom5cWeak (avoidOnly e) :=
  (axiom5c_avoidOnly e).to_axiom5cWeak

/-- `avoidOnly e` satisfies axiom `5(d)`. -/
theorem axiom5d_avoidOnly (e : W) : Axiom5d (avoidOnly e) := by
  classical
  rintro X Y Z _ ⟨⟨x, hxX, hxY⟩, hsub⟩ hXZ
  refine ⟨⟨x, hXZ hxX, Or.inr hxY⟩, fun z ⟨hzZ, hze⟩ ↦ ⟨hzZ, ?_⟩⟩
  by_cases hzX : z ∈ X
  · exact Or.inr (hsub ⟨hzX, hze⟩).2
  · exact Or.inl ⟨hzZ, hzX⟩

/-- `avoidOnly e` satisfies axiom `5(e)`. -/
theorem axiom5e_avoidOnly (e : W) : Axiom5e (avoidOnly e) := by
  rintro X Y Z hYX ⟨_, hsub⟩ hYZ
  exact ⟨hYZ, fun y ⟨hyY, hye⟩ ↦ ⟨hyY, (hsub ⟨hYX hyY, hye⟩).2⟩⟩

/-- `avoidOnly e` satisfies axiom `5(f)`. -/
theorem axiom5f_avoidOnly (e : W) : Axiom5f (avoidOnly e) :=
  axiom5f_of_axiom5b_axiom5c_axiom5d (axiom5b_avoidOnly e) (axiom5c_avoidOnly e)
    (axiom5d_avoidOnly e)

/-- `avoidOnly e` satisfies axiom `5(g)`. -/
theorem axiom5g_avoidOnly (e : W) : Axiom5g (avoidOnly e) := by
  rintro X Y Z ⟨_, hXY⟩ ⟨_, hYZ⟩ ⟨x, ⟨hxX, hxY⟩, hxZ⟩
  refine ⟨⟨x, hxX, hxY, hxZ⟩, fun w ⟨hwX, hwe⟩ ↦ ?_⟩
  have hwY : w ∈ Y := (hXY ⟨hwX, hwe⟩).2
  exact ⟨hwX, hwY, (hYZ ⟨hwY, hwe⟩).2⟩

/-! ### Prioritized Contrary-to-Duty Canonical Models and Least-Model Theorems -/

/-- Prioritized $A$-first upward-closed contrary-to-duty canonical model:
if $X \cap A$ is nonempty then $\{T \mid X \cap A \subseteq T\}$, else if $X \cap B$ is
nonempty then $\{T \mid X \cap B \subseteq T\}$, else $\emptyset$. -/
@[expose] def canon2 (A B : Set W) : Set W → Set (Set W) :=
  fun X ↦
    {T | ((X ∩ A).Nonempty ∧ X ∩ A ⊆ T) ∨
      (¬ (X ∩ A).Nonempty ∧ (X ∩ B).Nonempty ∧ X ∩ B ⊆ T)}

/-- Definitional expansion of `PaperLib.Deontic.canon2`. -/
lemma canon2_def (A B X : Set W) :
    canon2 A B X =
      {T | ((X ∩ A).Nonempty ∧ X ∩ A ⊆ T) ∨
        (¬ (X ∩ A).Nonempty ∧ (X ∩ B).Nonempty ∧ X ∩ B ⊆ T)} := rfl

/-- Membership characterization for `PaperLib.Deontic.canon2`. -/
@[simp, grind =] theorem mem_canon2_iff {A B X T : Set W} :
    T ∈ canon2 A B X ↔
      ((X ∩ A).Nonempty ∧ X ∩ A ⊆ T) ∨
      (¬ (X ∩ A).Nonempty ∧ (X ∩ B).Nonempty ∧ X ∩ B ⊆ T) := Iff.rfl

/-- `canon2 A B` satisfies $\mathrm{Ought}(A \mid W)$. -/
theorem ought_univ_canon2 (A B : Set W) : Ought (canon2 A B) A Set.univ := by
  rintro X - ⟨x, hxA, hxX⟩
  exact Or.inl ⟨⟨x, hxX, hxA⟩, Set.inter_subset_right⟩

/-- `canon2 A B` satisfies $\mathrm{Ought}(B \mid W \setminus A)$. -/
theorem ought_compl_canon2 (A B : Set W) : Ought (canon2 A B) B Aᶜ := by
  rintro X hXA ⟨x, hxB, hxX⟩
  have hdisj : ¬ (X ∩ A).Nonempty := fun ⟨y, hyX, hyA⟩ ↦ hXA hyX hyA
  exact Or.inr ⟨hdisj, ⟨x, hxX, hxB⟩, Set.inter_subset_right⟩

/-- `canon2 A B` satisfies axiom `5(a)`. -/
theorem axiom5a_canon2 (A B : Set W) : Axiom5a (canon2 A B) := by
  rintro X (⟨⟨x, hx⟩, hsub⟩ | ⟨_, ⟨x, hx⟩, hsub⟩)
  · exact hsub hx
  · exact hsub hx

/-- `canon2 A B` satisfies axiom `5(b)`. -/
theorem axiom5b_canon2 (A B : Set W) : Axiom5b (canon2 A B) := by
  intro X Y Z heq
  have hsub : ∀ C : Set W, X ∩ C ⊆ Y ↔ X ∩ C ⊆ Z := by
    intro C
    constructor
    · intro h w ⟨hwX, hwC⟩
      have hwYX : w ∈ Y ∩ X := ⟨h ⟨hwX, hwC⟩, hwX⟩
      rw [heq] at hwYX
      exact hwYX.1
    · intro h w ⟨hwX, hwC⟩
      have hwZX : w ∈ Z ∩ X := ⟨h ⟨hwX, hwC⟩, hwX⟩
      rw [← heq] at hwZX
      exact hwZX.1
  simp only [mem_canon2_iff, hsub A, hsub B]

/-- `canon2 A B` satisfies strong axiom `5(c)`. -/
theorem axiom5c_canon2 (A B : Set W) : Axiom5c (canon2 A B) := by
  rintro X Y Z (⟨hXA, hY⟩ | ⟨hXA, hXB, hY⟩) (⟨hXA', hZ⟩ | ⟨hXA', _, hZ⟩)
  · exact Or.inl ⟨hXA, Set.subset_inter hY hZ⟩
  · exact False.elim (hXA' hXA)
  · exact False.elim (hXA hXA')
  · exact Or.inr ⟨hXA, hXB, Set.subset_inter hY hZ⟩

/-- `canon2 A B` satisfies weak axiom `5(c⁻)`. -/
theorem axiom5cWeak_canon2 (A B : Set W) : Axiom5cWeak (canon2 A B) :=
  (axiom5c_canon2 A B).to_axiom5cWeak

/-- `canon2 A B` satisfies axiom `5(d)`. -/
theorem axiom5d_canon2 (A B : Set W) : Axiom5d (canon2 A B) := by
  classical
  rintro X Y Z _ (⟨hXA, hsub⟩ | ⟨hXA, hXB, hsub⟩) hXZ
  · refine Or.inl ⟨hXA.mono (Set.inter_subset_inter_left A hXZ), fun z ⟨hzZ, hzA⟩ ↦ ?_⟩
    by_cases hzX : z ∈ X
    · exact Or.inr (hsub ⟨hzX, hzA⟩)
    · exact Or.inl ⟨hzZ, hzX⟩
  · by_cases hZA : (Z ∩ A).Nonempty
    · refine Or.inl ⟨hZA, fun z ⟨hzZ, hzA⟩ ↦ Or.inl ⟨hzZ, ?_⟩⟩
      exact fun hzX ↦ hXA ⟨z, hzX, hzA⟩
    · refine Or.inr ⟨hZA, hXB.mono (Set.inter_subset_inter_left B hXZ), fun z ⟨hzZ, hzB⟩ ↦ ?_⟩
      by_cases hzX : z ∈ X
      · exact Or.inr (hsub ⟨hzX, hzB⟩)
      · exact Or.inl ⟨hzZ, hzX⟩

/-- `canon2 A B` satisfies axiom `5(f)`. -/
theorem axiom5f_canon2 (A B : Set W) : Axiom5f (canon2 A B) :=
  axiom5f_of_axiom5b_axiom5c_axiom5d (axiom5b_canon2 A B) (axiom5c_canon2 A B)
    (axiom5d_canon2 A B)

private lemma mem_of_ought_axiom5b_axiom5d {ob : Set W → Set (Set W)}
    (hb : Axiom5b ob) (hd : Axiom5d ob) {C D X T : Set W}
    (hC : Ought ob C D) (hXD : X ⊆ D) (hXC : (X ∩ C).Nonempty) (hsub : X ∩ C ⊆ T) :
    T ∈ ob X := by
  classical
  let W' : Set W := (X ∩ C) ∪ (X \ T)
  have hW'sub : W' ⊆ X := Set.union_subset Set.inter_subset_left fun _ h ↦ h.1
  have hCW' : (C ∩ W').Nonempty := by
    rcases hXC with ⟨x, hxX, hxC⟩
    exact ⟨x, hxC, Or.inl ⟨hxX, hxC⟩⟩
  have hmemW' : W' ∩ C ∈ ob W' := hb.inter_mem (hC W' (hW'sub.trans hXD) hCW')
  have hmemX : (X \ W') ∪ (W' ∩ C) ∈ ob X :=
    hd W' (W' ∩ C) X Set.inter_subset_left hmemW' hW'sub
  refine (hb X ((X \ W') ∪ (W' ∩ C)) T ?_).mp hmemX
  ext w
  constructor
  · rintro ⟨hw | ⟨_, hwC⟩, hwX⟩
    · by_cases hwT : w ∈ T
      · exact ⟨hwT, hwX⟩
      · exact False.elim (hw.2 (Or.inr ⟨hwX, hwT⟩))
    · exact ⟨hsub ⟨hwX, hwC⟩, hwX⟩
  · rintro ⟨hwT, hwX⟩
    refine ⟨?_, hwX⟩
    by_cases hwC : w ∈ C
    · exact Or.inr ⟨Or.inl ⟨hwX, hwC⟩, hwC⟩
    · refine Or.inl ⟨hwX, ?_⟩
      rintro (⟨_, hwC'⟩ | ⟨_, hwT'⟩)
      · exact hwC hwC'
      · exact hwT' hwT

private lemma canon2_le_of_ought_axiom5b_axiom5d {A B : Set W} {ob : Set W → Set (Set W)}
    (hA : Ought ob A Set.univ) (hB : Ought ob B Aᶜ) (hb : Axiom5b ob) (hd : Axiom5d ob) :
    canon2 A B ≤ ob := by
  rintro X T (⟨hXA, hsub⟩ | ⟨hXA, hXB, hsub⟩)
  · exact mem_of_ought_axiom5b_axiom5d hb hd hA (Set.subset_univ X) hXA hsub
  · have hXc : X ⊆ Aᶜ := fun x hxX hxA ↦ hXA ⟨x, hxX, hxA⟩
    exact mem_of_ought_axiom5b_axiom5d hb hd hB hXc hXB hsub

/-- Least-model characterization of `canon2 A B`: it is the pointwise-least obligation model
satisfying $\mathrm{Ought}(A \mid W)$, $\mathrm{Ought}(B \mid W \setminus A)$, and axioms
`5(b)`, `5(d)`, and `5(f)`. -/
theorem isLeast_canon2 (A B : Set W) :
    IsLeast
      {ob | Ought ob A Set.univ ∧ Ought ob B Aᶜ ∧ Axiom5b ob ∧ Axiom5d ob ∧ Axiom5f ob}
      (canon2 A B) := by
  refine ⟨⟨ought_univ_canon2 A B, ought_compl_canon2 A B, axiom5b_canon2 A B,
    axiom5d_canon2 A B, axiom5f_canon2 A B⟩, ?_⟩
  rintro ob ⟨hA, hB, hb, hd, _⟩
  exact canon2_le_of_ought_axiom5b_axiom5d hA hB hb hd

/-- Alternative least-model characterization of `canon2 A B`: it is the pointwise-least
obligation model satisfying $\mathrm{Ought}(A \mid W)$, $\mathrm{Ought}(B \mid W \setminus A)$,
and axioms `5(a)`, `5(b)`, `5(c)`, and `5(d)`. -/
theorem isLeast_canon2_abcd (A B : Set W) :
    IsLeast
      {ob | Ought ob A Set.univ ∧ Ought ob B Aᶜ ∧
        Axiom5a ob ∧ Axiom5b ob ∧ Axiom5c ob ∧ Axiom5d ob}
      (canon2 A B) := by
  refine ⟨⟨ought_univ_canon2 A B, ought_compl_canon2 A B, axiom5a_canon2 A B,
    axiom5b_canon2 A B, axiom5c_canon2 A B, axiom5d_canon2 A B⟩, ?_⟩
  rintro ob ⟨hA, hB, _, hb, _, hd⟩
  exact canon2_le_of_ought_axiom5b_axiom5d hA hB hb hd

/-- Prioritized $A$-first exact contrary-to-duty canonical model:
if $X \cap A$ is nonempty then $\{Y \mid X \cap A = X \cap Y\}$, else if $X \cap B$ is
nonempty then $\{Y \mid X \cap B = X \cap Y\}$, else $\emptyset$. -/
@[expose] def canon2II (A B : Set W) : Set W → Set (Set W) :=
  fun X ↦
    {Y | ((X ∩ A).Nonempty ∧ X ∩ A = X ∩ Y) ∨
      (¬ (X ∩ A).Nonempty ∧ (X ∩ B).Nonempty ∧ X ∩ B = X ∩ Y)}

/-- Definitional expansion of `PaperLib.Deontic.canon2II`. -/
lemma canon2II_def (A B X : Set W) :
    canon2II A B X =
      {Y | ((X ∩ A).Nonempty ∧ X ∩ A = X ∩ Y) ∨
        (¬ (X ∩ A).Nonempty ∧ (X ∩ B).Nonempty ∧ X ∩ B = X ∩ Y)} := rfl

/-- Membership characterization for `PaperLib.Deontic.canon2II`. -/
@[simp, grind =] theorem mem_canon2II_iff {A B X Y : Set W} :
    Y ∈ canon2II A B X ↔
      ((X ∩ A).Nonempty ∧ X ∩ A = X ∩ Y) ∨
      (¬ (X ∩ A).Nonempty ∧ (X ∩ B).Nonempty ∧ X ∩ B = X ∩ Y) := Iff.rfl

/-- `canon2II A B` satisfies $\mathrm{Ought}(A \mid W)$. -/
theorem ought_univ_canon2II (A B : Set W) : Ought (canon2II A B) A Set.univ := by
  rintro X - ⟨x, hxA, hxX⟩
  exact Or.inl ⟨⟨x, hxX, hxA⟩, rfl⟩

/-- `canon2II A B` satisfies $\mathrm{Ought}(B \mid W \setminus A)$. -/
theorem ought_compl_canon2II (A B : Set W) : Ought (canon2II A B) B Aᶜ := by
  rintro X hXA ⟨x, hxB, hxX⟩
  have hdisj : ¬ (X ∩ A).Nonempty := fun ⟨y, hyX, hyA⟩ ↦ hXA hyX hyA
  exact Or.inr ⟨hdisj, ⟨x, hxX, hxB⟩, rfl⟩

/-- `canon2II A B` satisfies axiom `5(a)`. -/
theorem axiom5a_canon2II (A B : Set W) : Axiom5a (canon2II A B) := by
  rintro X (⟨⟨x, hx⟩, heq⟩ | ⟨_, ⟨x, hx⟩, heq⟩)
  · rw [Set.inter_empty] at heq
    have hxempty : x ∈ (∅ : Set W) := heq ▸ hx
    exact hxempty
  · rw [Set.inter_empty] at heq
    have hxempty : x ∈ (∅ : Set W) := heq ▸ hx
    exact hxempty

/-- `canon2II A B` satisfies axiom `5(b)`. -/
theorem axiom5b_canon2II (A B : Set W) : Axiom5b (canon2II A B) := by
  intro X Y Z heq
  have hXY : X ∩ Y = X ∩ Z := by rw [Set.inter_comm X Y, heq, Set.inter_comm Z X]
  simp only [mem_canon2II_iff, hXY]

/-- `canon2II A B` satisfies strong axiom `5(c)`. -/
theorem axiom5c_canon2II (A B : Set W) : Axiom5c (canon2II A B) := by
  rintro X Y Z (⟨hXA, hY⟩ | ⟨hXA, hXB, hY⟩) (⟨hXA', hZ⟩ | ⟨hXA', _, hZ⟩)
  · refine Or.inl ⟨hXA, ?_⟩
    calc
      X ∩ A = (X ∩ A) ∩ (X ∩ A) := (Set.inter_self (X ∩ A)).symm
      _ = (X ∩ Y) ∩ (X ∩ Z) := congrArg₂ (· ∩ ·) hY hZ
      _ = X ∩ (Y ∩ Z) := (Set.inter_inter_distrib_left X Y Z).symm
  · exact False.elim (hXA' hXA)
  · exact False.elim (hXA hXA')
  · refine Or.inr ⟨hXA, hXB, ?_⟩
    calc
      X ∩ B = (X ∩ B) ∩ (X ∩ B) := (Set.inter_self (X ∩ B)).symm
      _ = (X ∩ Y) ∩ (X ∩ Z) := congrArg₂ (· ∩ ·) hY hZ
      _ = X ∩ (Y ∩ Z) := (Set.inter_inter_distrib_left X Y Z).symm

/-- `canon2II A B` satisfies weak axiom `5(c⁻)`. -/
theorem axiom5cWeak_canon2II (A B : Set W) : Axiom5cWeak (canon2II A B) :=
  (axiom5c_canon2II A B).to_axiom5cWeak

/-- `canon2II A B` satisfies axiom `5(e)`. -/
theorem axiom5e_canon2II (A B : Set W) : Axiom5e (canon2II A B) := by
  rintro X Y Z hYX (⟨_, hXZ⟩ | ⟨hXA, _, hXZ⟩) hYZ
  · have hYA : Y ∩ A = Y ∩ Z := by
      calc
        Y ∩ A = Y ∩ (X ∩ A) := by rw [← Set.inter_assoc, Set.inter_eq_left.mpr hYX]
        _ = Y ∩ (X ∩ Z) := by rw [hXZ]
        _ = Y ∩ Z := by rw [← Set.inter_assoc, Set.inter_eq_left.mpr hYX]
    exact Or.inl ⟨hYA.symm ▸ hYZ, hYA⟩
  · have hYA_empty : ¬ (Y ∩ A).Nonempty := fun ⟨y, hyY, hyA⟩ ↦ hXA ⟨y, hYX hyY, hyA⟩
    have hYB : Y ∩ B = Y ∩ Z := by
      calc
        Y ∩ B = Y ∩ (X ∩ B) := by rw [← Set.inter_assoc, Set.inter_eq_left.mpr hYX]
        _ = Y ∩ (X ∩ Z) := by rw [hXZ]
        _ = Y ∩ Z := by rw [← Set.inter_assoc, Set.inter_eq_left.mpr hYX]
    exact Or.inr ⟨hYA_empty, hYB.symm ▸ hYZ, hYB⟩

/-- `canon2II A B` satisfies axiom `5(g)`. -/
theorem axiom5g_canon2II (A B : Set W) : Axiom5g (canon2II A B) := by
  rintro X Y Z (⟨hXA, hXY⟩ | ⟨hXA, hXB, hXY⟩) hZ ⟨w, ⟨hwX, hwY⟩, hwZ⟩
  · have hYA : (Y ∩ A).Nonempty := by
      rcases hXA with ⟨x, hxX, hxA⟩
      have hxXY : x ∈ X ∩ Y := hXY ▸ ⟨hxX, hxA⟩
      exact ⟨x, hxXY.2, hxA⟩
    rcases hZ with ⟨_, hYZ⟩ | ⟨hYA', _, _⟩
    · refine Or.inl ⟨hXA, ?_⟩
      calc
        X ∩ A = (X ∩ A) ∩ A := by rw [Set.inter_assoc, Set.inter_self]
        _ = (X ∩ Y) ∩ A := by rw [hXY]
        _ = X ∩ (Y ∩ A) := Set.inter_assoc X Y A
        _ = X ∩ (Y ∩ Z) := by rw [hYZ]
    · exact False.elim (hYA' hYA)
  · rcases hZ with ⟨_, hYZ⟩ | ⟨_, _, hYZ⟩
    · have hwYA : w ∈ Y ∩ A := hYZ ▸ ⟨hwY, hwZ⟩
      exact False.elim (hXA ⟨w, hwX, hwYA.2⟩)
    · refine Or.inr ⟨hXA, hXB, ?_⟩
      calc
        X ∩ B = (X ∩ B) ∩ B := by rw [Set.inter_assoc, Set.inter_self]
        _ = (X ∩ Y) ∩ B := by rw [hXY]
        _ = X ∩ (Y ∩ B) := Set.inter_assoc X Y B
        _ = X ∩ (Y ∩ Z) := by rw [hYZ]

/-- Least-model characterization of `canon2II A B`: it is the pointwise-least obligation model
satisfying $\mathrm{Ought}(A \mid W)$, $\mathrm{Ought}(B \mid W \setminus A)$, and axiom
`5(b)`. -/
theorem isLeast_canon2II (A B : Set W) :
    IsLeast {ob | Ought ob A Set.univ ∧ Ought ob B Aᶜ ∧ Axiom5b ob} (canon2II A B) := by
  refine ⟨⟨ought_univ_canon2II A B, ought_compl_canon2II A B, axiom5b_canon2II A B⟩, ?_⟩
  rintro ob ⟨hA, hB, hb⟩ X Y (⟨hXA, hXY⟩ | ⟨hXA, hXB, hXY⟩)
  · have hAX : (A ∩ X).Nonempty := by rcases hXA with ⟨x, hxX, hxA⟩; exact ⟨x, hxA, hxX⟩
    have hmemA : A ∈ ob X := hA X (Set.subset_univ X) hAX
    refine (hb X A Y ?_).mp hmemA
    rw [Set.inter_comm A X, hXY, Set.inter_comm X Y]
  · have hXc : X ⊆ Aᶜ := fun x hxX hxA ↦ hXA ⟨x, hxX, hxA⟩
    have hBX : (B ∩ X).Nonempty := by rcases hXB with ⟨x, hxX, hxB⟩; exact ⟨x, hxB, hxX⟩
    have hmemB : B ∈ ob X := hB X hXc hBX
    refine (hb X B Y ?_).mp hmemB
    rw [Set.inter_comm B X, hXY, Set.inter_comm X Y]

/-! ### Intended-Domain Non-Vacuity and Distinctness Witnesses on `Fin 4` -/

/-- Non-vacuity and separation witness for CJ97 canonical models on `Fin 4`: `noObligations`,
`avoidNone`, and `avoidOnly 0` satisfy all Carmo–Jones axioms `5(a)`–`5(g)`, the latter two carry
nonempty obligations, and all three are pairwise distinct. -/
theorem exists_nontrivial_cj97_models_fin4 :
    ∃ m₁ m₂ m₃ : Set (Fin 4) → Set (Set (Fin 4)),
      m₁ = noObligations ∧ m₂ = avoidNone ∧ m₃ = avoidOnly 0 ∧
      (Axiom5a m₁ ∧ Axiom5b m₁ ∧ Axiom5cWeak m₁ ∧ Axiom5c m₁ ∧
        Axiom5d m₁ ∧ Axiom5e m₁ ∧ Axiom5f m₁ ∧ Axiom5g m₁) ∧
      (Axiom5a m₂ ∧ Axiom5b m₂ ∧ Axiom5cWeak m₂ ∧ Axiom5c m₂ ∧
        Axiom5d m₂ ∧ Axiom5e m₂ ∧ Axiom5f m₂ ∧ Axiom5g m₂) ∧
      (Axiom5a m₃ ∧ Axiom5b m₃ ∧ Axiom5cWeak m₃ ∧ Axiom5c m₃ ∧
        Axiom5d m₃ ∧ Axiom5e m₃ ∧ Axiom5f m₃ ∧ Axiom5g m₃) ∧
      Set.univ ∈ m₂ Set.univ ∧ ({1, 2, 3} : Set (Fin 4)) ∈ m₃ Set.univ ∧
      m₁ ≠ m₂ ∧ m₁ ≠ m₃ ∧ m₂ ≠ m₃ := by
  refine ⟨noObligations, avoidNone, avoidOnly 0, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨axiom5a_noObligations, axiom5b_noObligations, axiom5cWeak_noObligations,
      axiom5c_noObligations, axiom5d_noObligations, axiom5e_noObligations,
      axiom5f_noObligations, axiom5g_noObligations⟩
  · exact ⟨axiom5a_avoidNone, axiom5b_avoidNone, axiom5cWeak_avoidNone,
      axiom5c_avoidNone, axiom5d_avoidNone, axiom5e_avoidNone,
      axiom5f_avoidNone, axiom5g_avoidNone⟩
  · exact ⟨axiom5a_avoidOnly 0, axiom5b_avoidOnly 0, axiom5cWeak_avoidOnly 0,
      axiom5c_avoidOnly 0, axiom5d_avoidOnly 0, axiom5e_avoidOnly 0,
      axiom5f_avoidOnly 0, axiom5g_avoidOnly 0⟩
  · exact ⟨Set.univ_nonempty, Set.Subset.rfl⟩
  · refine ⟨⟨1, Set.mem_univ 1, Or.inl rfl⟩, fun x hx ↦ ⟨hx.1, ?_⟩⟩
    have hx0 : x.val ≠ 0 := fun hv ↦ hx.2 (Fin.ext hv)
    have hxlt : x.val < 4 := x.2
    rcases (by omega : x.val = 1 ∨ x.val = 2 ∨ x.val = 3) with h1 | h2 | h3
    · exact Or.inl (Fin.ext h1)
    · exact Or.inr (Or.inl (Fin.ext h2))
    · exact Or.inr (Or.inr (Fin.ext h3))
  · intro h
    have hmem : ({0} : Set (Fin 4)) ∈ (avoidNone : Set (Fin 4) → Set (Set (Fin 4))) {0} :=
      ⟨⟨0, rfl⟩, Set.Subset.rfl⟩
    rw [← h] at hmem
    exact hmem
  · intro h
    have hmem : ({0} : Set (Fin 4)) ∈ avoidOnly (0 : Fin 4) {0} :=
      ⟨⟨0, rfl, rfl⟩, fun _ hx ↦ False.elim (hx.2 hx.1)⟩
    rw [← h] at hmem
    exact hmem
  · intro h
    have hmem : ({1} : Set (Fin 4)) ∈ avoidOnly (0 : Fin 4) {0, 1} := by
      refine ⟨⟨1, Or.inr rfl, rfl⟩, fun x ⟨hx01, hx0⟩ ↦ ?_⟩
      rcases hx01 with rfl | rfl
      · exact False.elim (hx0 rfl)
      · exact ⟨Or.inr rfl, rfl⟩
    rw [← h] at hmem
    have h0 : (0 : Fin 4) ∈ ({1} : Set (Fin 4)) := hmem.2 (Or.inl rfl)
    exact (by decide : (0 : Fin 4) ≠ 1) h0

/-- Non-vacuity and separation witness for prioritized contrary-to-duty models on `Fin 4`:
with `A = {0}` and `B = {1}`, `canon2 A B` and `canon2II A B` inhabit their respective least-model
families, satisfy their axioms, carry nonempty primary and secondary obligations, are distinct from
each other, and are distinct from `noObligations`, `avoidNone`, and `avoidOnly 0`. -/
theorem exists_nontrivial_ctd_models_fin4 :
    ∃ A B : Set (Fin 4),
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      canon2 A B ∈
        {ob | Ought ob A Set.univ ∧ Ought ob B Aᶜ ∧ Axiom5b ob ∧ Axiom5d ob ∧ Axiom5f ob} ∧
      canon2II A B ∈ {ob | Ought ob A Set.univ ∧ Ought ob B Aᶜ ∧ Axiom5b ob} ∧
      Axiom5a (canon2 A B) ∧ Axiom5c (canon2 A B) ∧
      Axiom5a (canon2II A B) ∧ Axiom5c (canon2II A B) ∧
        Axiom5e (canon2II A B) ∧ Axiom5g (canon2II A B) ∧
      A ∈ canon2 A B {0, 2} ∧ B ∈ canon2 A B {1, 2} ∧
      A ∈ canon2 A B {0, 1, 2} ∧ B ∉ canon2 A B {0, 1, 2} ∧
      A ∈ canon2II A B {0, 2} ∧ B ∈ canon2II A B {1, 2} ∧
      canon2 A B ≠ canon2II A B ∧
      canon2 A B ≠ noObligations ∧ canon2 A B ≠ avoidNone ∧ canon2 A B ≠ avoidOnly 0 ∧
      canon2II A B ≠ noObligations ∧ canon2II A B ≠ avoidNone ∧ canon2II A B ≠ avoidOnly 0 := by
  refine ⟨{0}, {1}, ⟨0, rfl⟩, ⟨1, rfl⟩, ?_, (isLeast_canon2 {0} {1}).1,
    (isLeast_canon2II {0} {1}).1, axiom5a_canon2 _ _, axiom5c_canon2 _ _,
    axiom5a_canon2II _ _, axiom5c_canon2II _ _, axiom5e_canon2II _ _, axiom5g_canon2II _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs0 hs1 x hx
    exact (by decide : (0 : Fin 4) ≠ 1) ((hs0 hx).symm.trans (hs1 hx))
  · exact Or.inl ⟨⟨0, Or.inl rfl, rfl⟩, Set.inter_subset_right⟩
  · refine Or.inr ⟨?_, ⟨1, Or.inl rfl, rfl⟩, Set.inter_subset_right⟩
    rintro ⟨x, hx12, hx0⟩
    have hx0' : x = 0 := hx0
    subst hx0'
    exact (by decide : ¬ ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 2)) hx12
  · exact Or.inl ⟨⟨0, Or.inl rfl, rfl⟩, Set.inter_subset_right⟩
  · rintro (⟨_, hsub⟩ | ⟨hnot, _⟩)
    · exact (by decide : (0 : Fin 4) ≠ 1) (hsub ⟨Or.inl rfl, rfl⟩)
    · exact hnot ⟨0, Or.inl rfl, rfl⟩
  · exact Or.inl ⟨⟨0, Or.inl rfl, rfl⟩, rfl⟩
  · refine Or.inr ⟨?_, ⟨1, Or.inl rfl, rfl⟩, rfl⟩
    rintro ⟨x, hx12, hx0⟩
    have hx0' : x = 0 := hx0
    subst hx0'
    exact (by decide : ¬ ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 2)) hx12
  · intro h
    have hmem : ({0, 2} : Set (Fin 4)) ∈ canon2 ({0} : Set (Fin 4)) {1} {0, 2} :=
      Or.inl ⟨⟨0, Or.inl rfl, rfl⟩, Set.inter_subset_left⟩
    rw [h] at hmem
    rcases hmem with ⟨_, heq⟩ | ⟨hnot, _⟩
    · have h2 : (2 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) ∩ {0} := by
        rw [heq]; exact ⟨Or.inr rfl, Or.inr rfl⟩
      exact (by decide : (2 : Fin 4) ≠ 0) h2.2
    · exact hnot ⟨0, Or.inl rfl, rfl⟩
  · intro h
    have hmem : ({0} : Set (Fin 4)) ∈ canon2 ({0} : Set (Fin 4)) {1} {0, 2} :=
      Or.inl ⟨⟨0, Or.inl rfl, rfl⟩, Set.inter_subset_right⟩
    rw [h] at hmem
    exact hmem
  · intro h
    have hmem : ({0} : Set (Fin 4)) ∈ canon2 ({0} : Set (Fin 4)) {1} {0, 2} :=
      Or.inl ⟨⟨0, Or.inl rfl, rfl⟩, Set.inter_subset_right⟩
    rw [h] at hmem
    exact (by decide : (2 : Fin 4) ≠ 0) (hmem.2 (Or.inr rfl))
  · intro h
    have hmem : ({0} : Set (Fin 4)) ∈ canon2 ({0} : Set (Fin 4)) {1} {0, 2} :=
      Or.inl ⟨⟨0, Or.inl rfl, rfl⟩, Set.inter_subset_right⟩
    rw [h] at hmem
    have h2 : (2 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) ∩ {0} :=
      hmem.2 ⟨Or.inr rfl, fun h20 ↦ (by decide : (2 : Fin 4) ≠ 0) h20⟩
    exact (by decide : (2 : Fin 4) ≠ 0) h2.2
  · intro h
    have hmem : ({0} : Set (Fin 4)) ∈ canon2II ({0} : Set (Fin 4)) {1} {0, 2} :=
      Or.inl ⟨⟨0, Or.inl rfl, rfl⟩, rfl⟩
    rw [h] at hmem
    exact hmem
  · intro h
    have hmem : ({0} : Set (Fin 4)) ∈ canon2II ({0} : Set (Fin 4)) {1} {0, 2} :=
      Or.inl ⟨⟨0, Or.inl rfl, rfl⟩, rfl⟩
    rw [h] at hmem
    exact (by decide : (2 : Fin 4) ≠ 0) (hmem.2 (Or.inr rfl))
  · intro h
    have hmem : ({0} : Set (Fin 4)) ∈ canon2II ({0} : Set (Fin 4)) {1} {0, 2} :=
      Or.inl ⟨⟨0, Or.inl rfl, rfl⟩, rfl⟩
    rw [h] at hmem
    have h2 : (2 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) ∩ {0} :=
      hmem.2 ⟨Or.inr rfl, fun h20 ↦ (by decide : (2 : Fin 4) ≠ 0) h20⟩
    exact (by decide : (2 : Fin 4) ≠ 0) h2.2

end PaperLib.Deontic
