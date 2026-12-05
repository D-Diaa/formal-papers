module

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Fin.VecNotation

/-!
# Multiclass Shattering, Natarajan Dimension, and Daniely–Shalev-Shwartz Dimension

Combinatorial dimension theory for binary and multiclass hypothesis classes
$\mathcal{H} \subseteq (\alpha \to \beta)$ over arbitrary input and label types:

1. **Binary classifier shattering and VC dimension**: `ProbabilityTheory.VcShatters` and
   `ProbabilityTheory.boolVcDim`, with exact bridges to `ProbabilityTheory.ShattersSet`,
   `ProbabilityTheory.HasVCDimLe`, and `Finset.vcDim`.
2. **Natarajan shattering and Natarajan dimension**: `ProbabilityTheory.NatarajanShatters`,
   `ProbabilityTheory.HasNatarajanDimLe`, `ProbabilityTheory.natarajanDim`, subset heredity, and
   exact binary specialization `ProbabilityTheory.natarajanDim_bool_eq_boolVcDim`.
3. **Daniely–Shalev-Shwartz pseudo-cubes and DS dimension**: `ProbabilityTheory.IsPseudoCube`,
   `ProbabilityTheory.DSShatters`, `ProbabilityTheory.HasDSDimLe`, `ProbabilityTheory.dsDim`,
   projection closure, universal dominance `ProbabilityTheory.natarajanDim_le_dsDim`, Boolean
   hypercube collapse, and binary specialization `ProbabilityTheory.dsDim_bool_eq_boolVcDim`.
4. **Hexagon pseudo-cube separation witness**: `ProbabilityTheory.hexagonPseudoCube` and
   `ProbabilityTheory.hexagonClass` on $\mathrm{Fin}\,2 \to \mathrm{Fin}\,3$, proving
   `natarajanDim hexagonClass = 1` and `dsDim hexagonClass = 2` under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.VcShatters`, `ProbabilityTheory.boolVcDim`,
  `ProbabilityTheory.vcShatters_iff_shattersSet`, `ProbabilityTheory.boolVcDim_le_iff_hasVCDimLe`,
  `ProbabilityTheory.vcShatters_finset_iff_shatters`, `ProbabilityTheory.boolVcDim_finset_eq`.
- `ProbabilityTheory.NatarajanShatters`, `ProbabilityTheory.HasNatarajanDimLe`,
  `ProbabilityTheory.natarajanDim`, `ProbabilityTheory.natarajanDim_le_iff_hasNatarajanDimLe`,
  `ProbabilityTheory.natarajanShatters_bool_iff_vcShatters`,
  `ProbabilityTheory.natarajanDim_bool_eq_boolVcDim`.
- `ProbabilityTheory.IsPseudoCube`, `ProbabilityTheory.DSShatters`,
  `ProbabilityTheory.HasDSDimLe`, `ProbabilityTheory.dsDim`,
  `ProbabilityTheory.dsDim_le_iff_hasDSDimLe`, `ProbabilityTheory.natarajanDim_le_dsDim`,
  `ProbabilityTheory.dsShatters_bool_iff_vcShatters`, `ProbabilityTheory.dsDim_bool_eq_boolVcDim`.
- `ProbabilityTheory.hexagonPseudoCube`, `ProbabilityTheory.hexagonClass`,
  `ProbabilityTheory.isPseudoCube_hexagonPseudoCube`,
  `ProbabilityTheory.natarajanDim_hexagonClass`, `ProbabilityTheory.dsDim_hexagonClass`,
  `ProbabilityTheory.natarajanDim_lt_dsDim_hexagonClass`,
  `ProbabilityTheory.exists_natarajanDim_lt_dsDim`.
-/

public section

open Set

namespace ProbabilityTheory

/-! ### 1. Binary Classifier Shattering and Vapnik–Chervonenkis Dimension -/

section BinaryVC
variable {α : Type*}

/-- Binary classifier shattering of a finite set $S$ by $\mathcal{H} \subseteq (\alpha \to
\mathrm{Bool})$. -/
def VcShatters (ℋ : Set (α → Bool)) (S : Finset α) : Prop :=
  ∀ g : S → Bool, ∃ h ∈ ℋ, ∀ s : S, h s.1 = g s

/-- Definitional expansion of `VcShatters`. -/
theorem vcShatters_def (ℋ : Set (α → Bool)) (S : Finset α) :
    VcShatters ℋ S = (∀ g : S → Bool, ∃ h ∈ ℋ, ∀ s : S, h s.1 = g s) := by rfl

/-- Boolean-labeling characterization of `VcShatters`. -/
@[simp, grind =] theorem vcShatters_iff {ℋ : Set (α → Bool)} {S : Finset α} :
    VcShatters ℋ S ↔ ∀ g : S → Bool, ∃ h ∈ ℋ, ∀ s : S, h s.1 = g s := by rfl

/-- Enlarging $\mathcal{H} \subseteq \mathcal{H}'$ preserves `VcShatters`. -/
theorem VcShatters.mono_left {ℋ ℋ' : Set (α → Bool)} (hsub : ℋ ⊆ ℋ') {S : Finset α}
    (h : VcShatters ℋ S) : VcShatters ℋ' S :=
  fun g ↦ let ⟨f, hf, hEq⟩ := h g; ⟨f, hsub hf, hEq⟩

/-- Passing to a subset $T \subseteq S$ preserves `VcShatters`. -/
theorem VcShatters.subset {ℋ : Set (α → Bool)} {T S : Finset α} (hTS : T ⊆ S)
    (h : VcShatters ℋ S) : VcShatters ℋ T := fun g ↦ by
  classical
  obtain ⟨f, hf, hEq⟩ := h fun s ↦ if hs : s.1 ∈ T then g ⟨s.1, hs⟩ else false
  exact ⟨f, hf, fun t ↦ by simpa [t.2] using hEq ⟨t.1, hTS t.2⟩⟩

/-- A binary hypothesis class shatters $\emptyset$ if and only if it is nonempty. -/
theorem vcShatters_empty_iff {ℋ : Set (α → Bool)} : VcShatters ℋ ∅ ↔ ℋ.Nonempty :=
  ⟨fun h ↦ let ⟨f, hf, _⟩ := h fun s ↦ (Finset.notMem_empty s.1 s.2).elim; ⟨f, hf⟩,
   fun ⟨f, hf⟩ _ ↦ ⟨f, hf, fun s ↦ (Finset.notMem_empty s.1 s.2).elim⟩⟩

/-- Equivalence between `VcShatters ℋ S` and `ShattersSet` of the positive-support family. -/
theorem vcShatters_iff_shattersSet (ℋ : Set (α → Bool)) (S : Finset α) :
    VcShatters ℋ S ↔ ShattersSet ((fun h ↦ {x : α | h x = true}) '' ℋ) (S : Set α) := by
  rw [vcShatters_iff, shattersSet_iff]
  refine ⟨fun hshat T hTS ↦ ?_, fun hshat g ↦ ?_⟩
  · classical
    obtain ⟨h, hh, hEq⟩ := hshat fun s ↦ decide (s.1 ∈ T)
    refine ⟨{x : α | h x = true}, ⟨h, hh, rfl⟩, Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hxS, hxh⟩
      exact of_decide_eq_true ((hEq ⟨x, Finset.mem_coe.mp hxS⟩).symm.trans hxh)
    · intro x hxT
      have hxS : x ∈ S := Finset.mem_coe.mp (hTS hxT)
      exact ⟨Finset.mem_coe.mpr hxS, (hEq ⟨x, hxS⟩).trans (decide_eq_true hxT)⟩
  · let T : Set α := {x : α | ∃ hx : x ∈ S, g ⟨x, hx⟩ = true}
    have hTS : T ⊆ (S : Set α) := fun _ ⟨hx, _⟩ ↦ Finset.mem_coe.mpr hx
    obtain ⟨_, ⟨h, hh, rfl⟩, hSC⟩ := hshat hTS
    refine ⟨h, hh, fun s ↦ Bool.eq_iff_iff.mpr ?_⟩
    have hmem : s.1 ∈ (S : Set α) ∩ {x : α | h x = true} ↔ s.1 ∈ T := by rw [hSC]
    simpa [T, s.2] using hmem

/-- Characteristic classifier shattering of a finite set family $\mathcal{A}$ is equivalent to
`𝒜.Shatters S`. -/
theorem vcShatters_finset_iff_shatters [DecidableEq α] (𝒜 : Finset (Finset α)) (S : Finset α) :
    VcShatters ((fun (A : Finset α) (x : α) ↦ decide (x ∈ A)) '' (𝒜 : Set (Finset α))) S ↔
      𝒜.Shatters S := by
  refine ⟨fun hshat T hTS ↦ ?_, fun hshat g ↦ ?_⟩
  · obtain ⟨_, ⟨A, hA, rfl⟩, hEq⟩ := hshat fun s ↦ decide (s.1 ∈ T)
    refine ⟨A, Finset.mem_coe.mp hA, Finset.ext fun x ↦ ?_⟩
    by_cases hxS : x ∈ S
    · have hx := hEq ⟨x, hxS⟩
      simp only [Finset.mem_inter, hxS, true_and, decide_eq_decide] at hx ⊢
      exact hx
    · have hxT : x ∉ T := fun h ↦ hxS (hTS h)
      simp [hxS, hxT]
  · let T : Finset α := (S.attach.filter fun s ↦ g s = true).map
      ⟨Subtype.val, Subtype.val_injective⟩
    have hTS : T ⊆ S := fun x hx ↦ by obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hx; exact s.2
    obtain ⟨A, hA, hSA⟩ := hshat hTS
    refine ⟨_, ⟨A, Finset.mem_coe.mpr hA, rfl⟩, fun s ↦ Bool.eq_iff_iff.mpr ?_⟩
    have hmem : s.1 ∈ S ∩ A ↔ s.1 ∈ T := by rw [hSA]
    simp only [Finset.mem_inter, s.2, true_and, T, Finset.mem_map, Finset.mem_filter,
      Finset.mem_attach, Function.Embedding.coeFn_mk] at hmem
    rw [decide_eq_true_eq]
    exact hmem.trans ⟨fun ⟨s', hs', hval⟩ ↦ by rwa [Subtype.ext hval] at hs',
      fun hg ↦ ⟨s, hg, rfl⟩⟩

/-- Vapnik–Chervonenkis dimension $\mathrm{VCdim}(\mathcal{H}) \in \mathbb{N}_\infty$ of a binary
classifier class. -/
noncomputable def boolVcDim (ℋ : Set (α → Bool)) : ℕ∞ :=
  sSup ((fun S : Finset α ↦ (S.card : ℕ∞)) '' {S : Finset α | VcShatters ℋ S})

/-- Definitional expansion of `boolVcDim`. -/
theorem boolVcDim_def (ℋ : Set (α → Bool)) :
    boolVcDim ℋ =
      sSup ((fun S : Finset α ↦ (S.card : ℕ∞)) '' {S : Finset α | VcShatters ℋ S}) := by
  rfl

/-- Every shattered finite set $S$ satisfies $|S| \le \mathrm{VCdim}(\mathcal{H})$. -/
theorem le_boolVcDim_of_vcShatters {ℋ : Set (α → Bool)} {S : Finset α} (h : VcShatters ℋ S) :
    (S.card : ℕ∞) ≤ boolVcDim ℋ := le_sSup ⟨S, h, rfl⟩

/-- Exact correspondence between `boolVcDim ℋ ≤ d` and `HasVCDimLe` of the positive-support
family. -/
theorem boolVcDim_le_iff_hasVCDimLe {ℋ : Set (α → Bool)} {d : ℕ} :
    boolVcDim ℋ ≤ (d : ℕ∞) ↔ HasVCDimLe ((fun h ↦ {x : α | h x = true}) '' ℋ) d := by
  rw [hasVCDimLe_iff_forall_card_gt]
  refine ⟨fun hle S hgt hshat ↦ ?_, fun hvc ↦ ?_⟩
  · have hcard : (S.card : ℕ∞) ≤ (d : ℕ∞) :=
      (le_boolVcDim_of_vcShatters ((vcShatters_iff_shattersSet ℋ S).mpr hshat)).trans hle
    exact not_lt_of_ge (Nat.cast_le.mp hcard) hgt
  · rw [boolVcDim_def]
    apply sSup_le
    rintro _ ⟨S, hshat, rfl⟩
    by_contra! hgt
    exact hvc S (Nat.cast_lt.mp hgt) ((vcShatters_iff_shattersSet ℋ S).mp hshat)

/-- Monotonicity of `boolVcDim` under $\mathcal{H} \subseteq \mathcal{H}'$. -/
theorem boolVcDim_mono {ℋ ℋ' : Set (α → Bool)} (hsub : ℋ ⊆ ℋ') :
    boolVcDim ℋ ≤ boolVcDim ℋ' :=
  sSup_le_sSup fun _ ⟨S, hS, hEq⟩ ↦ ⟨S, hS.mono_left hsub, hEq⟩

/-- The empty binary class has VC dimension $0$. -/
@[simp, grind =] theorem boolVcDim_empty : boolVcDim (∅ : Set (α → Bool)) = 0 :=
  le_antisymm
    (boolVcDim_le_iff_hasVCDimLe.mpr (by simpa using hasVCDimLe_empty (α := α) 0)) bot_le

/-- Every singleton binary class $\{h\}$ has VC dimension $0$. -/
@[simp, grind =] theorem boolVcDim_singleton (h : α → Bool) :
    boolVcDim ({h} : Set (α → Bool)) = 0 :=
  le_antisymm
    (boolVcDim_le_iff_hasVCDimLe.mpr (by simpa using hasVCDimLe_singleton {x : α | h x = true} 0))
    bot_le

/-- Domain-cardinality bound $\mathrm{VCdim}(\mathcal{H}) \le |\alpha|$ on a finite type. -/
theorem boolVcDim_le_card [Fintype α] (ℋ : Set (α → Bool)) :
    boolVcDim ℋ ≤ Fintype.card α := by
  rw [boolVcDim_def]
  exact sSup_le fun _ ⟨S, _, hEq⟩ ↦ hEq ▸ Nat.cast_le.mpr (Finset.card_le_univ S)

/-- Agreement between `boolVcDim` of the characteristic classifier class of $\mathcal{A}$ and
`(𝒜.vcDim : ℕ∞)`. -/
theorem boolVcDim_finset_eq [DecidableEq α] (𝒜 : Finset (Finset α)) :
    boolVcDim ((fun (A : Finset α) (x : α) ↦ decide (x ∈ A)) '' (𝒜 : Set (Finset α))) =
      (𝒜.vcDim : ℕ∞) := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | hne
  · have h0 : (∅ : Finset (Finset α)).shatterer = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦
        Finset.not_nonempty_empty (Finset.mem_shatterer.mp hS).nonempty
    simp [Finset.vcDim, h0]
  · refine le_antisymm ?_ ?_
    · rw [boolVcDim_def]
      exact sSup_le fun _ ⟨S, hshat, hEq⟩ ↦
        hEq ▸ Nat.cast_le.mpr ((vcShatters_finset_iff_shatters 𝒜 S).mp hshat).card_le_vcDim
    · have hshat_ne : 𝒜.shatterer.Nonempty := ⟨∅, Finset.mem_shatterer.mpr (by simpa using hne)⟩
      obtain ⟨S, hS, hsup⟩ := Finset.exists_mem_eq_sup 𝒜.shatterer hshat_ne Finset.card
      rw [show 𝒜.vcDim = S.card from hsup]
      exact le_boolVcDim_of_vcShatters
        ((vcShatters_finset_iff_shatters 𝒜 S).mpr (Finset.mem_shatterer.mp hS))
end BinaryVC

/-! ### 2. Natarajan Shattering and Natarajan Dimension -/

section Natarajan
variable {α β : Type*}

/-- Natarajan shattering of a finite set $S$ by $\mathcal{H} \subseteq (\alpha \to \beta)$ via two
pointwise distinct labelings $f_0, f_1 : S \to \beta$. -/
def NatarajanShatters (ℋ : Set (α → β)) (S : Finset α) : Prop :=
  ∃ f₀ f₁ : S → β, (∀ s : S, f₀ s ≠ f₁ s) ∧
    ∀ b : S → Bool, ∃ h ∈ ℋ, ∀ s : S, h s.1 = if b s then f₁ s else f₀ s

/-- Definitional expansion of `NatarajanShatters`. -/
theorem natarajanShatters_def (ℋ : Set (α → β)) (S : Finset α) :
    NatarajanShatters ℋ S = (∃ f₀ f₁ : S → β, (∀ s : S, f₀ s ≠ f₁ s) ∧
      ∀ b : S → Bool, ∃ h ∈ ℋ, ∀ s : S, h s.1 = if b s then f₁ s else f₀ s) := by rfl

/-- Explicit witness characterization of `NatarajanShatters`. -/
@[simp, grind =] theorem natarajanShatters_iff {ℋ : Set (α → β)} {S : Finset α} :
    NatarajanShatters ℋ S ↔ ∃ f₀ f₁ : S → β, (∀ s : S, f₀ s ≠ f₁ s) ∧
      ∀ b : S → Bool, ∃ h ∈ ℋ, ∀ s : S, h s.1 = if b s then f₁ s else f₀ s := by rfl

/-- Enlarging $\mathcal{H} \subseteq \mathcal{H}'$ preserves `NatarajanShatters`. -/
theorem NatarajanShatters.mono_left {ℋ ℋ' : Set (α → β)} (hsub : ℋ ⊆ ℋ') {S : Finset α}
    (h : NatarajanShatters ℋ S) : NatarajanShatters ℋ' S :=
  let ⟨f₀, f₁, hne, hb⟩ := h
  ⟨f₀, f₁, hne, fun b ↦ let ⟨f, hf, hEq⟩ := hb b; ⟨f, hsub hf, hEq⟩⟩

/-- Passing to a subset $T \subseteq S$ preserves `NatarajanShatters`. -/
theorem NatarajanShatters.subset {ℋ : Set (α → β)} {T S : Finset α} (hTS : T ⊆ S)
    (h : NatarajanShatters ℋ S) : NatarajanShatters ℋ T := by
  classical
  obtain ⟨f₀, f₁, hne, hb⟩ := h
  refine ⟨fun t ↦ f₀ ⟨t.1, hTS t.2⟩, fun t ↦ f₁ ⟨t.1, hTS t.2⟩, fun t ↦ hne ⟨t.1, hTS t.2⟩,
    fun b ↦ ?_⟩
  obtain ⟨f, hf, hEq⟩ := hb fun s ↦ if hs : s.1 ∈ T then b ⟨s.1, hs⟩ else false
  exact ⟨f, hf, fun t ↦ by simpa [t.2] using hEq ⟨t.1, hTS t.2⟩⟩

/-- A multiclass family Natarajan-shatters $\emptyset$ if and only if it is nonempty. -/
theorem natarajanShatters_empty_iff {ℋ : Set (α → β)} :
    NatarajanShatters ℋ ∅ ↔ ℋ.Nonempty :=
  ⟨fun ⟨_, _, _, hb⟩ ↦
     let ⟨h, hh, _⟩ := hb fun s ↦ (Finset.notMem_empty s.1 s.2).elim; ⟨h, hh⟩,
   fun ⟨h, hh⟩ ↦ ⟨fun s ↦ (Finset.notMem_empty s.1 s.2).elim,
     fun s ↦ (Finset.notMem_empty s.1 s.2).elim,
     fun s ↦ (Finset.notMem_empty s.1 s.2).elim,
     fun _ ↦ ⟨h, hh, fun s ↦ (Finset.notMem_empty s.1 s.2).elim⟩⟩⟩

/-- Bounded Natarajan dimension: no $(d + 1)$-element subset is Natarajan-shattered. -/
def HasNatarajanDimLe (ℋ : Set (α → β)) (d : ℕ) : Prop :=
  ∀ S : Finset α, S.card = d + 1 → ¬ NatarajanShatters ℋ S

/-- Definitional expansion of `HasNatarajanDimLe`. -/
theorem hasNatarajanDimLe_def (ℋ : Set (α → β)) (d : ℕ) :
    HasNatarajanDimLe ℋ d = (∀ S : Finset α, S.card = d + 1 → ¬ NatarajanShatters ℋ S) := by rfl

/-- Characterization of `HasNatarajanDimLe`. -/
@[simp, grind =] theorem hasNatarajanDimLe_iff {ℋ : Set (α → β)} {d : ℕ} :
    HasNatarajanDimLe ℋ d ↔ ∀ S : Finset α, S.card = d + 1 → ¬ NatarajanShatters ℋ S := by rfl

/-- `HasNatarajanDimLe ℋ d` holds iff no finite subset of size $> d$ is Natarajan-shattered. -/
theorem hasNatarajanDimLe_iff_forall_card_gt {ℋ : Set (α → β)} {d : ℕ} :
    HasNatarajanDimLe ℋ d ↔ ∀ S : Finset α, d < S.card → ¬ NatarajanShatters ℋ S := by
  refine ⟨fun h S hgt hshat ↦ ?_, fun h S hcard ↦ h S (by omega)⟩
  obtain ⟨T, hTS, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  exact h T hcard (hshat.subset hTS)

/-- Restricting to $\mathcal{H} \subseteq \mathcal{H}'$ preserves `HasNatarajanDimLe`. -/
theorem HasNatarajanDimLe.mono_left {ℋ ℋ' : Set (α → β)} (hsub : ℋ ⊆ ℋ') {d : ℕ}
    (h : HasNatarajanDimLe ℋ' d) : HasNatarajanDimLe ℋ d :=
  fun S hS hshat ↦ h S hS (hshat.mono_left hsub)

/-- Increasing $d_1 \le d_2$ preserves `HasNatarajanDimLe`. -/
theorem HasNatarajanDimLe.mono_dim {ℋ : Set (α → β)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasNatarajanDimLe ℋ d₁) : HasNatarajanDimLe ℋ d₂ :=
  hasNatarajanDimLe_iff_forall_card_gt.mpr fun S hgt ↦
    hasNatarajanDimLe_iff_forall_card_gt.mp h S (lt_of_le_of_lt hd hgt)

/-- The empty class has Natarajan dimension at most $d$ for every $d \in \mathbb{N}$. -/
theorem hasNatarajanDimLe_empty (d : ℕ) : HasNatarajanDimLe (∅ : Set (α → β)) d :=
  fun _ _ ⟨_, _, _, hb⟩ ↦ let ⟨_, hh, _⟩ := hb fun _ ↦ false; notMem_empty _ hh

/-- Every singleton class $\{h\}$ has Natarajan dimension at most $d \in \mathbb{N}$. -/
theorem hasNatarajanDimLe_singleton (h : α → β) (d : ℕ) :
    HasNatarajanDimLe ({h} : Set (α → β)) d := by
  refine HasNatarajanDimLe.mono_dim (Nat.zero_le d) fun S hS ⟨f₀, f₁, hne, hb⟩ ↦ ?_
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
  let s₀ : ({a} : Finset α) := ⟨a, Finset.mem_singleton_self a⟩
  obtain ⟨h₀, hh₀, hEq₀⟩ := hb fun _ ↦ false
  obtain ⟨h₁, hh₁, hEq₁⟩ := hb fun _ ↦ true
  rw [mem_singleton_iff.mp hh₀] at hEq₀; rw [mem_singleton_iff.mp hh₁] at hEq₁
  exact hne s₀ ((hEq₀ s₀).symm.trans (hEq₁ s₀))

/-- Natarajan dimension $\mathrm{Ndim}(\mathcal{H}) \in \mathbb{N}_\infty$ of $\mathcal{H}$. -/
noncomputable def natarajanDim (ℋ : Set (α → β)) : ℕ∞ :=
  sSup ((fun S : Finset α ↦ (S.card : ℕ∞)) '' {S : Finset α | NatarajanShatters ℋ S})

/-- Definitional expansion of `natarajanDim`. -/
theorem natarajanDim_def (ℋ : Set (α → β)) :
    natarajanDim ℋ =
      sSup ((fun S : Finset α ↦ (S.card : ℕ∞)) '' {S : Finset α | NatarajanShatters ℋ S}) := by
  rfl

/-- Every Natarajan-shattered finite set $S$ satisfies $|S| \le \mathrm{Ndim}(\mathcal{H})$. -/
theorem le_natarajanDim_of_natarajanShatters {ℋ : Set (α → β)} {S : Finset α}
    (h : NatarajanShatters ℋ S) : (S.card : ℕ∞) ≤ natarajanDim ℋ := le_sSup ⟨S, h, rfl⟩

/-- Exact correspondence between `natarajanDim ℋ ≤ d` and `HasNatarajanDimLe ℋ d`. -/
theorem natarajanDim_le_iff_hasNatarajanDimLe {ℋ : Set (α → β)} {d : ℕ} :
    natarajanDim ℋ ≤ (d : ℕ∞) ↔ HasNatarajanDimLe ℋ d := by
  rw [hasNatarajanDimLe_iff_forall_card_gt]
  refine ⟨fun hle S hgt hshat ↦ ?_, fun hnd ↦ ?_⟩
  · have hcard : (S.card : ℕ∞) ≤ (d : ℕ∞) :=
      (le_natarajanDim_of_natarajanShatters hshat).trans hle
    exact not_lt_of_ge (Nat.cast_le.mp hcard) hgt
  · rw [natarajanDim_def]
    apply sSup_le
    rintro _ ⟨S, hshat, rfl⟩
    by_contra! hgt
    exact hnd S (Nat.cast_lt.mp hgt) hshat

/-- Monotonicity of `natarajanDim` under $\mathcal{H} \subseteq \mathcal{H}'$. -/
theorem natarajanDim_mono {ℋ ℋ' : Set (α → β)} (hsub : ℋ ⊆ ℋ') :
    natarajanDim ℋ ≤ natarajanDim ℋ' :=
  sSup_le_sSup fun _ ⟨S, hS, hEq⟩ ↦ ⟨S, hS.mono_left hsub, hEq⟩

/-- The empty multiclass family has Natarajan dimension $0$. -/
@[simp, grind =] theorem natarajanDim_empty : natarajanDim (∅ : Set (α → β)) = 0 :=
  le_antisymm (natarajanDim_le_iff_hasNatarajanDimLe.mpr (hasNatarajanDimLe_empty 0)) bot_le

/-- Every singleton multiclass family $\{h\}$ has Natarajan dimension $0$. -/
@[simp, grind =] theorem natarajanDim_singleton (h : α → β) :
    natarajanDim ({h} : Set (α → β)) = 0 :=
  le_antisymm (natarajanDim_le_iff_hasNatarajanDimLe.mpr (hasNatarajanDimLe_singleton h 0)) bot_le

/-- Domain-cardinality bound $\mathrm{Ndim}(\mathcal{H}) \le |\alpha|$ on a finite type. -/
theorem natarajanDim_le_card [Fintype α] (ℋ : Set (α → β)) : natarajanDim ℋ ≤ Fintype.card α := by
  rw [natarajanDim_def]
  exact sSup_le fun _ ⟨S, _, hEq⟩ ↦ hEq ▸ Nat.cast_le.mpr (Finset.card_le_univ S)

/-- For $\beta = \mathrm{Bool}$, `NatarajanShatters` coincides with `VcShatters`. -/
theorem natarajanShatters_bool_iff_vcShatters (ℋ : Set (α → Bool)) (S : Finset α) :
    NatarajanShatters ℋ S ↔ VcShatters ℋ S := by
  refine ⟨fun ⟨f₀, f₁, hne, hb⟩ g ↦ ?_, fun hvc ↦ ?_⟩
  · obtain ⟨h, hh, hEq⟩ := hb fun s ↦ g s == f₁ s
    refine ⟨h, hh, fun s ↦ (hEq s).trans ?_⟩
    have hs : f₀ s ≠ f₁ s := hne s
    rcases h0 : f₀ s <;> rcases h1 : f₁ s <;> rcases hg : g s <;> simp_all
  · refine ⟨fun _ ↦ false, fun _ ↦ true, fun _ ↦ Bool.false_ne_true, fun b ↦ ?_⟩
    obtain ⟨h, hh, hEq⟩ := hvc b
    exact ⟨h, hh, fun s ↦ (hEq s).trans (by cases b s <;> rfl)⟩

/-- Exact agreement $\mathrm{Ndim}(\mathcal{H}) = \mathrm{VCdim}(\mathcal{H})$ on `Bool`. -/
theorem natarajanDim_bool_eq_boolVcDim (ℋ : Set (α → Bool)) :
    natarajanDim ℋ = boolVcDim ℋ := by
  simp only [natarajanDim_def, boolVcDim_def, natarajanShatters_bool_iff_vcShatters]
end Natarajan

/-! ### 3. Daniely–Shalev-Shwartz Pseudo-Cubes and DS Dimension -/

section DanielyShalevShwartz
variable {α β : Type*}

/-- Daniely–Shalev-Shwartz pseudo-cube: a nonempty finite set $F \subseteq (\iota \to \beta)$
closed under coordinatewise single-coordinate flips. -/
def IsPseudoCube {ι β : Type*} (F : Finset (ι → β)) : Prop :=
  F.Nonempty ∧ ∀ f ∈ F, ∀ i : ι, ∃ g ∈ F, g i ≠ f i ∧ ∀ j : ι, j ≠ i → g j = f j

/-- Definitional expansion of `IsPseudoCube`. -/
theorem isPseudoCube_def {ι β : Type*} (F : Finset (ι → β)) :
    IsPseudoCube F =
      (F.Nonempty ∧ ∀ f ∈ F, ∀ i : ι, ∃ g ∈ F, g i ≠ f i ∧ ∀ j : ι, j ≠ i → g j = f j) := by rfl

/-- Neighbor-flip characterization of `IsPseudoCube`. -/
@[simp, grind =] theorem isPseudoCube_iff {ι β : Type*} {F : Finset (ι → β)} :
    IsPseudoCube F ↔
      F.Nonempty ∧ ∀ f ∈ F, ∀ i : ι, ∃ g ∈ F, g i ≠ f i ∧ ∀ j : ι, j ≠ i → g j = f j := by rfl

/-- Every pseudo-cube is nonempty. -/
theorem IsPseudoCube.nonempty {ι β : Type*} {F : Finset (ι → β)} (hF : IsPseudoCube F) :
    F.Nonempty := hF.1

private lemma isPseudoCube_mem_bool_of_agree_outside {ι : Type*} {F : Finset (ι → Bool)}
    (hF : IsPseudoCube F) (D : Finset ι) :
    ∀ f ∈ F, ∀ g : ι → Bool, (∀ i : ι, i ∉ D → g i = f i) → g ∈ F := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    intro f hf g hagree
    exact (funext fun i ↦ hagree i (Finset.notMem_empty i)) ▸ hf
  | insert a D _ ih =>
    intro f hf g hagree
    by_cases hga : g a = f a
    · refine ih f hf g fun i hiD ↦ ?_
      by_cases hia : i = a
      · exact hia ▸ hga
      · exact hagree i fun hmem ↦ (Finset.mem_insert.mp hmem).elim hia hiD
    · obtain ⟨f', hf', hf'a, hf'j⟩ := hF.2 f hf a
      have hg_eq : g a = f' a := by
        rcases h1 : g a <;> rcases h2 : f a <;> rcases h3 : f' a <;> simp_all
      refine ih f' hf' g fun i hiD ↦ ?_
      by_cases hia : i = a
      · exact hia ▸ hg_eq
      · exact (hagree i fun hmem ↦ (Finset.mem_insert.mp hmem).elim hia hiD).trans
          (hf'j i hia).symm

/-- Every Boolean pseudo-cube over a finite index type contains every labeling
$g : \iota \to \mathrm{Bool}$. -/
theorem IsPseudoCube.mem_bool {ι : Type*} [Finite ι] {F : Finset (ι → Bool)}
    (hF : IsPseudoCube F) (g : ι → Bool) : g ∈ F := by
  cases nonempty_fintype ι
  obtain ⟨f₀, hf₀⟩ := hF.1
  exact isPseudoCube_mem_bool_of_agree_outside hF Finset.univ f₀ hf₀ g
    fun i hi ↦ (hi (Finset.mem_univ i)).elim

/-- Every Boolean pseudo-cube over a `Fintype` index set equals `Finset.univ`. -/
theorem IsPseudoCube.eq_univ_bool {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Finset (ι → Bool)}
    (hF : IsPseudoCube F) : F = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr hF.mem_bool

/-- Daniely–Shalev-Shwartz shattering of a finite set $S$ by $\mathcal{H} \subseteq (\alpha \to
\beta)$. -/
def DSShatters (ℋ : Set (α → β)) (S : Finset α) : Prop :=
  ∃ F : Finset (S → β), IsPseudoCube F ∧
    (↑F : Set (S → β)) ⊆ (fun (h : α → β) (s : S) ↦ h s.1) '' ℋ

/-- Definitional expansion of `DSShatters`. -/
theorem dsShatters_def (ℋ : Set (α → β)) (S : Finset α) :
    DSShatters ℋ S = (∃ F : Finset (S → β), IsPseudoCube F ∧
      (↑F : Set (S → β)) ⊆ (fun (h : α → β) (s : S) ↦ h s.1) '' ℋ) := by rfl

/-- Pseudo-cube containment characterization of `DSShatters`. -/
@[simp, grind =] theorem dsShatters_iff {ℋ : Set (α → β)} {S : Finset α} :
    DSShatters ℋ S ↔ ∃ F : Finset (S → β), IsPseudoCube F ∧
      (↑F : Set (S → β)) ⊆ (fun (h : α → β) (s : S) ↦ h s.1) '' ℋ := by rfl

/-- Enlarging $\mathcal{H} \subseteq \mathcal{H}'$ preserves `DSShatters`. -/
theorem DSShatters.mono_left {ℋ ℋ' : Set (α → β)} (hsub : ℋ ⊆ ℋ') {S : Finset α}
    (h : DSShatters ℋ S) : DSShatters ℋ' S :=
  let ⟨F, hF, hFsub⟩ := h; ⟨F, hF, hFsub.trans (image_mono hsub)⟩

/-- Passing to a subset $T \subseteq S$ preserves `DSShatters` by coordinate restriction. -/
theorem DSShatters.subset {ℋ : Set (α → β)} {T S : Finset α} (hTS : T ⊆ S)
    (h : DSShatters ℋ S) : DSShatters ℋ T := by
  classical
  obtain ⟨F, ⟨hFne, hFcube⟩, hFsub⟩ := h
  let res : (S → β) → (T → β) := fun f t ↦ f ⟨t.1, hTS t.2⟩
  refine ⟨F.image res, ⟨hFne.image res, fun f' hf' t ↦ ?_⟩, fun f' hf' ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
    obtain ⟨g, hg, hne, heq⟩ := hFcube f hf ⟨t.1, hTS t.2⟩
    refine ⟨res g, Finset.mem_image_of_mem res hg, hne, fun t' ht' ↦ heq ⟨t'.1, hTS t'.2⟩ ?_⟩
    exact fun hval ↦ ht' (Subtype.ext (Subtype.mk.inj hval))
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf')
    obtain ⟨h₀, hh₀, hEq⟩ := hFsub (Finset.mem_coe.mpr hf)
    exact ⟨h₀, hh₀, funext fun t ↦ congrFun hEq ⟨t.1, hTS t.2⟩⟩

/-- A multiclass family DS-shatters $\emptyset$ if and only if it is nonempty. -/
theorem dsShatters_empty_iff {ℋ : Set (α → β)} : DSShatters ℋ ∅ ↔ ℋ.Nonempty := by
  refine ⟨fun ⟨F, ⟨⟨f, hf⟩, _⟩, hFsub⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ?_⟩
  · obtain ⟨h, hh, _⟩ := hFsub (Finset.mem_coe.mpr hf); exact ⟨h, hh⟩
  · refine ⟨{fun s ↦ h s.1},
      ⟨Finset.singleton_nonempty _, fun _ _ s ↦ (Finset.notMem_empty s.1 s.2).elim⟩, ?_⟩
    simp only [Finset.coe_singleton, singleton_subset_iff]
    exact ⟨h, hh, rfl⟩

/-- Bounded Daniely–Shalev-Shwartz dimension: no $(d + 1)$-element subset is DS-shattered. -/
def HasDSDimLe (ℋ : Set (α → β)) (d : ℕ) : Prop :=
  ∀ S : Finset α, S.card = d + 1 → ¬ DSShatters ℋ S

/-- Definitional expansion of `HasDSDimLe`. -/
theorem hasDSDimLe_def (ℋ : Set (α → β)) (d : ℕ) :
    HasDSDimLe ℋ d = (∀ S : Finset α, S.card = d + 1 → ¬ DSShatters ℋ S) := by rfl

/-- Characterization of `HasDSDimLe`. -/
@[simp, grind =] theorem hasDSDimLe_iff {ℋ : Set (α → β)} {d : ℕ} :
    HasDSDimLe ℋ d ↔ ∀ S : Finset α, S.card = d + 1 → ¬ DSShatters ℋ S := by rfl

/-- `HasDSDimLe ℋ d` holds iff no finite subset of size $> d$ is DS-shattered. -/
theorem hasDSDimLe_iff_forall_card_gt {ℋ : Set (α → β)} {d : ℕ} :
    HasDSDimLe ℋ d ↔ ∀ S : Finset α, d < S.card → ¬ DSShatters ℋ S := by
  refine ⟨fun h S hgt hshat ↦ ?_, fun h S hcard ↦ h S (by omega)⟩
  obtain ⟨T, hTS, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  exact h T hcard (hshat.subset hTS)

/-- Restricting to $\mathcal{H} \subseteq \mathcal{H}'$ preserves `HasDSDimLe`. -/
theorem HasDSDimLe.mono_left {ℋ ℋ' : Set (α → β)} (hsub : ℋ ⊆ ℋ') {d : ℕ}
    (h : HasDSDimLe ℋ' d) : HasDSDimLe ℋ d :=
  fun S hS hshat ↦ h S hS (hshat.mono_left hsub)

/-- Increasing $d_1 \le d_2$ preserves `HasDSDimLe`. -/
theorem HasDSDimLe.mono_dim {ℋ : Set (α → β)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (h : HasDSDimLe ℋ d₁) :
    HasDSDimLe ℋ d₂ :=
  hasDSDimLe_iff_forall_card_gt.mpr fun S hgt ↦
    hasDSDimLe_iff_forall_card_gt.mp h S (lt_of_le_of_lt hd hgt)

/-- The empty class has DS dimension at most $d$ for every $d \in \mathbb{N}$. -/
theorem hasDSDimLe_empty (d : ℕ) : HasDSDimLe (∅ : Set (α → β)) d :=
  fun _ _ ⟨_, ⟨⟨_, hf⟩, _⟩, hFsub⟩ ↦
    let ⟨_, hh, _⟩ := hFsub (Finset.mem_coe.mpr hf); notMem_empty _ hh

/-- Every singleton class $\{h\}$ has DS dimension at most $d$ for all $d \in \mathbb{N}$. -/
theorem hasDSDimLe_singleton (h : α → β) (d : ℕ) : HasDSDimLe ({h} : Set (α → β)) d := by
  refine HasDSDimLe.mono_dim (Nat.zero_le d) fun S hS ⟨F, ⟨⟨f, hf⟩, hcube⟩, hFsub⟩ ↦ ?_
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
  let s₀ : ({a} : Finset α) := ⟨a, Finset.mem_singleton_self a⟩
  obtain ⟨g, hg, hne, _⟩ := hcube f hf s₀
  obtain ⟨h₁, hh₁, hEq₁⟩ := hFsub (Finset.mem_coe.mpr hf)
  obtain ⟨h₂, hh₂, hEq₂⟩ := hFsub (Finset.mem_coe.mpr hg)
  rw [mem_singleton_iff.mp hh₁] at hEq₁; rw [mem_singleton_iff.mp hh₂] at hEq₂
  exact hne (congrFun (hEq₂.symm.trans hEq₁) s₀)

/-- Daniely–Shalev-Shwartz dimension $\mathrm{DSdim}(\mathcal{H}) \in \mathbb{N}_\infty$. -/
noncomputable def dsDim (ℋ : Set (α → β)) : ℕ∞ :=
  sSup ((fun S : Finset α ↦ (S.card : ℕ∞)) '' {S : Finset α | DSShatters ℋ S})

/-- Definitional expansion of `dsDim`. -/
theorem dsDim_def (ℋ : Set (α → β)) :
    dsDim ℋ = sSup ((fun S : Finset α ↦ (S.card : ℕ∞)) '' {S : Finset α | DSShatters ℋ S}) := by
  rfl

/-- Every DS-shattered finite set $S$ satisfies $|S| \le \mathrm{DSdim}(\mathcal{H})$. -/
theorem le_dsDim_of_dsShatters {ℋ : Set (α → β)} {S : Finset α} (h : DSShatters ℋ S) :
    (S.card : ℕ∞) ≤ dsDim ℋ := le_sSup ⟨S, h, rfl⟩

/-- Exact correspondence between `dsDim ℋ ≤ d` and `HasDSDimLe ℋ d`. -/
theorem dsDim_le_iff_hasDSDimLe {ℋ : Set (α → β)} {d : ℕ} :
    dsDim ℋ ≤ (d : ℕ∞) ↔ HasDSDimLe ℋ d := by
  rw [hasDSDimLe_iff_forall_card_gt]
  refine ⟨fun hle S hgt hshat ↦ ?_, fun hds ↦ ?_⟩
  · have hcard : (S.card : ℕ∞) ≤ (d : ℕ∞) := (le_dsDim_of_dsShatters hshat).trans hle
    exact not_lt_of_ge (Nat.cast_le.mp hcard) hgt
  · rw [dsDim_def]
    apply sSup_le
    rintro _ ⟨S, hshat, rfl⟩
    by_contra! hgt
    exact hds S (Nat.cast_lt.mp hgt) hshat

/-- Monotonicity of `dsDim` under $\mathcal{H} \subseteq \mathcal{H}'$. -/
theorem dsDim_mono {ℋ ℋ' : Set (α → β)} (hsub : ℋ ⊆ ℋ') : dsDim ℋ ≤ dsDim ℋ' :=
  sSup_le_sSup fun _ ⟨S, hS, hEq⟩ ↦ ⟨S, hS.mono_left hsub, hEq⟩

/-- The empty multiclass family has DS dimension $0$. -/
@[simp, grind =] theorem dsDim_empty : dsDim (∅ : Set (α → β)) = 0 :=
  le_antisymm (dsDim_le_iff_hasDSDimLe.mpr (hasDSDimLe_empty 0)) bot_le

/-- Every singleton multiclass family $\{h\}$ has DS dimension $0$. -/
@[simp, grind =] theorem dsDim_singleton (h : α → β) : dsDim ({h} : Set (α → β)) = 0 :=
  le_antisymm (dsDim_le_iff_hasDSDimLe.mpr (hasDSDimLe_singleton h 0)) bot_le

/-- Domain-cardinality bound $\mathrm{DSdim}(\mathcal{H}) \le |\alpha|$ on a finite type. -/
theorem dsDim_le_card [Fintype α] (ℋ : Set (α → β)) : dsDim ℋ ≤ Fintype.card α := by
  rw [dsDim_def]
  exact sSup_le fun _ ⟨S, _, hEq⟩ ↦ hEq ▸ Nat.cast_le.mpr (Finset.card_le_univ S)

/-- Every pseudo-cube $F$ on a finite domain $\alpha$ DS-shatters `Finset.univ`. -/
theorem IsPseudoCube.dsShatters_univ [Fintype α] {F : Finset (α → β)} (hF : IsPseudoCube F) :
    DSShatters (F : Set (α → β)) (Finset.univ : Finset α) := by
  classical
  let res : (α → β) → (↥(Finset.univ : Finset α) → β) := fun f s ↦ f s.1
  refine ⟨F.image res, ⟨hF.1.image res, fun f' hf' s ↦ ?_⟩, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
    obtain ⟨g, hg, hne, heq⟩ := hF.2 f hf s.1
    refine ⟨res g, Finset.mem_image_of_mem res hg, hne, fun t hts ↦ heq t.1 ?_⟩
    exact fun hval ↦ hts (Subtype.ext hval)
  · rw [Finset.coe_image]

/-- Every pseudo-cube $F$ on a finite domain $\alpha$ has DS dimension `Fintype.card α`. -/
theorem IsPseudoCube.dsDim_eq_card [Fintype α] {F : Finset (α → β)} (hF : IsPseudoCube F) :
    dsDim (F : Set (α → β)) = Fintype.card α :=
  le_antisymm (dsDim_le_card _) (by simpa using le_dsDim_of_dsShatters hF.dsShatters_univ)

/-- Natarajan shattering implies DS shattering via the embedded Boolean hypercube. -/
theorem NatarajanShatters.dsShatters {ℋ : Set (α → β)} {S : Finset α}
    (h : NatarajanShatters ℋ S) : DSShatters ℋ S := by
  classical
  obtain ⟨f₀, f₁, hne, hb⟩ := h
  let φ : (S → Bool) → (S → β) := fun b s ↦ if b s then f₁ s else f₀ s
  refine ⟨(Finset.univ : Finset (S → Bool)).image φ,
    ⟨⟨φ fun _ ↦ false, Finset.mem_image_of_mem φ (Finset.mem_univ _)⟩, fun f hf i ↦ ?_⟩, ?_⟩
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf
    let b' : S → Bool := Function.update b i (!b i)
    refine ⟨φ b', Finset.mem_image_of_mem φ (Finset.mem_univ b'), ?_, fun j hji ↦ ?_⟩
    · have hbi := hne i
      simp only [φ, b', Function.update_self]; cases b i <;> simp [hbi, hbi.symm]
    · simp [φ, b', Function.update_of_ne hji]
  · intro f hf
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hf)
    obtain ⟨h₀, hh₀, hEq⟩ := hb b
    exact ⟨h₀, hh₀, funext hEq⟩

/-- Bounded DS dimension implies bounded Natarajan dimension at the same threshold. -/
theorem HasDSDimLe.hasNatarajanDimLe {ℋ : Set (α → β)} {d : ℕ} (h : HasDSDimLe ℋ d) :
    HasNatarajanDimLe ℋ d :=
  fun S hS hshat ↦ h S hS hshat.dsShatters

/-- Universal dominance $\mathrm{Ndim}(\mathcal{H}) \le \mathrm{DSdim}(\mathcal{H})$. -/
theorem natarajanDim_le_dsDim (ℋ : Set (α → β)) : natarajanDim ℋ ≤ dsDim ℋ :=
  sSup_le_sSup fun _ ⟨S, hS, hEq⟩ ↦ ⟨S, hS.dsShatters, hEq⟩

/-- For $\beta = \mathrm{Bool}$, `DSShatters` coincides with `VcShatters`. -/
theorem dsShatters_bool_iff_vcShatters (ℋ : Set (α → Bool)) (S : Finset α) :
    DSShatters ℋ S ↔ VcShatters ℋ S := by
  refine ⟨fun ⟨F, hF, hFsub⟩ g ↦ ?_,
    fun hvc ↦ ((natarajanShatters_bool_iff_vcShatters ℋ S).mpr hvc).dsShatters⟩
  obtain ⟨h, hh, hEq⟩ := hFsub (Finset.mem_coe.mpr (hF.mem_bool g))
  exact ⟨h, hh, fun s ↦ congrFun hEq s⟩

/-- Exact agreement $\mathrm{DSdim}(\mathcal{H}) = \mathrm{VCdim}(\mathcal{H})$ on `Bool`. -/
theorem dsDim_bool_eq_boolVcDim (ℋ : Set (α → Bool)) :
    dsDim ℋ = boolVcDim ℋ := by
  simp only [dsDim_def, boolVcDim_def, dsShatters_bool_iff_vcShatters]
end DanielyShalevShwartz

/-! ### 4. Hexagon Pseudo-Cube Separation Between Natarajan and DS Dimension -/

section HexagonSeparation

/-- The $6$-element hexagon pseudo-cube $\{(0,0),(1,0),(1,1),(2,1),(2,2),(0,2)\}$ on
$\mathrm{Fin}\,2 \to \mathrm{Fin}\,3$. -/
def hexagonPseudoCube : Finset (Fin 2 → Fin 3) :=
  {![0, 0], ![1, 0], ![1, 1], ![2, 1], ![2, 2], ![0, 2]}

/-- Definitional expansion of `hexagonPseudoCube`. -/
theorem hexagonPseudoCube_def :
    hexagonPseudoCube = {![0, 0], ![1, 0], ![1, 1], ![2, 1], ![2, 2], ![0, 2]} := by rfl

/-- `hexagonPseudoCube` has exact cardinality $6$. -/
theorem card_hexagonPseudoCube : hexagonPseudoCube.card = 6 := by decide

/-- `hexagonPseudoCube` is a $2$-dimensional pseudo-cube over $\mathrm{Fin}\,3$. -/
theorem isPseudoCube_hexagonPseudoCube : IsPseudoCube hexagonPseudoCube := by
  rw [isPseudoCube_iff]; decide

/-- Hypothesis class underlying `hexagonPseudoCube` on $\mathrm{Fin}\,2 \to \mathrm{Fin}\,3$. -/
def hexagonClass : Set (Fin 2 → Fin 3) := (hexagonPseudoCube : Set (Fin 2 → Fin 3))

/-- Definitional expansion of `hexagonClass`. -/
theorem hexagonClass_def : hexagonClass = (hexagonPseudoCube : Set (Fin 2 → Fin 3)) := by rfl

/-- Membership in `hexagonClass` reduces to membership in `hexagonPseudoCube`. -/
@[simp, grind =] theorem mem_hexagonClass_iff {f : Fin 2 → Fin 3} :
    f ∈ hexagonClass ↔ f ∈ hexagonPseudoCube := Finset.mem_coe

/-- `hexagonClass` DS-shatters the full $2$-point domain `Finset.univ`. -/
theorem dsShatters_hexagonClass_univ :
    DSShatters hexagonClass (Finset.univ : Finset (Fin 2)) :=
  isPseudoCube_hexagonPseudoCube.dsShatters_univ

/-- Exact DS dimension $\mathrm{DSdim}(\mathrm{hexagonClass}) = 2$. -/
theorem dsDim_hexagonClass : dsDim hexagonClass = 2 := by
  simpa [hexagonClass_def] using isPseudoCube_hexagonPseudoCube.dsDim_eq_card

private lemma eq_vec_two (h : Fin 2 → Fin 3) : h = ![h 0, h 1] := by
  ext i; fin_cases i <;> rfl

private lemma not_rect_in_hexagonPseudoCube :
    ∀ a₀ a₁ c₀ c₁ : Fin 3, a₀ ≠ a₁ → c₀ ≠ c₁ →
      ¬ (![a₀, c₀] ∈ hexagonPseudoCube ∧ ![a₀, c₁] ∈ hexagonPseudoCube ∧
         ![a₁, c₀] ∈ hexagonPseudoCube ∧ ![a₁, c₁] ∈ hexagonPseudoCube) := by decide

/-- `hexagonClass` does not Natarajan-shatter `Finset.univ : Finset (Fin 2)`. -/
theorem not_natarajanShatters_hexagonClass_univ :
    ¬ NatarajanShatters hexagonClass (Finset.univ : Finset (Fin 2)) := by
  rintro ⟨f₀, f₁, hne, hb⟩
  let s₀ : ↥(Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ 0⟩
  let s₁ : ↥(Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ 1⟩
  have hmem : ∀ b : ↥(Finset.univ : Finset (Fin 2)) → Bool,
      ![if b s₀ then f₁ s₀ else f₀ s₀, if b s₁ then f₁ s₁ else f₀ s₁] ∈ hexagonPseudoCube := by
    intro b
    obtain ⟨h, hh, hEq⟩ := hb b
    have h0 : h 0 = if b s₀ then f₁ s₀ else f₀ s₀ := hEq s₀
    have h1 : h 1 = if b s₁ then f₁ s₁ else f₀ s₁ := hEq s₁
    rw [← h0, ← h1, ← eq_vec_two h]
    exact mem_hexagonClass_iff.mp hh
  exact not_rect_in_hexagonPseudoCube (f₀ s₀) (f₁ s₀) (f₀ s₁) (f₁ s₁) (hne s₀) (hne s₁)
    ⟨by simpa using hmem fun _ ↦ false, by simpa [s₀, s₁] using hmem fun s ↦ s.1 == 1,
     by simpa [s₀, s₁] using hmem fun s ↦ s.1 == 0, by simpa using hmem fun _ ↦ true⟩

private lemma natarajanShatters_hexagonClass_singleton_zero :
    NatarajanShatters hexagonClass ({0} : Finset (Fin 2)) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ h01, fun b ↦ ?_⟩
  let s₀ : ↥({0} : Finset (Fin 2)) := ⟨0, Finset.mem_singleton_self 0⟩
  cases hb : b s₀
  · refine ⟨![0, 0], mem_hexagonClass_iff.mpr (by decide), fun s ↦ ?_⟩
    obtain rfl : s = s₀ := Subtype.ext (Finset.mem_singleton.mp s.2)
    simp [s₀, hb]
  · refine ⟨![1, 0], mem_hexagonClass_iff.mpr (by decide), fun s ↦ ?_⟩
    obtain rfl : s = s₀ := Subtype.ext (Finset.mem_singleton.mp s.2)
    simp [s₀, hb]

/-- Exact Natarajan dimension $\mathrm{Ndim}(\mathrm{hexagonClass}) = 1$. -/
theorem natarajanDim_hexagonClass : natarajanDim hexagonClass = 1 := by
  refine le_antisymm ?_ ?_
  · refine natarajanDim_le_iff_hasNatarajanDimLe.mpr fun S hS ↦ ?_
    rw [Finset.eq_univ_of_card S (by simpa using hS)]
    exact not_natarajanShatters_hexagonClass_univ
  · simpa using le_natarajanDim_of_natarajanShatters natarajanShatters_hexagonClass_singleton_zero

/-- Strict separation $\mathrm{Ndim}(\mathrm{hexagonClass}) <
\mathrm{DSdim}(\mathrm{hexagonClass})$. -/
theorem natarajanDim_lt_dsDim_hexagonClass :
    natarajanDim hexagonClass < dsDim hexagonClass := by
  rw [natarajanDim_hexagonClass, dsDim_hexagonClass]; norm_num

/-- Explicit multiclass hypothesis class on $\mathrm{Fin}\,2 \to \mathrm{Fin}\,3$ witnessing
$\mathrm{Ndim}(\mathcal{H}) = 1 < 2 = \mathrm{DSdim}(\mathcal{H})$. -/
theorem exists_natarajanDim_lt_dsDim :
    ∃ ℋ : Set (Fin 2 → Fin 3),
      natarajanDim ℋ = 1 ∧ dsDim ℋ = 2 ∧ natarajanDim ℋ < dsDim ℋ :=
  ⟨hexagonClass, natarajanDim_hexagonClass, dsDim_hexagonClass,
    natarajanDim_lt_dsDim_hexagonClass⟩
end HexagonSeparation

end ProbabilityTheory
