module

public import PaperLib.ModelTheory.Simple.DividingForkingKim.SimpleTheories
public import PaperLib.SetTheory.Ordinal.Hessenberg

/-!
# Supersimple SU-Rank and Lascar Inequalities

Equivariant Kim–Pillay simple forking calculus on a carrier `M`, transfinite ordinal `SU`-rank,
non-forking preservation of `SU`-rank, the supersimple chain characterization, and the lower and
upper Lascar inequalities together with Hessenberg natural sum equality under independence, proved
under standard Lean axioms.

## Main definitions

* `PaperLib.ModelTheory.Simple.FixesPointwise`: pointwise stabilization of a set `C : Set M` by
  `g : G`.
* `PaperLib.ModelTheory.Simple.IsGroupInvariant`,
  `PaperLib.ModelTheory.Simple.HasSmallFiniteExtension`,
  `PaperLib.ModelTheory.Simple.IsAmalgamationBase`,
  `PaperLib.ModelTheory.Simple.ExistsSmallAmalgamationBase`,
  `PaperLib.ModelTheory.Simple.IsSimpleForkingSystem`: equivariant Kim–Pillay simple forking
  axioms.
* `PaperLib.ModelTheory.Simple.NoInfiniteForkingChain`,
  `PaperLib.ModelTheory.Simple.IsSupersimple`: chain condition for supersimplicity.
* `PaperLib.ModelTheory.Simple.SURankGe`, `PaperLib.ModelTheory.Simple.HasSURank`,
  `PaperLib.ModelTheory.Simple.suRank`: transfinite ordinal `SU`-rank lower bound, exact rank
  predicate, and ordinal rank value.

## Main results

* `PaperLib.ModelTheory.Simple.SURankGe.anti_base`,
  `PaperLib.ModelTheory.Simple.SURankGe.mono_rank`,
  `PaperLib.ModelTheory.Simple.SURankGe.mono_left`,
  `PaperLib.ModelTheory.Simple.SURankGe.congr_group`: monotonicity and `G`-invariance of
  `SU`-rank.
* `PaperLib.ModelTheory.Simple.exists_not_suRankGe_iff_noInfiniteForkingChain`,
  `PaperLib.ModelTheory.Simple.isSupersimple_iff_forall_exists_hasSURank`,
  `PaperLib.ModelTheory.Simple.IsSupersimple.hasFiniteLocalCharacter`: equivalence between
  supersimplicity and ordinal-valued `SU`-rank, and derived finite local character.
* `PaperLib.ModelTheory.Simple.IsSimpleForkingSystem.suRankGe_union_iff_of_ind`,
  `PaperLib.ModelTheory.Simple.IsSimpleForkingSystem.hasSURank_union_iff_of_ind`,
  `PaperLib.ModelTheory.Simple.suRank_nonforking_symmetryMonotonicity`: non-forking preservation,
  symmetry, monotonicity, and supersimple summary.
* `PaperLib.ModelTheory.Simple.lt_nadd_iff_exists_le`,
  `PaperLib.ModelTheory.Simple.IsSimpleForkingSystem.suRankGe_add_of_suRankGe`,
  `PaperLib.ModelTheory.Simple.le_nadd_of_suRankGe`,
  `PaperLib.ModelTheory.Simple.IsSimpleForkingSystem.suRankGe_nadd_of_ind`,
  `PaperLib.ModelTheory.Simple.lascarInequality_ordinalPlus_suRankSandwich`: Hessenberg
  predecessor lemma, lower and upper Lascar inequalities, and natural sum equality under
  independence.

## References

* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Cambridge University
  Press, Ch. 7–8, doi:10.1017/CBO9781139015417.
* B. Kim and A. Pillay, *Simple theories*, Annals of Pure and Applied Logic **88** (1997),
  no. 2–3, 149–164.
* D. Lascar, *Ranks and definability in superstable theories*, Israel Journal of Mathematics
  **23** (1976), 53–87.
* F. O. Wagner, *Simple Theories*, Mathematics and Its Applications **503**, Kluwer Academic
  Publishers, 2000.

## Tags

model theory, simple theories, SU-rank, Lascar inequality, Hessenberg natural sum
-/

public section

namespace PaperLib.ModelTheory.Simple

open FirstOrder FirstOrder.Independence Set Cardinal

/-! ### 1. Equivariant Kim–Pillay Simple Forking Calculus -/

section SimpleCalculusDefs

universe v w

variable {M : Type w}

/-- Pointwise stabilization of a subset `C : Set M` by an element `g : G`. -/
@[expose] def FixesPointwise {G : Type v} [SMul G M] (g : G) (C : Set M) : Prop :=
  ∀ c ∈ C, g • c = c

/-- Characterization of `FixesPointwise`. -/
@[grind =] theorem fixesPointwise_iff {G : Type v} [SMul G M] {g : G} {C : Set M} :
    FixesPointwise g C ↔ ∀ c ∈ C, g • c = c := Iff.rfl

/-- Applying a pointwise-fixing element returns any element of the fixed set. -/
theorem FixesPointwise.apply {G : Type v} [SMul G M] {g : G} {C : Set M}
    (hg : FixesPointwise g C) {c : M} (hc : c ∈ C) : g • c = c :=
  hg c hc

/-- Pointwise stabilization passes to subsets. -/
theorem FixesPointwise.mono {G : Type v} [SMul G M] {g : G} {C D : Set M}
    (hg : FixesPointwise g C) (hDC : D ⊆ C) : FixesPointwise g D :=
  fun c hc ↦ hg c (hDC hc)

/-- Every element fixes the empty set pointwise. -/
@[simp] theorem fixesPointwise_empty {G : Type v} [SMul G M] (g : G) :
    FixesPointwise g (∅ : Set M) :=
  fun _ hc ↦ hc.elim

/-- Pointwise stabilization of a singleton reduces to fixing its sole element. -/
@[simp] theorem fixesPointwise_singleton {G : Type v} [SMul G M] {g : G} {c : M} :
    FixesPointwise g ({c} : Set M) ↔ g • c = c :=
  ⟨fun hg ↦ hg c rfl, fun h _ hx ↦ hx ▸ h⟩

/-- An element fixes `C ∪ D` pointwise iff it fixes both `C` and `D` pointwise. -/
@[grind =] theorem fixesPointwise_union {G : Type v} [SMul G M] {g : G} {C D : Set M} :
    FixesPointwise g (C ∪ D) ↔ FixesPointwise g C ∧ FixesPointwise g D :=
  ⟨fun hg ↦ ⟨hg.mono subset_union_left, hg.mono subset_union_right⟩,
   fun ⟨hC, hD⟩ _ hc ↦ hc.elim (hC _) (hD _)⟩

/-- The identity element fixes every set pointwise. -/
theorem FixesPointwise.one {G : Type v} [Monoid G] [MulAction G M] (C : Set M) :
    FixesPointwise (1 : G) C :=
  fun c _ ↦ one_smul G c

/-- Pointwise stabilizers are closed under multiplication. -/
theorem FixesPointwise.mul {G : Type v} [Monoid G] [MulAction G M] {g h : G} {C : Set M}
    (hg : FixesPointwise g C) (hh : FixesPointwise h C) : FixesPointwise (g * h) C :=
  fun c hc ↦ by rw [mul_smul, hh c hc, hg c hc]

/-- Pointwise stabilizers are closed under inversion. -/
theorem FixesPointwise.inv {G : Type v} [Group G] [MulAction G M] {g : G} {C : Set M}
    (hg : FixesPointwise g C) : FixesPointwise g⁻¹ C :=
  fun c hc ↦ by
    have h := hg c hc
    conv_lhs => rw [← h]
    exact inv_smul_smul g c

/-- Conjugation transports pointwise stabilization from `C` to `(k • ·) '' C`. -/
theorem FixesPointwise.conj {G : Type v} [Group G] [MulAction G M] {g : G} {C : Set M}
    (hg : FixesPointwise g C) (k : G) :
    FixesPointwise (k * g * k⁻¹) ((k • ·) '' C) := by
  rintro _ ⟨c, hc, rfl⟩
  rw [mul_smul, mul_smul, inv_smul_smul, hg c hc]

/-- Pointwise stabilization of `C` fixes `C` setwise under `(g • ·) '' C`. -/
theorem FixesPointwise.image_eq {G : Type v} [SMul G M] {g : G} {C : Set M}
    (hg : FixesPointwise g C) : (g • ·) '' C = C := by
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa only [← hyx, hg y hy] using hy,
    fun hx ↦ ⟨x, hx, hg x hx⟩⟩

/-- Group-action invariance of a ternary independence relation `Ind` on `Set M`. -/
@[expose] def IsGroupInvariant (Ind : Set M → Set M → Set M → Prop) (G : Type v) [Group G]
    [MulAction G M] : Prop :=
  ∀ g : G, ∀ A B C : Set M, Ind ((g • ·) '' A) ((g • ·) '' B) ((g • ·) '' C) ↔ Ind A B C

/-- Equivalence unfolding `IsGroupInvariant`. -/
@[grind =] theorem isGroupInvariant_iff {Ind : Set M → Set M → Set M → Prop} {G : Type v}
    [Group G] [MulAction G M] : IsGroupInvariant Ind G ↔
      ∀ g : G, ∀ A B C : Set M, Ind ((g • ·) '' A) ((g • ·) '' B) ((g • ·) '' C) ↔ Ind A B C :=
  Iff.rfl

/-- Finite-character extension over `κ`-small bases for `(Ind, G)`. -/
@[expose] def HasSmallFiniteExtension (Ind : Set M → Set M → Set M → Prop) (G : Type v)
    [Group G] [MulAction G M] (κ : Cardinal.{w}) : Prop :=
  ∀ A₀ B C : Set M, A₀.Finite → #B < κ → #C < κ →
    ∃ g : G, FixesPointwise g C ∧ Ind ((g • ·) '' A₀) B C

/-- Equivalence unfolding `HasSmallFiniteExtension`. -/
@[grind =] theorem hasSmallFiniteExtension_iff {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}} :
    HasSmallFiniteExtension Ind G κ ↔ ∀ A₀ B C : Set M, A₀.Finite → #B < κ → #C < κ →
      ∃ g : G, FixesPointwise g C ∧ Ind ((g • ·) '' A₀) B C := Iff.rfl

/-- A set `A` is a `κ`-amalgamation base when 3-amalgamation holds over `A` for `κ`-small sets. -/
@[expose] def IsAmalgamationBase (Ind : Set M → Set M → Set M → Prop) (G : Type v) [Group G]
    [MulAction G M] (κ : Cardinal.{w}) (A : Set M) : Prop :=
  ∀ B C a₁ a₂ : Set M, #B < κ → #C < κ → #a₁ < κ → #a₂ < κ →
    Ind B C A → Ind a₁ B A → Ind a₂ C A → (∃ g : G, FixesPointwise g A ∧ (g • ·) '' a₁ = a₂) →
    ∃ (a_star : Set M) (g₁ g₂ : G), FixesPointwise g₁ (A ∪ B) ∧ FixesPointwise g₂ (A ∪ C) ∧
      (g₁ • ·) '' a₁ = a_star ∧ (g₂ • ·) '' a₂ = a_star ∧ Ind a_star (B ∪ C) A

/-- Equivalence unfolding `IsAmalgamationBase`. -/
@[grind =] theorem isAmalgamationBase_iff {Ind : Set M → Set M → Set M → Prop} {G : Type v}
    [Group G] [MulAction G M] {κ : Cardinal.{w}} {A : Set M} :
    IsAmalgamationBase Ind G κ A ↔ ∀ B C a₁ a₂ : Set M, #B < κ → #C < κ → #a₁ < κ → #a₂ < κ →
      Ind B C A → Ind a₁ B A → Ind a₂ C A → (∃ g : G, FixesPointwise g A ∧ (g • ·) '' a₁ = a₂) →
      ∃ (a_star : Set M) (g₁ g₂ : G), FixesPointwise g₁ (A ∪ B) ∧ FixesPointwise g₂ (A ∪ C) ∧
        (g₁ • ·) '' a₁ = a_star ∧ (g₂ • ·) '' a₂ = a_star ∧ Ind a_star (B ∪ C) A := Iff.rfl

/-- Every `κ`-small set extends to a `κ`-small amalgamation base. -/
@[expose] def ExistsSmallAmalgamationBase (Ind : Set M → Set M → Set M → Prop) (G : Type v)
    [Group G] [MulAction G M] (κ : Cardinal.{w}) : Prop :=
  ∀ B : Set M, #B < κ → ∃ A : Set M, B ⊆ A ∧ #A < κ ∧ IsAmalgamationBase Ind G κ A

/-- Definitional equality for `ExistsSmallAmalgamationBase`. -/
theorem existsSmallAmalgamationBase_def (Ind : Set M → Set M → Set M → Prop) (G : Type v)
    [Group G] [MulAction G M] (κ : Cardinal.{w}) : ExistsSmallAmalgamationBase Ind G κ =
      (∀ B : Set M, #B < κ → ∃ A : Set M, B ⊆ A ∧ #A < κ ∧ IsAmalgamationBase Ind G κ A) := rfl

/-- Equivalence unfolding `ExistsSmallAmalgamationBase`. -/
@[grind =] theorem existsSmallAmalgamationBase_iff {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}} :
    ExistsSmallAmalgamationBase Ind G κ ↔
      ∀ B : Set M, #B < κ → ∃ A : Set M, B ⊆ A ∧ #A < κ ∧ IsAmalgamationBase Ind G κ A := Iff.rfl

/-- Equivariant Kim–Pillay simple forking calculus on `(Ind, G, κ)`. -/
@[expose] def IsSimpleForkingSystem (Ind : Set M → Set M → Set M → Prop) (G : Type v) [Group G]
    [MulAction G M] (κ : Cardinal.{w}) : Prop :=
  Cardinal.aleph0 ≤ κ ∧ IsAbstractIndependence Ind ∧ IsNormal Ind ∧
    IsGroupInvariant Ind G ∧ HasSmallFiniteExtension Ind G κ ∧ ExistsSmallAmalgamationBase Ind G κ

/-- Definitional equality for `IsSimpleForkingSystem`. -/
theorem isSimpleForkingSystem_def (Ind : Set M → Set M → Set M → Prop) (G : Type v) [Group G]
    [MulAction G M] (κ : Cardinal.{w}) : IsSimpleForkingSystem Ind G κ =
      (Cardinal.aleph0 ≤ κ ∧ IsAbstractIndependence Ind ∧ IsNormal Ind ∧
        IsGroupInvariant Ind G ∧ HasSmallFiniteExtension Ind G κ ∧
        ExistsSmallAmalgamationBase Ind G κ) := rfl

/-- Absence of an infinite ascending chain of forking extensions of `A` starting at `B`. -/
@[expose] def NoInfiniteForkingChain (Ind : Set M → Set M → Set M → Prop) (A B : Set M) : Prop :=
  ¬ ∃ C : ℕ → Set M, C 0 = B ∧ ∀ n : ℕ, C n ⊆ C (n + 1) ∧ ¬ Ind A (C (n + 1)) (C n)

/-- Definitional equality for `NoInfiniteForkingChain`. -/
theorem noInfiniteForkingChain_def (Ind : Set M → Set M → Set M → Prop) (A B : Set M) :
    NoInfiniteForkingChain Ind A B =
      (¬ ∃ C : ℕ → Set M, C 0 = B ∧ ∀ n : ℕ, C n ⊆ C (n + 1) ∧ ¬ Ind A (C (n + 1)) (C n)) := rfl

/-- Equivalence unfolding `NoInfiniteForkingChain`. -/
@[grind =] theorem noInfiniteForkingChain_iff {Ind : Set M → Set M → Set M → Prop}
    {A B : Set M} : NoInfiniteForkingChain Ind A B ↔
      ¬ ∃ C : ℕ → Set M, C 0 = B ∧ ∀ n : ℕ, C n ⊆ C (n + 1) ∧ ¬ Ind A (C (n + 1)) (C n) := Iff.rfl

/-- Supersimplicity: no finite set admits an infinite forking chain over any base `B`. -/
@[expose] def IsSupersimple (Ind : Set M → Set M → Set M → Prop) : Prop :=
  ∀ A B : Set M, A.Finite → NoInfiniteForkingChain Ind A B

/-- Definitional equality for `IsSupersimple`. -/
theorem isSupersimple_def (Ind : Set M → Set M → Set M → Prop) :
    IsSupersimple Ind = (∀ A B : Set M, A.Finite → NoInfiniteForkingChain Ind A B) := rfl

/-- Equivalence unfolding `IsSupersimple`. -/
@[grind =] theorem isSupersimple_iff {Ind : Set M → Set M → Set M → Prop} :
    IsSupersimple Ind ↔ ∀ A B : Set M, A.Finite → NoInfiniteForkingChain Ind A B := Iff.rfl

/-- Extracting `Cardinal.aleph0 ≤ κ` from `IsSimpleForkingSystem`. -/
theorem IsSimpleForkingSystem.aleph0_le {Ind : Set M → Set M → Set M → Prop} {G : Type v}
    [Group G] [MulAction G M] {κ : Cardinal.{w}} (h : IsSimpleForkingSystem Ind G κ) :
    Cardinal.aleph0 ≤ κ := h.1

/-- Extracting `IsAbstractIndependence Ind` from `IsSimpleForkingSystem`. -/
theorem IsSimpleForkingSystem.isAbstractIndependence {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}}
    (h : IsSimpleForkingSystem Ind G κ) : IsAbstractIndependence Ind := h.2.1

/-- Extracting `IsNormal Ind` from `IsSimpleForkingSystem`. -/
theorem IsSimpleForkingSystem.isNormal {Ind : Set M → Set M → Set M → Prop} {G : Type v} [Group G]
    [MulAction G M] {κ : Cardinal.{w}} (h : IsSimpleForkingSystem Ind G κ) : IsNormal Ind :=
  h.2.2.1

/-- Extracting `IsGroupInvariant Ind G` from `IsSimpleForkingSystem`. -/
theorem IsSimpleForkingSystem.isGroupInvariant {Ind : Set M → Set M → Set M → Prop} {G : Type v}
    [Group G] [MulAction G M] {κ : Cardinal.{w}} (h : IsSimpleForkingSystem Ind G κ) :
    IsGroupInvariant Ind G := h.2.2.2.1

/-- Extracting `HasSmallFiniteExtension Ind G κ` from `IsSimpleForkingSystem`. -/
theorem IsSimpleForkingSystem.hasSmallFiniteExtension {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}}
    (h : IsSimpleForkingSystem Ind G κ) : HasSmallFiniteExtension Ind G κ := h.2.2.2.2.1

/-- Extracting `ExistsSmallAmalgamationBase Ind G κ` from `IsSimpleForkingSystem`. -/
theorem IsSimpleForkingSystem.existsSmallAmalgamationBase {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}}
    (h : IsSimpleForkingSystem Ind G κ) : ExistsSmallAmalgamationBase Ind G κ := h.2.2.2.2.2

/-- Symmetry equivalence `Ind A C B ↔ Ind C A B` for a simple forking system. -/
theorem IsSimpleForkingSystem.ind_comm {Ind : Set M → Set M → Set M → Prop} {G : Type v} [Group G]
    [MulAction G M] {κ : Cardinal.{w}} (h : IsSimpleForkingSystem Ind G κ) {A B C : Set M} :
    Ind A C B ↔ Ind C A B := h.isAbstractIndependence.comm

private theorem inv_smul_image_smul {G : Type v} [Group G] [MulAction G M]
    (g : G) (S : Set M) : (g⁻¹ • ·) '' ((g • ·) '' S) = S := by
  ext x
  simp [mem_image, inv_smul_smul]

private theorem mk_union_lt_of_aleph0_le {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ)
    {A B : Set M} (hA : #A < κ) (hB : #B < κ) : #(A ∪ B : Set M) < κ :=
  (Cardinal.mk_union_le A B).trans_lt (Cardinal.add_lt_of_lt hκ hA hB)

private theorem find_finite_forking_subset {Ind : Set M → Set M → Set M → Prop}
    (hind : IsAbstractIndependence Ind) {a C B : Set M} (hfork : ¬ Ind a C B) :
    ∃ C₀, C₀ ⊆ C ∧ C₀.Finite ∧ ¬ Ind a C₀ B := by
  by_contra hok
  apply hfork
  exact hind.of_finite fun a₀ ha₀ _ C₀ hC₀ hC₀f ↦ by
    by_contra hno
    exact hok ⟨C₀, hC₀, hC₀f, fun haC ↦ hno (hind.left_mono haC ha₀)⟩

end SimpleCalculusDefs

/-! ### 2. Transfinite Ordinal SU-Rank and Supersimple Characterization -/

section SURankTheory

universe v w

variable {M : Type w}

/-- Transfinite `SU`-rank lower bound `SU(A / B) ≥ γ` defined by ordinal transfinite recursion. -/
@[expose] def SURankGe (Ind : Set M → Set M → Set M → Prop) (A B : Set M)
    (γ : Ordinal.{w}) : Prop :=
  (@Ordinal.limitRecOn (fun _ ↦ Set M → Prop) γ
    (fun _ ↦ True)
    (fun _ prev B' ↦ ∃ C : Set M, B' ⊆ C ∧ ¬ Ind A C B' ∧ prev C)
    (fun l _ prev B' ↦ ∀ β (h : β < l), prev β h B')) B

/-- Zero ordinal clause: `SURankGe Ind A B 0` always holds. -/
@[simp, grind =] theorem suRankGe_zero (Ind : Set M → Set M → Set M → Prop) (A B : Set M) :
    SURankGe Ind A B 0 ↔ True := by simp only [SURankGe, Ordinal.limitRecOn_zero]

/-- Successor ordinal clause for `SURankGe`: existence of a forking extension of rank `≥ γ`. -/
theorem suRankGe_add_one (Ind : Set M → Set M → Set M → Prop) (A B : Set M)
    (γ : Ordinal.{w}) : SURankGe Ind A B (γ + 1) ↔
      ∃ C : Set M, B ⊆ C ∧ ¬ Ind A C B ∧ SURankGe Ind A C γ := by
  simp only [SURankGe, Ordinal.limitRecOn_add_one]

/-- Limit ordinal clause for `SURankGe`. -/
theorem suRankGe_limit {Ind : Set M → Set M → Set M → Prop} {A B : Set M} {l : Ordinal.{w}}
    (hl : Order.IsSuccLimit l) : SURankGe Ind A B l ↔ ∀ β < l, SURankGe Ind A B β := by
  simp only [SURankGe, Ordinal.limitRecOn_limit _ _ _ _ hl]

/-- Base anti-monotonicity of `SURankGe`: shrinking the base can only increase `SU`-rank. -/
theorem SURankGe.anti_base {Ind : Set M → Set M → Set M → Prop} (hbm : IsBaseMonotone Ind)
    {A B₁ B₂ : Set M} (hB : B₁ ⊆ B₂) {γ : Ordinal.{w}} (h : SURankGe Ind A B₂ γ) :
    SURankGe Ind A B₁ γ := by
  induction γ using Ordinal.limitRecOn generalizing B₁ B₂ with
  | zero => exact (suRankGe_zero Ind A _).mpr trivial
  | add_one o _ =>
    rcases (suRankGe_add_one Ind A B₂ o).mp h with ⟨C, hB₂C, hfork, hC⟩
    exact (suRankGe_add_one Ind A B₁ o).mpr
      ⟨C, hB.trans hB₂C, fun hInd ↦ hfork (hbm hInd hB (hB₂C.trans subset_union_left)), hC⟩
  | limit l hl ih =>
    rw [suRankGe_limit hl] at h ⊢
    exact fun β hβ ↦ ih β hβ hB (h β hβ)

/-- Downward rank monotonicity of `SURankGe`. -/
theorem SURankGe.mono_rank {Ind : Set M → Set M → Set M → Prop} (hbm : IsBaseMonotone Ind)
    {A B : Set M} {γ₁ γ₂ : Ordinal.{w}} (hle : γ₁ ≤ γ₂) (h : SURankGe Ind A B γ₂) :
    SURankGe Ind A B γ₁ := by
  induction γ₂ using Ordinal.limitRecOn generalizing γ₁ B with
  | zero =>
    rw [nonpos_iff_eq_zero.mp hle]
    exact (suRankGe_zero Ind A B).mpr trivial
  | add_one o ih =>
    rcases lt_or_eq_of_le hle with hlt | rfl
    · rcases (suRankGe_add_one Ind A B o).mp h with ⟨C, hBC, _, hC⟩
      exact ih (Order.lt_add_one_iff.mp hlt) (hC.anti_base hbm hBC)
    · exact h
  | limit l hl _ =>
    rcases lt_or_eq_of_le hle with hlt | rfl
    · exact (suRankGe_limit hl).mp h γ₁ hlt
    · exact h

/-- Left subset monotonicity: `A₁ ⊆ A₂ → SURankGe Ind A₁ B γ → SURankGe Ind A₂ B γ`. -/
theorem SURankGe.mono_left {Ind : Set M → Set M → Set M → Prop} (hind : IsAbstractIndependence Ind)
    {A₁ A₂ B : Set M} (hA : A₁ ⊆ A₂) {γ : Ordinal.{w}} (h : SURankGe Ind A₁ B γ) :
    SURankGe Ind A₂ B γ := by
  induction γ using Ordinal.limitRecOn generalizing B with
  | zero => exact (suRankGe_zero Ind A₂ B).mpr trivial
  | add_one o ih =>
    rcases (suRankGe_add_one Ind A₁ B o).mp h with ⟨C, hBC, hfork, hC⟩
    exact (suRankGe_add_one Ind A₂ B o).mpr
      ⟨C, hBC, fun hInd ↦ hfork (hind.left_mono hInd hA), ih hC⟩
  | limit l hl ih =>
    rw [suRankGe_limit hl] at h ⊢
    exact fun β hβ ↦ ih β hβ (h β hβ)

/-- Group invariance of `SURankGe`. -/
theorem SURankGe.congr_group {Ind : Set M → Set M → Set M → Prop} {G : Type v} [Group G]
    [MulAction G M] (hinv : IsGroupInvariant Ind G) (g : G) {A B : Set M} {γ : Ordinal.{w}} :
    SURankGe Ind ((g • ·) '' A) ((g • ·) '' B) γ ↔ SURankGe Ind A B γ := by
  have dir : ∀ (γ₀ : Ordinal.{w}) (k : G) (A₀ B₀ : Set M),
      SURankGe Ind A₀ B₀ γ₀ → SURankGe Ind ((k • ·) '' A₀) ((k • ·) '' B₀) γ₀ := by
    intro γ₀
    induction γ₀ using Ordinal.limitRecOn with
    | zero => intro _ _ _ _; exact (suRankGe_zero Ind _ _).mpr trivial
    | add_one o ih =>
      intro k A₀ B₀ h
      rcases (suRankGe_add_one Ind A₀ B₀ o).mp h with ⟨C, hBC, hfork, hC⟩
      exact (suRankGe_add_one Ind _ _ o).mpr ⟨(k • ·) '' C, image_mono hBC,
        fun hInd ↦ hfork ((hinv k A₀ C B₀).mp hInd), ih k A₀ C hC⟩
    | limit l hl ih =>
      intro k A₀ B₀ h
      rw [suRankGe_limit hl] at h ⊢
      exact fun β hβ ↦ ih β hβ k A₀ B₀ (h β hβ)
  refine ⟨fun h ↦ ?_, dir γ g A B⟩
  have h' := dir γ g⁻¹ ((g • ·) '' A) ((g • ·) '' B) h
  rwa [inv_smul_image_smul g A, inv_smul_image_smul g B] at h'

/-- Equivalent characterization of `SURankGe` via strict successor bounds `δ < γ`. -/
theorem suRankGe_iff_forall_lt_add_one {Ind : Set M → Set M → Set M → Prop}
    (hbm : IsBaseMonotone Ind) {A B : Set M} {γ : Ordinal.{w}} :
    SURankGe Ind A B γ ↔ ∀ δ < γ, SURankGe Ind A B (δ + 1) := by
  refine ⟨fun h δ hδ ↦ h.mono_rank hbm (Order.add_one_le_iff.mpr hδ), fun h ↦ ?_⟩
  induction γ using Ordinal.limitRecOn with
  | zero => exact (suRankGe_zero Ind A B).mpr trivial
  | add_one o _ => exact h o (Order.lt_succ o)
  | limit l hl _ =>
    rw [suRankGe_limit hl]
    exact fun β hβ ↦ (h β hβ).mono_rank hbm (Order.le_succ β)

/-- Exact `SU`-rank predicate: `SURankGe Ind A B γ ∧ ¬ SURankGe Ind A B (γ + 1)`. -/
@[expose] def HasSURank (Ind : Set M → Set M → Set M → Prop) (A B : Set M) (γ : Ordinal.{w}) :
    Prop := SURankGe Ind A B γ ∧ ¬ SURankGe Ind A B (γ + 1)

/-- Definitional equality for `HasSURank`. -/
theorem hasSURank_def (Ind : Set M → Set M → Set M → Prop) (A B : Set M) (γ : Ordinal.{w}) :
    HasSURank Ind A B γ = (SURankGe Ind A B γ ∧ ¬ SURankGe Ind A B (γ + 1)) := rfl

/-- Unfolding equivalence for `HasSURank`. -/
@[grind =] theorem hasSURank_iff {Ind : Set M → Set M → Set M → Prop} {A B : Set M}
    {γ : Ordinal.{w}} : HasSURank Ind A B γ ↔ SURankGe Ind A B γ ∧ ¬ SURankGe Ind A B (γ + 1) :=
  Iff.rfl

/-- Lower-bound projection of `HasSURank`. -/
theorem HasSURank.suRankGe {Ind : Set M → Set M → Set M → Prop} {A B : Set M} {γ : Ordinal.{w}}
    (h : HasSURank Ind A B γ) : SURankGe Ind A B γ := h.1

/-- Strict upper-bound projection of `HasSURank`. -/
theorem HasSURank.not_suRankGe_succ {Ind : Set M → Set M → Set M → Prop} {A B : Set M}
    {γ : Ordinal.{w}} (h : HasSURank Ind A B γ) : ¬ SURankGe Ind A B (γ + 1) := h.2

/-- `SU`-rank ordinal value `sSup { δ + 1 | SURankGe Ind A B (δ + 1) }`. -/
@[expose] noncomputable def suRank (Ind : Set M → Set M → Set M → Prop) (A B : Set M) :
    Ordinal.{w} :=
  sSup ((· + 1) '' { δ : Ordinal.{w} | SURankGe Ind A B (δ + 1) })

/-- Definitional equality for `suRank`. -/
theorem suRank_def (Ind : Set M → Set M → Set M → Prop) (A B : Set M) :
    suRank Ind A B = sSup ((· + 1) '' { δ : Ordinal.{w} | SURankGe Ind A B (δ + 1) }) := rfl

/-- Whenever `HasSURank Ind A B γ` holds, `suRank Ind A B = γ`. -/
theorem HasSURank.suRank_eq {Ind : Set M → Set M → Set M → Prop} (hbm : IsBaseMonotone Ind)
    {A B : Set M} {γ : Ordinal.{w}} (h : HasSURank Ind A B γ) : suRank Ind A B = γ := by
  let S : Set Ordinal.{w} := (· + 1) '' { δ : Ordinal.{w} | SURankGe Ind A B (δ + 1) }
  have hle : sSup S ≤ γ := csSup_le' fun _ ⟨δ, hδ, hEq⟩ ↦ by
    subst hEq
    by_contra hgt
    rw [not_le] at hgt
    exact h.2 (hδ.mono_rank hbm (Order.add_one_le_iff.mpr hgt))
  have hge : γ ≤ sSup S := by
    induction γ using Ordinal.limitRecOn with
    | zero => exact bot_le
    | add_one o _ =>
      exact le_csSup ⟨o + 1, fun _ ⟨δ, hδ, hEq⟩ ↦ by
        subst hEq
        by_contra hgt
        rw [not_le] at hgt
        exact h.2 (hδ.mono_rank hbm (Order.add_one_le_iff.mpr hgt))⟩ ⟨o, h.1, rfl⟩
    | limit l hl _ =>
      refine not_lt.mp fun hlt ↦ ?_
      have hbdd : BddAbove S := ⟨l, fun _ ⟨δ, hδ, hEq⟩ ↦ by
        subst hEq
        by_contra hgt
        rw [not_le] at hgt
        exact h.2 (hδ.mono_rank hbm (Order.add_one_le_iff.mpr hgt))⟩
      exact (Order.lt_succ (sSup S)).not_ge
        (le_csSup hbdd ⟨sSup S, h.1.mono_rank hbm (hl.add_one_lt hlt).le, rfl⟩)
  exact le_antisymm hle hge

/-- Uniqueness of exact `SU`-rank. -/
theorem HasSURank.unique {Ind : Set M → Set M → Set M → Prop} (hbm : IsBaseMonotone Ind)
    {A B : Set M} {γ₁ γ₂ : Ordinal.{w}} (h₁ : HasSURank Ind A B γ₁)
    (h₂ : HasSURank Ind A B γ₂) : γ₁ = γ₂ :=
  (h₁.suRank_eq hbm).symm.trans (h₂.suRank_eq hbm)

/-- Group invariance of `HasSURank`. -/
theorem HasSURank.congr_group {Ind : Set M → Set M → Set M → Prop} {G : Type v} [Group G]
    [MulAction G M] (hinv : IsGroupInvariant Ind G) (g : G) {A B : Set M} {γ : Ordinal.{w}} :
    HasSURank Ind ((g • ·) '' A) ((g • ·) '' B) γ ↔ HasSURank Ind A B γ := by
  simp only [hasSURank_iff, SURankGe.congr_group hinv g]

/-- Existence of exact `SU`-rank from any ordinal upper bound `¬ SURankGe Ind A B γ`. -/
theorem exists_hasSURank_of_exists_not_suRankGe {Ind : Set M → Set M → Set M → Prop}
    (hbm : IsBaseMonotone Ind) {A B : Set M} (h : ∃ γ : Ordinal.{w}, ¬ SURankGe Ind A B γ) :
    ∃ γ : Ordinal.{w}, HasSURank Ind A B γ := by
  classical
  have hne : { δ : Ordinal.{w} | ¬ SURankGe Ind A B (δ + 1) }.Nonempty :=
    let ⟨γ, hγ⟩ := h
    ⟨γ, fun hsucc ↦ hγ (hsucc.mono_rank hbm (Order.le_succ γ))⟩
  let γ₀ := sInf { δ : Ordinal.{w} | ¬ SURankGe Ind A B (δ + 1) }
  refine ⟨γ₀, (suRankGe_iff_forall_lt_add_one hbm).mpr fun δ hδ ↦ ?_, csInf_mem hne⟩
  by_contra hnot
  exact (not_le_of_gt hδ) (csInf_le (OrderBot.bddBelow _) hnot)

/-- `HasSURank Ind A B (suRank Ind A B)` whenever `SURankGe` is bounded above. -/
theorem hasSURank_suRank_of_exists_not_suRankGe {Ind : Set M → Set M → Set M → Prop}
    (hbm : IsBaseMonotone Ind) {A B : Set M} (h : ∃ γ : Ordinal.{w}, ¬ SURankGe Ind A B γ) :
    HasSURank Ind A B (suRank Ind A B) := by
  obtain ⟨γ, hγ⟩ := exists_hasSURank_of_exists_not_suRankGe hbm h
  rwa [hγ.suRank_eq hbm]

/-- Base anti-monotonicity of `suRank` when `A` has bounded rank over `B₁`. -/
theorem suRank_anti_base {Ind : Set M → Set M → Set M → Prop} (hbm : IsBaseMonotone Ind)
    {A B₁ B₂ : Set M} (hB : B₁ ⊆ B₂) (hbdd : ∃ γ : Ordinal.{w}, ¬ SURankGe Ind A B₁ γ) :
    suRank Ind A B₂ ≤ suRank Ind A B₁ := by
  obtain ⟨γ₁, h₁⟩ := exists_hasSURank_of_exists_not_suRankGe hbm hbdd
  obtain ⟨γ₂, h₂⟩ := exists_hasSURank_of_exists_not_suRankGe hbm
    ⟨γ₁ + 1, fun h ↦ h₁.2 (h.anti_base hbm hB)⟩
  rw [h₁.suRank_eq hbm, h₂.suRank_eq hbm]
  by_contra hlt
  rw [not_le] at hlt
  exact h₁.2 ((h₂.1.anti_base hbm hB).mono_rank hbm (Order.add_one_le_iff.mpr hlt))

/-- Subset monotonicity of `suRank` in the first argument when `A₂` has bounded rank over `B`. -/
theorem suRank_mono_left {Ind : Set M → Set M → Set M → Prop} (hind : IsAbstractIndependence Ind)
    {A₁ A₂ B : Set M} (hA : A₁ ⊆ A₂) (hbdd : ∃ γ : Ordinal.{w}, ¬ SURankGe Ind A₂ B γ) :
    suRank Ind A₁ B ≤ suRank Ind A₂ B := by
  obtain ⟨γ₂, h₂⟩ := exists_hasSURank_of_exists_not_suRankGe hind.isBaseMonotone hbdd
  obtain ⟨γ₁, h₁⟩ := exists_hasSURank_of_exists_not_suRankGe hind.isBaseMonotone
    ⟨γ₂ + 1, fun h ↦ h₂.2 (h.mono_left hind hA)⟩
  rw [h₁.suRank_eq hind.isBaseMonotone, h₂.suRank_eq hind.isBaseMonotone]
  by_contra hlt
  rw [not_le] at hlt
  exact h₂.2 ((h₁.1.mono_left hind hA).mono_rank hind.isBaseMonotone (Order.add_one_le_iff.mpr hlt))

private theorem suRankGe_of_forkingChain {Ind : Set M → Set M → Set M → Prop} {A : Set M}
    (C : ℕ → Set M) (hchain : ∀ n : ℕ, C n ⊆ C (n + 1) ∧ ¬ Ind A (C (n + 1)) (C n))
    (γ : Ordinal.{w}) : ∀ n : ℕ, SURankGe Ind A (C n) γ := by
  induction γ using Ordinal.limitRecOn with
  | zero => intro n; exact (suRankGe_zero Ind A _).mpr trivial
  | add_one o ih =>
    intro n
    exact (suRankGe_add_one Ind A (C n) o).mpr ⟨_, (hchain n).1, (hchain n).2, ih (n + 1)⟩
  | limit l hl ih =>
    intro n
    rw [suRankGe_limit hl]
    exact fun β hβ ↦ ih β hβ n

/-- Exact equivalence between bounded `SU`-rank and absence of infinite forking chains. -/
theorem exists_not_suRankGe_iff_noInfiniteForkingChain {Ind : Set M → Set M → Set M → Prop}
    (hbm : IsBaseMonotone Ind) {A B : Set M} :
    (∃ γ : Ordinal.{w}, ¬ SURankGe Ind A B γ) ↔ NoInfiniteForkingChain Ind A B := by
  -- Step 1: an infinite forking chain witnesses unbounded `SU`-rank at every ordinal.
  refine ⟨fun ⟨γ, hγ⟩ ⟨C, hC0, hchain⟩ ↦ hγ (hC0 ▸ suRankGe_of_forkingChain C hchain γ 0),
    fun hno ↦ ?_⟩
  -- Step 2: take a supremum `Ω` over all bounded-rank bases and extract a forking chain.
  by_contra hall
  push Not at hall
  let rankOf : { C : Set M // ∃ γ : Ordinal.{w}, ¬ SURankGe Ind A C γ } → Ordinal.{w} :=
    fun C ↦ Classical.choose C.2
  let Ω : Ordinal.{w} := ⨆ C, rankOf C + 1
  have hΩ : ∀ C : Set M, SURankGe Ind A C Ω → ∀ γ : Ordinal.{w}, SURankGe Ind A C γ := by
    intro C hCΩ
    by_contra hnot
    push Not at hnot
    exact Classical.choose_spec hnot (hCΩ.mono_rank hbm (Ordinal.lt_iSup_add_one rankOf ⟨C,
      hnot⟩).le)
  have hstep : ∀ C : Set M, (∀ γ : Ordinal.{w}, SURankGe Ind A C γ) →
      ∃ D : Set M, C ⊆ D ∧ ¬ Ind A D C ∧ ∀ γ : Ordinal.{w}, SURankGe Ind A D γ := by
    intro C hC
    rcases (suRankGe_add_one Ind A C Ω).mp (hC (Ω + 1)) with ⟨D, hCD, hfork, hD⟩
    exact ⟨D, hCD, hfork, hΩ D hD⟩
  let seq : ℕ → { C : Set M // ∀ γ : Ordinal.{w}, SURankGe Ind A C γ } :=
    Nat.rec ⟨B, hall⟩ fun _ x ↦
      ⟨Classical.choose (hstep x.1 x.2), (Classical.choose_spec (hstep x.1 x.2)).2.2⟩
  exact hno ⟨fun n ↦ (seq n).1, rfl, fun n ↦
    ⟨(Classical.choose_spec (hstep (seq n).1 (seq n).2)).1,
     (Classical.choose_spec (hstep (seq n).1 (seq n).2)).2.1⟩⟩

/-- Supersimplicity holds iff every finite set has exact ordinal `SU`-rank over every base. -/
theorem isSupersimple_iff_forall_exists_hasSURank {Ind : Set M → Set M → Set M → Prop}
    (hbm : IsBaseMonotone Ind) :
    IsSupersimple Ind ↔ ∀ A B : Set M, A.Finite → ∃ γ : Ordinal.{w}, HasSURank Ind A B γ :=
  ⟨fun hsup A B hA ↦ exists_hasSURank_of_exists_not_suRankGe hbm
      ((exists_not_suRankGe_iff_noInfiniteForkingChain hbm).mpr (hsup A B hA)),
   fun h A B hA ↦ let ⟨γ, hγ⟩ := h A B hA
      (exists_not_suRankGe_iff_noInfiniteForkingChain hbm).mp ⟨γ + 1, hγ.2⟩⟩

/-- Every supersimple abstract independence relation satisfies finite local character. -/
theorem IsSupersimple.hasFiniteLocalCharacter {Ind : Set M → Set M → Set M → Prop}
    (hind : IsAbstractIndependence Ind) (hsup : IsSupersimple Ind) :
    PaperLib.ModelTheory.TypesNIPSimple.HasFiniteLocalCharacter Ind := by
  rw [PaperLib.ModelTheory.TypesNIPSimple.hasFiniteLocalCharacter_iff]
  intro A B hA
  by_contra hnot
  push Not at hnot
  have hstep : ∀ B₀ : Set M, B₀ ⊆ B → B₀.Finite →
      ∃ B₁ : Set M, B₁ ⊆ B ∧ B₁.Finite ∧ B₀ ⊆ B₁ ∧ ¬ Ind A B₁ B₀ := by
    intro B₀ hsub hfin
    obtain ⟨D₀, hD₀, hD₀f, hno⟩ := find_finite_forking_subset hind (hnot B₀ hsub hfin)
    exact ⟨B₀ ∪ D₀, union_subset hsub hD₀, hfin.union hD₀f, subset_union_left,
      fun hInd ↦ hno (hind.right_mono hInd subset_union_right)⟩
  let seq : ℕ → { B₀ : Set M // B₀ ⊆ B ∧ B₀.Finite } :=
    Nat.rec ⟨∅, empty_subset B, finite_empty⟩ fun _ x ↦
      let h := hstep x.1 x.2.1 x.2.2
      ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  exact hsup A ∅ hA ⟨fun n ↦ (seq n).1, rfl, fun n ↦
    ⟨(Classical.choose_spec (hstep (seq n).1 (seq n).2.1 (seq n).2.2)).2.2.1,
     (Classical.choose_spec (hstep (seq n).1 (seq n).2.1 (seq n).2.2)).2.2.2⟩⟩

private theorem exists_ind_forking_extension {Ind : Set M → Set M → Set M → Prop} {G : Type v}
    [Group G] [MulAction G M] {κ : Cardinal.{w}} (hsys : IsSimpleForkingSystem Ind G κ)
    {x y z : Set M} (hx : #x < κ) (hy : #y < κ) (hz : #z < κ) {θ : Ordinal.{w}}
    (hstep : SURankGe Ind x z (θ + 1)) :
    ∃ D' : Set M, #D' < κ ∧ ¬ Ind x D' z ∧ SURankGe Ind x (z ∪ D') θ ∧ Ind D' y (x ∪ z) := by
  have hind := hsys.isAbstractIndependence
  rcases (suRankGe_add_one Ind x z θ).mp hstep with ⟨D, hzD, hfork, hD⟩
  obtain ⟨D₀, hD₀sub, hD₀fin, hD₀fork⟩ := find_finite_forking_subset hind hfork
  have hD₀_rank : SURankGe Ind x (z ∪ D₀) θ :=
    hD.anti_base hind.isBaseMonotone (union_subset hzD hD₀sub)
  have hxz : #(x ∪ z : Set M) < κ := mk_union_lt_of_aleph0_le hsys.aleph0_le hx hz
  obtain ⟨g, hgfix, hgInd⟩ := hsys.hasSmallFiniteExtension D₀ y (x ∪ z) hD₀fin hy hxz
  let D' : Set M := (g • ·) '' D₀
  have hgx : (g • ·) '' x = x := (hgfix.mono subset_union_left).image_eq
  have hgz : (g • ·) '' z = z := (hgfix.mono subset_union_right).image_eq
  refine ⟨D', (Cardinal.lt_aleph0_iff_finite.mpr (hD₀fin.image _)).trans_le hsys.aleph0_le,
    fun hInd' ↦ hD₀fork ((hsys.isGroupInvariant g x D₀ z).mp (by rwa [hgx, hgz])), ?_, hgInd⟩
  have hcongr := (SURankGe.congr_group hsys.isGroupInvariant g (A := x) (B := z ∪ D₀)
    (γ := θ)).mpr hD₀_rank
  rwa [hgx, image_union, hgz] at hcongr

/-- Non-forking preservation of `SURankGe`: under `IsSimpleForkingSystem`, if `Ind A C B` on
`κ`-small sets `A, B, C`, then `SURankGe Ind A (B ∪ C) γ ↔ SURankGe Ind A B γ`. -/
theorem IsSimpleForkingSystem.suRankGe_union_iff_of_ind {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}}
    (hsys : IsSimpleForkingSystem Ind G κ) {A B C : Set M}
    (hA : #A < κ) (hB : #B < κ) (hC : #C < κ) (hInd : Ind A C B) {γ : Ordinal.{w}} :
    SURankGe Ind A (B ∪ C) γ ↔ SURankGe Ind A B γ := by
  have hind := hsys.isAbstractIndependence
  have hnorm := hsys.isNormal
  -- Step 1: forward direction follows from base anti-monotonicity.
  refine ⟨fun h ↦ h.anti_base hind.isBaseMonotone subset_union_left, ?_⟩
  -- Step 2: reverse direction proceeds by transfinite induction on `γ`.
  induction γ using Ordinal.limitRecOn generalizing A B C with
  | zero => exact fun _ ↦ (suRankGe_zero Ind _ _).mpr trivial
  | add_one o ih =>
    intro hrank
    obtain ⟨D₀', hD₀'lt, hD₀'fork, hD₀'rank, hgInd⟩ :=
      exists_ind_forking_extension hsys hA hC hB hrank
    have hC_trans : Ind C (D₀' ∪ (A ∪ B)) B :=
      hind.right_trans_union_of_isNormal hnorm subset_union_right (hnorm (hind.symm hInd))
        (hind.symm hgInd)
    have hInd_new : Ind A C (B ∪ D₀') := hind.left_mono
      (hind.base_mono_left (hind.symm hC_trans) subset_union_left (by grind))
      (subset_union_left.trans subset_union_right)
    have hih := ih hA (mk_union_lt_of_aleph0_le hsys.aleph0_le hB hD₀'lt) hC hInd_new hD₀'rank
    refine (suRankGe_add_one Ind A (B ∪ C) o).mpr ⟨(B ∪ C) ∪ D₀', subset_union_left,
      fun hIndBC ↦ ?_, by rwa [show (B ∪ C) ∪ D₀' = (B ∪ D₀') ∪ C by grind]⟩
    have hAll := hind.right_trans_of_isNormal hnorm subset_union_left
      (hind.right_mono (hnorm hInd) (by grind)) hIndBC
    exact hD₀'fork (hind.right_mono hAll subset_union_right)
  | limit l hl ih =>
    intro hrank
    rw [suRankGe_limit hl] at hrank ⊢
    exact fun β hβ ↦ ih β hβ hA hB hC hInd (hrank β hβ)

/-- Non-forking preservation of exact `HasSURank` under `IsSimpleForkingSystem`. -/
theorem IsSimpleForkingSystem.hasSURank_union_iff_of_ind {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}}
    (hsys : IsSimpleForkingSystem Ind G κ) {A B C : Set M}
    (hA : #A < κ) (hB : #B < κ) (hC : #C < κ) (hInd : Ind A C B) {γ : Ordinal.{w}} :
    HasSURank Ind A (B ∪ C) γ ↔ HasSURank Ind A B γ := by
  simp only [hasSURank_iff, hsys.suRankGe_union_iff_of_ind hA hB hC hInd]

/-- Non-forking preservation of `suRank` under `IsSimpleForkingSystem`. -/
theorem IsSimpleForkingSystem.suRank_union_eq_of_ind {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}}
    (hsys : IsSimpleForkingSystem Ind G κ) {A B C : Set M}
    (hA : #A < κ) (hB : #B < κ) (hC : #C < κ) (hInd : Ind A C B) :
    suRank Ind A (B ∪ C) = suRank Ind A B := by
  simp only [suRank_def, hsys.suRankGe_union_iff_of_ind hA hB hC hInd]

/-- **Non-Forking Preservation, Symmetry, Monotonicity, and Supersimple Characterization**. -/
theorem suRank_nonforking_symmetryMonotonicity {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}}
    (hsys : IsSimpleForkingSystem Ind G κ) :
    (∀ (g : G) (A B : Set M) (γ : Ordinal.{w}),
      (SURankGe Ind ((g • ·) '' A) ((g • ·) '' B) γ ↔ SURankGe Ind A B γ) ∧
      (HasSURank Ind ((g • ·) '' A) ((g • ·) '' B) γ ↔ HasSURank Ind A B γ)) ∧
    (∀ (A B₁ B₂ : Set M) (γ : Ordinal.{w}),
      B₁ ⊆ B₂ → SURankGe Ind A B₂ γ → SURankGe Ind A B₁ γ) ∧
    (∀ (A₁ A₂ B : Set M) (γ : Ordinal.{w}),
      A₁ ⊆ A₂ → SURankGe Ind A₁ B γ → SURankGe Ind A₂ B γ) ∧
    (∀ (A B C : Set M) (γ : Ordinal.{w}),
      #A < κ → #B < κ → #C < κ → Ind A C B →
      (SURankGe Ind A (B ∪ C) γ ↔ SURankGe Ind A B γ) ∧
      (HasSURank Ind A (B ∪ C) γ ↔ HasSURank Ind A B γ) ∧
      (Ind A C B ↔ Ind C A B)) ∧
    (IsSupersimple Ind ↔
      ∀ A B : Set M, A.Finite → ∃ γ : Ordinal.{w}, HasSURank Ind A B γ) :=
  let hind := hsys.isAbstractIndependence
  ⟨fun g _ _ _ ↦ ⟨SURankGe.congr_group hsys.isGroupInvariant g,
      HasSURank.congr_group hsys.isGroupInvariant g⟩,
   fun _ _ _ _ hB h ↦ h.anti_base hind.isBaseMonotone hB,
   fun _ _ _ _ hA h ↦ h.mono_left hind hA,
   fun _ _ _ _ hA hB hC hInd ↦ ⟨hsys.suRankGe_union_iff_of_ind hA hB hC hInd,
      hsys.hasSURank_union_iff_of_ind hA hB hC hInd, hsys.ind_comm⟩,
   isSupersimple_iff_forall_exists_hasSURank hind.isBaseMonotone⟩

end SURankTheory

/-! ### 3. Lascar Inequalities and Hessenberg Natural Sum Equality -/

section LascarInequalities

universe v w

variable {M : Type w}

private theorem exists_cnfCoeffLower (α₁ δ e₀ : Ordinal.{w}) :
    ∃ f' : Ordinal.{w} →₀ ℕ, ∀ e, f' e =
      if e₀ < e then Ordinal.cnfCoeff α₁ e
      else if e = e₀ then Ordinal.cnfCoeff α₁ e₀ - 1
      else Ordinal.cnfCoeff δ e := by
  classical
  let f := Ordinal.cnfCoeff α₁
  let h := Ordinal.cnfCoeff δ
  refine ⟨Finsupp.onFinset (insert e₀ (f.support ∪ h.support))
    (fun e ↦ if e₀ < e then f e else if e = e₀ then f e₀ - 1 else h e) fun e hnz ↦ ?_,
    fun _ ↦ Finsupp.onFinset_apply⟩
  by_contra hnot
  have hne : e ≠ e₀ := fun heq ↦ hnot (Finset.mem_insert.mpr (Or.inl heq))
  have hf0 : f e = 0 := by
    by_contra hfne
    exact hnot (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hfne)))
  have hh0 : h e = 0 := by
    by_contra hhne
    exact hnot (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hhne)))
  apply hnz
  split_ifs <;> simp_all [f, h]

private theorem exists_lt_le_nadd_of_cnfCoeff_lt {α₁ β₁ δ : Ordinal.{w}} (e₀ : Ordinal.{w})
    (hfpos : 0 < Ordinal.cnfCoeff α₁ e₀)
    (hlt₀ : Ordinal.cnfCoeff δ e₀ < Ordinal.cnfCoeff α₁ e₀ + Ordinal.cnfCoeff β₁ e₀)
    (heq₀ : ∀ e > e₀, Ordinal.cnfCoeff δ e = Ordinal.cnfCoeff α₁ e + Ordinal.cnfCoeff β₁ e) :
    ∃ α' < α₁, δ ≤ Ordinal.nadd α' β₁ := by
  let f := Ordinal.cnfCoeff α₁
  let g := Ordinal.cnfCoeff β₁
  let h := Ordinal.cnfCoeff δ
  obtain ⟨f', hf'_apply⟩ := exists_cnfCoeffLower α₁ δ e₀
  refine ⟨Ordinal.cnfEval f', ?_, ?_⟩
  · -- Step 1: decrementing the `e₀`-th coefficient produces `cnfEval f' < α₁`.
    rw [← Ordinal.cnfEval_cnfCoeff α₁]
    refine Ordinal.cnfEval_lt_of_coeff_lt (e₀ := e₀) ?_ fun e he ↦ by
      rw [hf'_apply, ite_eq_left_iff.mpr fun hn ↦ (hn he).elim]
    rw [hf'_apply, ite_eq_right_iff.mpr fun hlt ↦ (lt_irrefl e₀ hlt).elim,
      ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim]
    exact Nat.sub_lt hfpos Nat.one_pos
  · -- Step 2: compare `δ` against `cnfEval (f' + g) = nadd (cnfEval f') β₁`.
    rw [← Ordinal.cnfEval_cnfCoeff δ, Ordinal.nadd_def, Ordinal.cnfCoeff_cnfEval]
    change Ordinal.cnfEval h ≤ Ordinal.cnfEval (f' + g)
    by_cases hEq : h = f' + g
    · rw [hEq]
    · apply le_of_lt
      obtain ⟨e₁, hne₁, heq₁⟩ := Ordinal.exists_coeff_ne_of_ne hEq
      refine Ordinal.cnfEval_lt_of_coeff_lt (e₀ := e₁) ?_ heq₁
      have hle_e₀ : e₁ ≤ e₀ := by
        by_contra hgt
        rw [not_le] at hgt
        apply hne₁
        rw [Finsupp.add_apply, hf'_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hgt).elim]
        exact heq₀ e₁ hgt
      rcases lt_or_eq_of_le hle_e₀ with hlt₁ | rfl
      · rw [Finsupp.add_apply, hf'_apply,
          ite_eq_right_iff.mpr fun hgt ↦ (not_lt_of_gt hlt₁ hgt).elim,
          ite_eq_right_iff.mpr fun heq ↦ (hlt₁.ne heq).elim] at hne₁ ⊢
        exact lt_of_le_of_ne (Nat.le_add_right _ _) hne₁
      · rw [Finsupp.add_apply, hf'_apply,
          ite_eq_right_iff.mpr fun hgt ↦ (lt_irrefl e₁ hgt).elim,
          ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim] at hne₁ ⊢
        dsimp only [f, g, h] at hne₁ ⊢
        exact lt_of_le_of_ne (by omega) hne₁

/-- Hessenberg predecessor characterization: every ordinal strictly below `α ⊕ β` is bounded
above by `α' ⊕ β` for some `α' < α`, or by `α ⊕ β'` for some `β' < β`. -/
theorem lt_nadd_iff_exists_le {α β δ : Ordinal.{w}} :
    δ < Ordinal.nadd α β ↔
      (∃ α' < α, δ ≤ Ordinal.nadd α' β) ∨ (∃ β' < β, δ ≤ Ordinal.nadd α β') := by
  constructor
  · -- Step 1: inspect the leading Cantor normal form discrepancy between `δ` and `α ⊕ β`.
    intro hlt
    rw [Ordinal.lt_iff_exists_cnfCoeff_lt, Ordinal.cnfCoeff_nadd] at hlt
    rcases hlt with ⟨e₀, hlt₀, heq₀⟩
    simp only [Finsupp.add_apply] at hlt₀ heq₀
    by_cases hfpos : 0 < Ordinal.cnfCoeff α e₀
    · exact Or.inl (exists_lt_le_nadd_of_cnfCoeff_lt e₀ hfpos hlt₀ heq₀)
    · have hgpos : 0 < Ordinal.cnfCoeff β e₀ := by omega
      have hcomm : ∀ e > e₀, Ordinal.cnfCoeff δ e = Ordinal.cnfCoeff β e + Ordinal.cnfCoeff α e :=
        fun e he ↦ by rw [add_comm]; exact heq₀ e he
      rcases exists_lt_le_nadd_of_cnfCoeff_lt e₀ hgpos (by omega) hcomm with ⟨β', hβ', hle⟩
      exact Or.inr ⟨β', hβ', by rwa [Ordinal.nadd_comm] at hle⟩
  · -- Step 2: strict monotonicity of Hessenberg natural sum gives the converse.
    rintro (⟨α', hα', hle⟩ | ⟨β', hβ', hle⟩)
    · exact lt_of_le_of_lt hle (Ordinal.nadd_lt_nadd_of_lt_of_le hα' le_rfl)
    · exact lt_of_le_of_lt hle (Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl hβ')

/-- **Lower Lascar Inequality** on `SURankGe`: under `IsSimpleForkingSystem`,
`SU(a / b ∪ A) ≥ β` and `SU(b / A) ≥ α` imply `SU(a ∪ b / A) ≥ β + α`. -/
theorem IsSimpleForkingSystem.suRankGe_add_of_suRankGe {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}}
    (hsys : IsSimpleForkingSystem Ind G κ) {a b A : Set M}
    (ha : #a < κ) (hb : #b < κ) (hA : #A < κ) {β α : Ordinal.{w}}
    (hβ : SURankGe Ind a (b ∪ A) β) (hα : SURankGe Ind b A α) :
    SURankGe Ind (a ∪ b) A (β + α) := by
  have hind := hsys.isAbstractIndependence
  have hbm := hind.isBaseMonotone
  induction α using Ordinal.limitRecOn generalizing A with
  | zero =>
    rw [add_zero]
    exact (hβ.anti_base hbm subset_union_right).mono_left hind subset_union_left
  | add_one o ih =>
    obtain ⟨C₀', hC₀'lt, hC₀'fork, hC₀'rank, hgInd⟩ :=
      exists_ind_forking_extension hsys hb ha hA hα
    have hAC₀' : #(A ∪ C₀' : Set M) < κ := mk_union_lt_of_aleph0_le hsys.aleph0_le hA hC₀'lt
    have hbA : #(b ∪ A : Set M) < κ := mk_union_lt_of_aleph0_le hsys.aleph0_le hb hA
    have hβ' : SURankGe Ind a (b ∪ (A ∪ C₀')) β := by
      rw [← union_assoc]
      exact (hsys.suRankGe_union_iff_of_ind ha hbA hC₀'lt (hind.symm hgInd)).mpr hβ
    rw [← add_assoc]
    exact (suRankGe_add_one Ind (a ∪ b) A (β + o)).mpr ⟨A ∪ C₀', subset_union_left,
      fun hInd' ↦ hC₀'fork (hind.mono hInd' subset_union_right subset_union_right),
      ih hAC₀' hβ' hC₀'rank⟩
  | limit l hl ih =>
    rw [suRankGe_iff_forall_lt_add_one hbm]
    intro δ hδ
    by_cases hδβ : δ < β
    · exact ((hβ.anti_base hbm subset_union_right).mono_left hind subset_union_left).mono_rank hbm
        (Order.add_one_le_iff.mpr hδβ)
    · rw [not_lt] at hδβ
      have hsub1 : (δ - β) + 1 < l := hl.add_one_lt (by
        rw [← Ordinal.add_sub_cancel_of_le hδβ] at hδ
        exact (add_lt_add_iff_left β).mp hδ)
      simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le hδβ] using
        ih ((δ - β) + 1) hsub1 hA hβ ((suRankGe_limit hl).mp hα _ hsub1)

private theorem not_suRankGe_nadd_add_one {Ind : Set M → Set M → Set M → Prop}
    (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) :
    ∀ δ : Ordinal.{w}, ∀ a' b' A' : Set M, ∀ β' α' : Ordinal.{w},
      Ordinal.nadd β' α' = δ → ¬ SURankGe Ind a' (b' ∪ A') (β' + 1) →
      ¬ SURankGe Ind b' A' (α' + 1) → ¬ SURankGe Ind (a' ∪ b') A' (Ordinal.nadd β' α' + 1) := by
  have hbm := hind.isBaseMonotone
  intro δ
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    intro a' b' A' β' α' hEq hβ' hα' habs
    -- Step 1: unpack a forking extension `C ⊇ A'` and compute exact sub-ranks over `C`.
    rcases (suRankGe_add_one Ind (a' ∪ b') A' (Ordinal.nadd β' α')).mp habs with
      ⟨C, hAC, hfork, hC⟩
    obtain ⟨α₁, hα₁⟩ := exists_hasSURank_of_exists_not_suRankGe hbm
      ⟨α' + 1, fun h ↦ hα' (h.anti_base hbm hAC)⟩
    have hα₁_le : α₁ ≤ α' := by
      by_contra hgt
      rw [not_le] at hgt
      exact hα' ((hα₁.1.mono_rank hbm (Order.add_one_le_iff.mpr hgt)).anti_base hbm hAC)
    have hbAC : b' ∪ A' ⊆ b' ∪ C := union_subset_union_right b' hAC
    obtain ⟨β₁, hβ₁⟩ := exists_hasSURank_of_exists_not_suRankGe hbm
      ⟨β' + 1, fun h ↦ hβ' (h.anti_base hbm hbAC)⟩
    have hβ₁_le : β₁ ≤ β' := by
      by_contra hgt
      rw [not_le] at hgt
      exact hβ' ((hβ₁.1.mono_rank hbm (Order.add_one_le_iff.mpr hgt)).anti_base hbm hbAC)
    -- Step 2: either both ranks stay unchanged (giving `Ind (a' ∪ b') C A'`) or the sum drops.
    by_cases hboth : β₁ = β' ∧ α₁ = α'
    · rcases hboth with ⟨rfl, rfl⟩
      have hbCA : Ind b' C A' := by
        by_contra hno
        exact hα' ((suRankGe_add_one Ind b' A' α₁).mpr ⟨C, hAC, hno, hα₁.1⟩)
      have haCbA : Ind a' (b' ∪ C) (b' ∪ A') := by
        by_contra hno
        exact hβ' ((suRankGe_add_one Ind a' (b' ∪ A') β₁).mpr ⟨b' ∪ C, hbAC, hno, hβ₁.1⟩)
      exact hfork (hind.symm (hind.right_mono (hind.right_trans_union_of_isNormal hnorm
        subset_union_right (hnorm (hind.symm hbCA))
        (hind.left_mono (hind.symm haCbA) subset_union_right)) (by grind)))
    · have hlt_nadd : Ordinal.nadd β₁ α₁ < δ := by
        rw [← hEq]
        rcases lt_or_eq_of_le hβ₁_le with hltβ | rfl
        · exact Ordinal.nadd_lt_nadd_of_lt_of_le hltβ hα₁_le
        · exact Ordinal.nadd_lt_nadd_of_le_of_lt le_rfl
            (lt_of_le_of_ne hα₁_le fun heq ↦ hboth ⟨rfl, heq⟩)
      exact ih (Ordinal.nadd β₁ α₁) hlt_nadd a' b' C β₁ α₁ rfl hβ₁.2 hα₁.2
        (hC.mono_rank hbm (Order.add_one_le_iff.mpr (hEq ▸ hlt_nadd)))

/-- **Upper Lascar Inequality**: under `IsAbstractIndependence` and `IsNormal`,
`SU(a ∪ b / A) ≤ SU(a / b ∪ A) ⊕ SU(b / A)`. -/
theorem le_nadd_of_suRankGe {Ind : Set M → Set M → Set M → Prop}
    (hind : IsAbstractIndependence Ind) (hnorm : IsNormal Ind) {a b A : Set M}
    {β α γ : Ordinal.{w}} (hβ : HasSURank Ind a (b ∪ A) β) (hα : HasSURank Ind b A α)
    (hγ : SURankGe Ind (a ∪ b) A γ) : γ ≤ Ordinal.nadd β α := by
  by_contra hgt
  rw [not_le] at hgt
  exact not_suRankGe_nadd_add_one hind hnorm (Ordinal.nadd β α) a b A β α rfl hβ.2 hα.2
    (hγ.mono_rank hind.isBaseMonotone (Order.add_one_le_iff.mpr hgt))

private theorem suRankGe_nadd_step {Ind : Set M → Set M → Set M → Prop} {G : Type v} [Group G]
    [MulAction G M] {κ : Cardinal.{w}} (hsys : IsSimpleForkingSystem Ind G κ)
    {a b A : Set M} {α' α θ η : Ordinal.{w}}
    (ih : ∀ δ' < Ordinal.nadd α' α, ∀ a b A : Set M, ∀ θ₁ θ₂ : Ordinal.{w},
      Ordinal.nadd θ₁ θ₂ = δ' → #a < κ → #b < κ → #A < κ →
      Ind a b A → SURankGe Ind a A θ₁ → SURankGe Ind b A θ₂ →
      SURankGe Ind (a ∪ b) A (Ordinal.nadd θ₁ θ₂))
    (ha : #a < κ) (hb : #b < κ) (hA : #A < κ) (hInd : Ind a b A)
    (hα' : SURankGe Ind a A α') (hα : SURankGe Ind b A α)
    (hθ : θ < α') (hle : η ≤ Ordinal.nadd θ α) : SURankGe Ind (a ∪ b) A (η + 1) := by
  have hind := hsys.isAbstractIndependence
  have hnorm := hsys.isNormal
  have hbm := hind.isBaseMonotone
  obtain ⟨C₀', hC₀'lt, hC₀'fork, hC₀'rank, hgInd⟩ :=
    exists_ind_forking_extension hsys ha hb hA (hα'.mono_rank hbm (Order.add_one_le_iff.mpr hθ))
  have hb_trans : Ind b (C₀' ∪ (a ∪ A)) A :=
    hind.right_trans_union_of_isNormal hnorm subset_union_right (hnorm (hind.symm hInd))
      (hind.symm hgInd)
  have hα_pres : SURankGe Ind b (A ∪ C₀') α :=
    (hsys.suRankGe_union_iff_of_ind hb hA hC₀'lt
      (hind.right_mono hb_trans subset_union_left)).mpr hα
  have hInd_new : Ind a b (A ∪ C₀') := hind.left_mono
    (hind.base_mono_left (hind.symm hb_trans) subset_union_left (by grind))
    (subset_union_left.trans subset_union_right)
  have hih := ih (Ordinal.nadd θ α) (Ordinal.nadd_lt_nadd_of_lt_of_le hθ le_rfl) a b (A ∪ C₀')
    θ α rfl ha hb (mk_union_lt_of_aleph0_le hsys.aleph0_le hA hC₀'lt) hInd_new hC₀'rank hα_pres
  exact (suRankGe_add_one Ind (a ∪ b) A η).mpr ⟨A ∪ C₀', subset_union_left,
    fun hInd' ↦ hC₀'fork (hind.mono hInd' subset_union_left subset_union_right),
    hih.mono_rank hbm hle⟩

private theorem suRankGe_nadd_of_ind_aux {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}}
    (hsys : IsSimpleForkingSystem Ind G κ) :
    ∀ δ : Ordinal.{w}, ∀ a b A : Set M, ∀ α' α : Ordinal.{w},
      Ordinal.nadd α' α = δ → #a < κ → #b < κ → #A < κ →
      Ind a b A → SURankGe Ind a A α' → SURankGe Ind b A α →
      SURankGe Ind (a ∪ b) A (Ordinal.nadd α' α) := by
  have hind := hsys.isAbstractIndependence
  have hbm := hind.isBaseMonotone
  intro δ
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    intro a b A α' α hEq ha hb hA hInd hα' hα
    rw [suRankGe_iff_forall_lt_add_one hbm]
    intro η hη
    rcases lt_nadd_iff_exists_le.mp hη with ⟨θ, hθ, hle⟩ | ⟨θ, hθ, hle⟩
    · exact suRankGe_nadd_step hsys (hEq ▸ ih) ha hb hA hInd hα' hα hθ hle
    · rw [union_comm a b]
      have hEq' : Ordinal.nadd α α' = δ := (Ordinal.nadd_comm α α').trans hEq
      exact suRankGe_nadd_step hsys (hEq' ▸ ih) hb ha hA
        (hind.symm hInd) hα hα' hθ (hle.trans_eq (Ordinal.nadd_comm α' θ))

/-- Lower Hessenberg bound under independence: if `Ind a b A`, then
`SU(a / A) ≥ α'` and `SU(b / A) ≥ α` imply `SU(a ∪ b / A) ≥ α' ⊕ α`. -/
theorem IsSimpleForkingSystem.suRankGe_nadd_of_ind {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}}
    (hsys : IsSimpleForkingSystem Ind G κ) {a b A : Set M}
    (ha : #a < κ) (hb : #b < κ) (hA : #A < κ) {α' α : Ordinal.{w}}
    (hInd : Ind a b A) (hα' : SURankGe Ind a A α') (hα : SURankGe Ind b A α) :
    SURankGe Ind (a ∪ b) A (Ordinal.nadd α' α) :=
  suRankGe_nadd_of_ind_aux hsys (Ordinal.nadd α' α) a b A α' α rfl ha hb hA hInd hα' hα

/-- **Lascar Inequalities and Hessenberg Natural Sum Sandwich**. -/
theorem lascarInequality_ordinalPlus_suRankSandwich {Ind : Set M → Set M → Set M → Prop}
    {G : Type v} [Group G] [MulAction G M] {κ : Cardinal.{w}}
    (hsys : IsSimpleForkingSystem Ind G κ) {a b A : Set M}
    (ha : #a < κ) (hb : #b < κ) (hA : #A < κ) {α β γ α' : Ordinal.{w}}
    (hα : HasSURank Ind b A α) (hβ : HasSURank Ind a (b ∪ A) β)
    (hγ : HasSURank Ind (a ∪ b) A γ) (hα' : HasSURank Ind a A α') :
    (β + α ≤ γ ∧ γ ≤ Ordinal.nadd β α) ∧
    (Ind a b A → γ = Ordinal.nadd α' α) ∧
    (β < Ordinal.omega0 → α < Ordinal.omega0 → γ = β + α) := by
  have hind := hsys.isAbstractIndependence
  have hnorm := hsys.isNormal
  have hbm := hind.isBaseMonotone
  -- Step 1: deduce lower ordinal-sum and upper Hessenberg bounds from `HasSURank`.
  have hlow : β + α ≤ γ := by
    by_contra hlt
    rw [not_le] at hlt
    exact hγ.2 ((hsys.suRankGe_add_of_suRankGe ha hb hA hβ.1 hα.1).mono_rank hbm
      (Order.add_one_le_iff.mpr hlt))
  have hup : γ ≤ Ordinal.nadd β α := le_nadd_of_suRankGe hind hnorm hβ hα hγ.1
  -- Step 2: match bounds under independence and collapse Hessenberg sums on finite ordinals.
  refine ⟨⟨hlow, hup⟩, fun hInd ↦ ?_, fun hβfin hαfin ↦ ?_⟩
  · have hEqβ : β = α' := (by rwa [union_comm] : HasSURank Ind a (A ∪ b) β).unique hbm
      ((hsys.hasSURank_union_iff_of_ind ha hA hb hInd).mpr hα')
    have hge : Ordinal.nadd α' α ≤ γ := by
      by_contra hlt
      rw [not_le] at hlt
      exact hγ.2 ((hsys.suRankGe_nadd_of_ind ha hb hA hInd hα'.1 hα.1).mono_rank
        hbm (Order.add_one_le_iff.mpr hlt))
    exact le_antisymm (hEqβ ▸ hup) hge
  · obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hβfin
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hαfin
    exact le_antisymm (by rwa [Ordinal.nadd_natCast] at hup) hlow

end LascarInequalities

end PaperLib.ModelTheory.Simple
