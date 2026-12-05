module

public import PaperLib.Combinatorics.Matroid.Flat
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Feichtner–Yuzvinsky Bergman Chow Rings of Matroids

Constructs the Feichtner–Yuzvinsky Chow ring of a finite matroid `M` over a commutative ring `R`,
proving its internal `ℕ`-grading, flag refinement identity, squarefree flag spanning, top-degree
vanishing, and rank-`≤ 2` structure.

## Main declarations

- `Matroid.ProperFlat`, `Matroid.AreIncomparableFlats`, `Matroid.incomparableFlatIdeal`,
  `Matroid.chowIncidenceForm`, `Matroid.chowComplForm`, `Matroid.chowLinearIdeal`,
  `Matroid.chowIdeal`: proper flats, incomparability, and defining ideals.
- `Matroid.ChowRing`, `Matroid.chowFlatClass`, `Matroid.chowBetaClass`, `Matroid.chowAlphaClass`,
  `Matroid.bergmanBetaClass`, `Matroid.bergmanAlphaClass`, `Matroid.chowPiece`,
  `Matroid.gradedAlgebraChowPiece`, `Matroid.chowPieceZeroLinearEquiv`: graded Chow `R`-algebra.
- `Matroid.chowFlagMonomial`, `Matroid.chowFlagMonomial_mul_chowFlatClass_eq`,
  `Matroid.chowPiece_eq_span_flagMonomials`, `Matroid.chowPiece_eq_bot_of_rank_le`,
  `Matroid.chowRingAlgEquivOfRankLeOne`, `Matroid.chowRingAlgEquivQuotientXSqOfRankTwo`,
  `Matroid.chowPieceOneLinearEquivOfRankTwo`: flag spanning, vanishing, and low-rank structure.
-/
@[expose] public section
open Set
open scoped DirectSum Polynomial
namespace Matroid
/-- A bundled proper non-bottom flat (`⊥ < F < ⊤`) of a matroid `M`. -/
structure ProperFlat {α : Type*} (M : Matroid α) where
  /-- The underlying bundled flat of `M`. -/
  carrier : M.Flat
  /-- Strict containment above `⊥` (`M.loops`). -/
  bot_lt : ⊥ < carrier
  /-- Strict containment below `⊤` (`M.E`). -/
  lt_top : carrier < ⊤
namespace ProperFlat
section Basic
variable {α : Type*} {M : Matroid α}
/-- `SetLike` structure on `M.ProperFlat` by inclusion in `Set α`. -/
instance instSetLike : SetLike M.ProperFlat α :=
  ⟨fun F ↦ (F.carrier : Set α), fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by congr; exact SetLike.coe_injective h⟩

/-- Partial order on `M.ProperFlat` ordered by flat inclusion. -/
instance instPartialOrder : PartialOrder M.ProperFlat := .ofSetLike M.ProperFlat

/-- Coercion from `M.ProperFlat` to `M.Flat`. -/
instance instCoeFlat : CoeOut M.ProperFlat M.Flat := ⟨ProperFlat.carrier⟩

/-- Membership in `F.carrier` agrees with membership in `F : M.ProperFlat`. -/
@[simp, grind =] lemma mem_carrier {F : M.ProperFlat} {e : α} :
    e ∈ F.carrier ↔ e ∈ (F : Set α) := Iff.rfl

/-- Coercing `F.carrier` to `Set α` agrees with coercing `F` directly. -/
@[simp] lemma coe_carrier (F : M.ProperFlat) : ((F.carrier : M.Flat) : Set α) = (F : Set α) := rfl

/-- Coercion of `ProperFlat.mk` to `Set α` returns the underlying flat's set. -/
@[simp] lemma coe_mk (F : M.Flat) (hbot : ⊥ < F) (htop : F < ⊤) :
    ((⟨F, hbot, htop⟩ : M.ProperFlat) : Set α) = (F : Set α) := rfl

/-- Membership in `ProperFlat.mk` reduces to membership in the underlying flat. -/
@[simp, grind =] lemma mem_mk {F : M.Flat} {hbot : ⊥ < F} {htop : F < ⊤} {e : α} :
    e ∈ (⟨F, hbot, htop⟩ : M.ProperFlat) ↔ e ∈ F := Iff.rfl

/-- Extensionality for proper flats of `M` by element membership. -/
@[ext] theorem ext {F₁ F₂ : M.ProperFlat} (h : ∀ e, e ∈ F₁ ↔ e ∈ F₂) : F₁ = F₂ := SetLike.ext h

/-- Injectivity of `ProperFlat.carrier`. -/
theorem carrier_injective : Function.Injective (ProperFlat.carrier (M := M)) :=
  fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by congr

/-- Order compatibility of `ProperFlat.carrier` with `(· ≤ ·)`. -/
@[simp, grind =] lemma carrier_le_carrier {F₁ F₂ : M.ProperFlat} :
    F₁.carrier ≤ F₂.carrier ↔ F₁ ≤ F₂ := Iff.rfl

/-- Strict order compatibility of `ProperFlat.carrier` with `(· < ·)`. -/
@[simp, grind =] lemma carrier_lt_carrier {F₁ F₂ : M.ProperFlat} :
    F₁.carrier < F₂.carrier ↔ F₁ < F₂ := Iff.rfl

/-- Every proper flat is a subset of the ground set `M.E`. -/
lemma subset_ground (F : M.ProperFlat) : (F : Set α) ⊆ M.E := F.carrier.subset_ground

/-- Every proper flat strictly contains `M.loops`. -/
lemma loops_ssubset (F : M.ProperFlat) : M.loops ⊂ (F : Set α) := F.bot_lt

/-- Every proper flat contains at least one nonloop element of `M`. -/
lemma exists_mem_sdiff_loops (F : M.ProperFlat) : ∃ e ∈ (F : Set α), e ∈ M.E \ M.loops :=
  let ⟨e, heF, heL⟩ := exists_of_ssubset F.loops_ssubset; ⟨e, heF, F.subset_ground heF, heL⟩

private lemma flat_rk_lt_of_lt [RankFinite M] {F₁ F₂ : M.Flat} (h : F₁ < F₂) :
    M.rk (F₁ : Set α) < M.rk (F₂ : Set α) := by
  obtain ⟨e, he₂, he₁⟩ := exists_of_ssubset (show (F₁ : Set α) ⊂ F₂ from h)
  have h1 := M.eRk_insert_eq_add_one (X := F₁) (e := e)
    (by rw [F₁.closure_coe]; exact ⟨F₂.subset_ground he₂, he₁⟩)
  have h2 := M.eRk_mono (insert_subset he₂ h.le)
  rw [← cast_rk_eq (M.isRkFinite_set _), ← cast_rk_eq (M.isRkFinite_set _)] at h1 h2
  have hle : M.rk (F₁ : Set α) + 1 ≤ M.rk (F₂ : Set α) := by exact_mod_cast h1.symm.trans_le h2
  omega

/-- Every proper flat of a finite-rank matroid has rank at least `1`. -/
lemma one_le_rk [RankFinite M] (F : M.ProperFlat) : 1 ≤ M.rk (F : Set α) := by
  have hlt := flat_rk_lt_of_lt F.bot_lt
  rw [Flat.coe_bot, loops, rk_closure_eq, rk_empty, coe_carrier] at hlt; omega

/-- Every proper flat of a finite-rank matroid has rank strictly less than `M.rank`. -/
lemma rk_lt_rank [RankFinite M] (F : M.ProperFlat) : M.rk (F : Set α) < M.rank := by
  have hlt := flat_rk_lt_of_lt F.lt_top; rwa [Flat.coe_top, rk_ground, coe_carrier] at hlt

/-- Strictly ordered proper flats of a finite-rank matroid have strictly ordered ranks. -/
lemma rk_lt_rk_of_lt [RankFinite M] {F₁ F₂ : M.ProperFlat} (h : F₁ < F₂) :
    M.rk (F₁ : Set α) < M.rk (F₂ : Set α) := by
  simpa only [coe_carrier] using flat_rk_lt_of_lt (carrier_lt_carrier.mpr h)

/-- When `M` has finite rank and `M.rank ≤ 1`, `M.ProperFlat` is empty. -/
theorem isEmpty_of_rank_le_one [RankFinite M] (hr : M.rank ≤ 1) : IsEmpty M.ProperFlat :=
  ⟨fun F ↦ by have := F.one_le_rk; have := F.rk_lt_rank; omega⟩

/-- On any finite matroid `M`, the type `M.ProperFlat` of proper flats is finite. -/
instance instFinite [M.Finite] : _root_.Finite M.ProperFlat :=
  have : _root_.Finite (𝒫 M.E) := M.ground_finite.powerset
  have : _root_.Finite M.Flat := _root_.Finite.of_injective
    (fun F : M.Flat ↦ (⟨F, F.subset_ground⟩ : 𝒫 M.E))
    (fun _ _ h ↦ SetLike.coe_injective (congrArg Subtype.val h))
  _root_.Finite.of_injective ProperFlat.carrier carrier_injective

private noncomputable def mkFreePairAtom {a b x : α} (hx : x = a ∨ x = b) (hab : a ≠ b) :
    (freeOn {a, b}).ProperFlat :=
  ⟨⟨{x}, by rcases hx with rfl | rfl <;>
      rw [isFlat_iff_closure_eq, freeOn_closure_eq, inter_eq_self_of_subset_left (by simp)]⟩,
    by change (freeOn {a, b}).loops ⊂ {x}; rw [loops, freeOn_closure_eq, empty_inter]
       exact (singleton_nonempty x).empty_ssubset,
    by change ({x} : Set α) ⊂ {a, b}
       rcases hx with rfl | rfl <;> refine ssubset_iff_subset_ne.mpr ⟨by simp, fun hEq ↦ hab ?_⟩
       · exact (mem_singleton_iff.mp (hEq ▸ mem_insert_of_mem x (mem_singleton b))).symm
       · exact mem_singleton_iff.mp (hEq ▸ mem_insert a _)⟩

/-- Non-vacuity witness: on any nontrivial carrier `α`, some finite matroid has a proper flat. -/
theorem exists_nonempty_properFlat [Nontrivial α] :
    ∃ M : Matroid α, M.Finite ∧ Nonempty M.ProperFlat :=
  let ⟨a, b, hab⟩ := exists_pair_ne α
  ⟨freeOn {a, b}, ⟨(finite_singleton b).insert a⟩, ⟨mkFreePairAtom (Or.inl rfl) hab⟩⟩
end Basic
end ProperFlat
section Incomparability
variable {α : Type*} {M : Matroid α}
/-- Two proper flats `F` and `G` of `M` are incomparable if neither contains the other. -/
def AreIncomparableFlats (F G : M.ProperFlat) : Prop := ¬ (F ≤ G) ∧ ¬ (G ≤ F)

/-- Definitional equation for `Matroid.AreIncomparableFlats`. -/
lemma areIncomparableFlats_def (F G : M.ProperFlat) :
    AreIncomparableFlats F G = (¬ (F ≤ G) ∧ ¬ (G ≤ F)) := rfl

/-- Characterization of `Matroid.AreIncomparableFlats` as mutual non-containment. -/
@[simp, grind =] lemma areIncomparableFlats_iff {F G : M.ProperFlat} :
    AreIncomparableFlats F G ↔ ¬ (F ≤ G) ∧ ¬ (G ≤ F) := Iff.rfl

/-- Irreflexivity of `Matroid.AreIncomparableFlats`. -/
lemma not_areIncomparableFlats_self (F : M.ProperFlat) : ¬ AreIncomparableFlats F F :=
  fun h ↦ h.1 le_rfl

/-- Symmetry of `Matroid.AreIncomparableFlats`. -/
@[symm] lemma AreIncomparableFlats.symm {F G : M.ProperFlat} (h : AreIncomparableFlats F G) :
  AreIncomparableFlats G F := ⟨h.2, h.1⟩

/-- Positive and negative witnesses for `Matroid.AreIncomparableFlats` on any nontrivial type. -/
theorem exists_areIncomparableFlats_and_not [Nontrivial α] :
    (∃ (M : Matroid α) (F G : M.ProperFlat), M.Finite ∧ AreIncomparableFlats F G) ∧
    (∃ (M : Matroid α) (F G : M.ProperFlat), M.Finite ∧ ¬ AreIncomparableFlats F G) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α
  let Fa := ProperFlat.mkFreePairAtom (a := a) (b := b) (Or.inl rfl) hab
  let Fb := ProperFlat.mkFreePairAtom (a := a) (b := b) (Or.inr rfl) hab
  let hfin : (freeOn {a, b}).Finite := ⟨(finite_singleton b).insert a⟩
  ⟨⟨freeOn {a, b}, Fa, Fb, hfin, fun hle ↦ hab (mem_singleton_iff.mp (hle (mem_singleton a))),
      fun hle ↦ hab (mem_singleton_iff.mp (hle (mem_singleton b))).symm⟩,
    ⟨freeOn {a, b}, Fa, Fa, hfin, not_areIncomparableFlats_self Fa⟩⟩
end Incomparability
section SemiringForms
variable {α : Type*} (R : Type*) [CommSemiring R]
/-- Quadratic incomparability ideal $I_{\mathrm{inc}}(M; R)$ generated by $x_F x_G$. -/
noncomputable def incomparableFlatIdeal (M : Matroid α) : Ideal (MvPolynomial M.ProperFlat R) :=
  Ideal.span {p | ∃ F G : M.ProperFlat, AreIncomparableFlats F G ∧
    p = MvPolynomial.X F * MvPolynomial.X G}

/-- Definitional equation for `Matroid.incomparableFlatIdeal`. -/
lemma incomparableFlatIdeal_def (M : Matroid α) :
    incomparableFlatIdeal R M = Ideal.span {p | ∃ F G : M.ProperFlat, AreIncomparableFlats F G ∧
      p = MvPolynomial.X F * MvPolynomial.X G} := rfl

/-- Incidence linear form $\ell_e^+ = \sum_{e \in F} x_F$ in `MvPolynomial M.ProperFlat R`. -/
noncomputable def chowIncidenceForm (M : Matroid α) [M.Finite] (e : α) :
    MvPolynomial M.ProperFlat R :=
  ∑ F ∈ (Set.toFinite {F : M.ProperFlat | e ∈ (F.carrier : Set α)}).toFinset, MvPolynomial.X F

/-- Definitional equation for `Matroid.chowIncidenceForm`. -/
lemma chowIncidenceForm_def (M : Matroid α) [M.Finite] (e : α) :
    chowIncidenceForm R M e = ∑ F ∈ (Set.toFinite
      {F : M.ProperFlat | e ∈ (F.carrier : Set α)}).toFinset, MvPolynomial.X F := rfl

/-- Expresses `chowIncidenceForm R M e` as a filtered `Fintype` sum over proper flats containing
`e`. -/
lemma chowIncidenceForm_eq_sum (M : Matroid α) [M.Finite] [Fintype M.ProperFlat] (e : α)
    [DecidablePred (fun F : M.ProperFlat ↦ e ∈ (F.carrier : Set α))] :
    chowIncidenceForm R M e = ∑ F : M.ProperFlat with e ∈ (F.carrier : Set α), MvPolynomial.X F :=
  Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Complement linear form $\ell_e^- = \sum_{e \notin F} x_F$ in `MvPolynomial M.ProperFlat R`. -/
noncomputable def chowComplForm (M : Matroid α) [M.Finite] (e : α) :
    MvPolynomial M.ProperFlat R :=
  ∑ F ∈ (Set.toFinite {F : M.ProperFlat | e ∉ (F.carrier : Set α)}).toFinset, MvPolynomial.X F

/-- Definitional equation for `Matroid.chowComplForm`. -/
lemma chowComplForm_def (M : Matroid α) [M.Finite] (e : α) :
    chowComplForm R M e = ∑ F ∈ (Set.toFinite
      {F : M.ProperFlat | e ∉ (F.carrier : Set α)}).toFinset, MvPolynomial.X F := rfl

/-- Expresses `chowComplForm R M e` as a filtered `Fintype` sum over proper flats not containing
`e`. -/
lemma chowComplForm_eq_sum (M : Matroid α) [M.Finite] [Fintype M.ProperFlat] (e : α)
    [DecidablePred (fun F : M.ProperFlat ↦ e ∉ (F.carrier : Set α))] :
    chowComplForm R M e = ∑ F : M.ProperFlat with e ∉ (F.carrier : Set α), MvPolynomial.X F :=
  Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Partition of the total variable sum into $\ell_e^+ + \ell_e^-$ for any `e : α`. -/
theorem chowIncidenceForm_add_chowComplForm (M : Matroid α) [M.Finite] (e : α) :
    chowIncidenceForm R M e + chowComplForm R M e =
      ∑ F ∈ (Set.toFinite (Set.univ : Set M.ProperFlat)).toFinset, MvPolynomial.X F := by classical
  have := Fintype.ofFinite M.ProperFlat
  rw [chowIncidenceForm_eq_sum, chowComplForm_eq_sum, Finset.sum_filter_add_sum_filter_not]
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
end SemiringForms
section ChowDefinitions
variable {α : Type*} (R : Type*) [CommRing R]
/-- Linear equivalence ideal $J_{\mathrm{lin}}(M; R)$ generated by $\ell_{e_1}^+ - \ell_{e_2}^+$
for nonloops `e₁, e₂ ∈ M.E \ M.loops`. -/
noncomputable def chowLinearIdeal (M : Matroid α) [M.Finite] :
    Ideal (MvPolynomial M.ProperFlat R) :=
  Ideal.span {p | ∃ e₁ ∈ M.E \ M.loops, ∃ e₂ ∈ M.E \ M.loops,
    p = chowIncidenceForm R M e₁ - chowIncidenceForm R M e₂}

/-- Definitional equation for `Matroid.chowLinearIdeal`. -/
lemma chowLinearIdeal_def (M : Matroid α) [M.Finite] :
    chowLinearIdeal R M = Ideal.span {p | ∃ e₁ ∈ M.E \ M.loops, ∃ e₂ ∈ M.E \ M.loops,
      p = chowIncidenceForm R M e₁ - chowIncidenceForm R M e₂} := rfl

/-- The Chow ideal $I_{\mathrm{Chow}}(M; R) = I_{\mathrm{inc}}(M; R) + J_{\mathrm{lin}}(M; R)$. -/
noncomputable def chowIdeal (M : Matroid α) [M.Finite] : Ideal (MvPolynomial M.ProperFlat R) :=
  incomparableFlatIdeal R M ⊔ chowLinearIdeal R M

/-- Definitional equation for `Matroid.chowIdeal`. -/
lemma chowIdeal_def (M : Matroid α) [M.Finite] :
    chowIdeal R M = incomparableFlatIdeal R M ⊔ chowLinearIdeal R M := rfl

/-- The Feichtner–Yuzvinsky Bergman Chow ring $A^*(M; R) = S_M(R) / I_{\mathrm{Chow}}(M; R)$. -/
abbrev ChowRing (M : Matroid α) [M.Finite] : Type _ := MvPolynomial M.ProperFlat R ⧸ chowIdeal R M

/-- The Chow class $\bar{x}_F \in A^*(M; R)$ of a proper flat `F : M.ProperFlat`. -/
noncomputable def chowFlatClass (M : Matroid α) [M.Finite] (F : M.ProperFlat) : ChowRing R M :=
  Ideal.Quotient.mk (chowIdeal R M) (MvPolynomial.X F)

/-- Definitional equation for `Matroid.chowFlatClass`. -/
lemma chowFlatClass_def (M : Matroid α) [M.Finite] (F : M.ProperFlat) :
    chowFlatClass R M F = Ideal.Quotient.mk (chowIdeal R M) (MvPolynomial.X F) := rfl

/-- The incidence linear Chow class $\beta_M(e) = \ell_e^+ \bmod I_{\mathrm{Chow}}(M; R)$. -/
noncomputable def chowBetaClass (M : Matroid α) [M.Finite] (e : α) : ChowRing R M :=
  Ideal.Quotient.mk (chowIdeal R M) (chowIncidenceForm R M e)

/-- Definitional equation for `Matroid.chowBetaClass`. -/
lemma chowBetaClass_def (M : Matroid α) [M.Finite] (e : α) :
    chowBetaClass R M e = Ideal.Quotient.mk (chowIdeal R M) (chowIncidenceForm R M e) := rfl

/-- The complement linear Chow class $\alpha_M(e) = \ell_e^- \bmod I_{\mathrm{Chow}}(M; R)$. -/
noncomputable def chowAlphaClass (M : Matroid α) [M.Finite] (e : α) : ChowRing R M :=
  Ideal.Quotient.mk (chowIdeal R M) (chowComplForm R M e)

/-- Definitional equation for `Matroid.chowAlphaClass`. -/
lemma chowAlphaClass_def (M : Matroid α) [M.Finite] (e : α) :
    chowAlphaClass R M e = Ideal.Quotient.mk (chowIdeal R M) (chowComplForm R M e) := rfl

/-- Any two nonloops `e₁, e₂ ∈ M.E \ M.loops` define the same incidence class `chowBetaClass`. -/
theorem chowBetaClass_eq_of_mem_sdiff_loops {M : Matroid α} [M.Finite]
    {e₁ e₂ : α} (he₁ : e₁ ∈ M.E \ M.loops) (he₂ : e₂ ∈ M.E \ M.loops) :
    chowBetaClass R M e₁ = chowBetaClass R M e₂ :=
  Ideal.Quotient.eq.mpr <| Ideal.mem_sup_right (Ideal.subset_span ⟨e₁, he₁, e₂, he₂, rfl⟩)

/-- Any two nonloops `e₁, e₂ ∈ M.E \ M.loops` define the same complement class `chowAlphaClass`. -/
theorem chowAlphaClass_eq_of_mem_sdiff_loops {M : Matroid α} [M.Finite]
    {e₁ e₂ : α} (he₁ : e₁ ∈ M.E \ M.loops) (he₂ : e₂ ∈ M.E \ M.loops) :
    chowAlphaClass R M e₁ = chowAlphaClass R M e₂ :=
  Ideal.Quotient.eq.mpr <| Ideal.mem_sup_right <| by
    rw [show chowComplForm R M e₁ - chowComplForm R M e₂ =
      chowIncidenceForm R M e₂ - chowIncidenceForm R M e₁ by
        linear_combination chowIncidenceForm_add_chowComplForm R M e₁ -
          chowIncidenceForm_add_chowComplForm R M e₂]
    exact Ideal.subset_span ⟨e₂, he₂, e₁, he₁, rfl⟩

/-- Canonical Bergman incidence class $\beta_M \in A^*(M; R)$ (`0` when `M.E \ M.loops = ∅`). -/
noncomputable def bergmanBetaClass (M : Matroid α) [M.Finite] : ChowRing R M := by
  classical exact if h : (M.E \ M.loops).Nonempty then chowBetaClass R M h.some else 0

/-- Characterization of `Matroid.bergmanBetaClass` via `(M.E \ M.loops).Nonempty`. -/
lemma bergmanBetaClass_def (M : Matroid α) [M.Finite] [Decidable (M.E \ M.loops).Nonempty] :
    bergmanBetaClass R M =
      if h : (M.E \ M.loops).Nonempty then chowBetaClass R M h.some else 0 := by
  dsimp only [bergmanBetaClass]; split_ifs <;> rfl

/-- For any nonloop `e ∈ M.E \ M.loops`, `chowBetaClass R M e = bergmanBetaClass R M`. -/
@[simp] theorem chowBetaClass_eq_bergmanBetaClass {M : Matroid α} [M.Finite] {e : α}
    (he : e ∈ M.E \ M.loops) : chowBetaClass R M e = bergmanBetaClass R M := by classical
  have hne : (M.E \ M.loops).Nonempty := ⟨e, he⟩; rw [bergmanBetaClass_def, dite_eq_left hne]
  exact chowBetaClass_eq_of_mem_sdiff_loops R he hne.some_mem

/-- When `M` has no nonloops, `bergmanBetaClass R M = 0`. -/
@[simp] theorem bergmanBetaClass_eq_zero_of_sdiff_loops_eq_empty {M : Matroid α} [M.Finite]
    (h : M.E \ M.loops = ∅) : bergmanBetaClass R M = 0 := by classical
  rw [bergmanBetaClass_def, dite_eq_right (h ▸ not_nonempty_empty)]

/-- Canonical Bergman complement class $\alpha_M \in A^*(M; R)$ (`0` when `M.E \ M.loops = ∅`). -/
noncomputable def bergmanAlphaClass (M : Matroid α) [M.Finite] : ChowRing R M := by
  classical exact if h : (M.E \ M.loops).Nonempty then chowAlphaClass R M h.some else 0

/-- Characterization of `Matroid.bergmanAlphaClass` via `(M.E \ M.loops).Nonempty`. -/
lemma bergmanAlphaClass_def (M : Matroid α) [M.Finite] [Decidable (M.E \ M.loops).Nonempty] :
    bergmanAlphaClass R M =
      if h : (M.E \ M.loops).Nonempty then chowAlphaClass R M h.some else 0 := by
  dsimp only [bergmanAlphaClass]; split_ifs <;> rfl

/-- For any nonloop `e ∈ M.E \ M.loops`, `chowAlphaClass R M e = bergmanAlphaClass R M`. -/
@[simp] theorem chowAlphaClass_eq_bergmanAlphaClass {M : Matroid α} [M.Finite] {e : α}
    (he : e ∈ M.E \ M.loops) : chowAlphaClass R M e = bergmanAlphaClass R M := by classical
  have hne : (M.E \ M.loops).Nonempty := ⟨e, he⟩; rw [bergmanAlphaClass_def, dite_eq_left hne]
  exact chowAlphaClass_eq_of_mem_sdiff_loops R he hne.some_mem

/-- When `M` has no nonloops, `bergmanAlphaClass R M = 0`. -/
@[simp] theorem bergmanAlphaClass_eq_zero_of_sdiff_loops_eq_empty {M : Matroid α} [M.Finite]
    (h : M.E \ M.loops = ∅) : bergmanAlphaClass R M = 0 := by classical
  rw [bergmanAlphaClass_def, dite_eq_right (h ▸ not_nonempty_empty)]

/-- Whenever `M` has a nonloop, `bergmanBetaClass + bergmanAlphaClass` sums all `chowFlatClass`. -/
theorem bergmanBetaClass_add_bergmanAlphaClass {M : Matroid α} [M.Finite]
    (hne : (M.E \ M.loops).Nonempty) :
    bergmanBetaClass R M + bergmanAlphaClass R M =
      ∑ F ∈ (Set.toFinite (Set.univ : Set M.ProperFlat)).toFinset, chowFlatClass R M F := by
  obtain ⟨e, he⟩ := hne; rw [← chowBetaClass_eq_bergmanBetaClass R he,
    ← chowAlphaClass_eq_bergmanAlphaClass R he, chowBetaClass_def, chowAlphaClass_def, ← map_add,
    chowIncidenceForm_add_chowComplForm, map_sum]; rfl
end ChowDefinitions
section SemiringGrading
variable {α : Type*} (R : Type*) [CommSemiring R]
attribute [local instance] MvPolynomial.gradedAlgebra
/-- `chowIncidenceForm R M e` is homogeneous of degree `1`. -/
lemma isHomogeneous_chowIncidenceForm (M : Matroid α) [M.Finite] (e : α) :
    (chowIncidenceForm R M e).IsHomogeneous 1 := by classical
  have := Fintype.ofFinite M.ProperFlat; rw [chowIncidenceForm_eq_sum]
  exact MvPolynomial.IsHomogeneous.sum _ _ 1 fun F _ ↦ MvPolynomial.isHomogeneous_X R F

/-- `chowComplForm R M e` is homogeneous of degree `1`. -/
lemma isHomogeneous_chowComplForm (M : Matroid α) [M.Finite] (e : α) :
    (chowComplForm R M e).IsHomogeneous 1 := by classical
  have := Fintype.ofFinite M.ProperFlat; rw [chowComplForm_eq_sum]
  exact MvPolynomial.IsHomogeneous.sum _ _ 1 fun F _ ↦ MvPolynomial.isHomogeneous_X R F

/-- `incomparableFlatIdeal R M` is homogeneous for `MvPolynomial.homogeneousSubmodule`. -/
theorem isHomogeneous_incomparableFlatIdeal (M : Matroid α) :
    (incomparableFlatIdeal R M).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule M.ProperFlat R) :=
  Ideal.homogeneous_span _ _ fun _ ⟨F, G, _, hEq⟩ ↦
    ⟨2, hEq ▸ (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr
      ((MvPolynomial.isHomogeneous_X R F).mul (MvPolynomial.isHomogeneous_X R G))⟩
end SemiringGrading
section Grading
variable {α : Type*} (R : Type*) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra
/-- `chowLinearIdeal R M` is homogeneous for `MvPolynomial.homogeneousSubmodule`. -/
theorem isHomogeneous_chowLinearIdeal (M : Matroid α) [M.Finite] :
    (chowLinearIdeal R M).IsHomogeneous (MvPolynomial.homogeneousSubmodule M.ProperFlat R) :=
  Ideal.homogeneous_span _ _ fun _ ⟨e₁, _, e₂, _, hEq⟩ ↦
    ⟨1, hEq ▸ Submodule.sub_mem (MvPolynomial.homogeneousSubmodule M.ProperFlat R 1)
      ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_chowIncidenceForm R M e₁))
      ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_chowIncidenceForm R M e₂))⟩

/-- `chowIdeal R M` is homogeneous for `MvPolynomial.homogeneousSubmodule`. -/
theorem isHomogeneous_chowIdeal (M : Matroid α) [M.Finite] :
    (chowIdeal R M).IsHomogeneous (MvPolynomial.homogeneousSubmodule M.ProperFlat R) :=
  (isHomogeneous_incomparableFlatIdeal R M).sup (isHomogeneous_chowLinearIdeal R M)

/-- The degree-`k` graded piece $A^k(M; R)$ of `ChowRing R M`. -/
noncomputable def chowPiece (M : Matroid α) [M.Finite] (k : ℕ) : Submodule R (ChowRing R M) :=
  TauCeti.GradedAlgebra.quotientPiece (MvPolynomial.homogeneousSubmodule M.ProperFlat R)
    (chowIdeal R M) k

/-- Definitional equation for `Matroid.chowPiece`. -/
lemma chowPiece_def (M : Matroid α) [M.Finite] (k : ℕ) :
    chowPiece R M k = TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule M.ProperFlat R) (chowIdeal R M) k := rfl

/-- Membership in `chowPiece R M k` is representability by a degree-`k` homogeneous polynomial. -/
lemma mem_chowPiece_iff {M : Matroid α} [M.Finite] {k : ℕ} {x : ChowRing R M} :
    x ∈ chowPiece R M k ↔ ∃ p : MvPolynomial M.ProperFlat R, p.IsHomogeneous k ∧
      Ideal.Quotient.mk (chowIdeal R M) p = x := by
  simp only [chowPiece_def, TauCeti.GradedAlgebra.mem_quotientPiece_iff,
    MvPolynomial.mem_homogeneousSubmodule]

/-- Each flat generator `chowFlatClass R M F` lies in degree `1`. -/
@[simp] lemma chowFlatClass_mem_chowPiece_one (M : Matroid α) [M.Finite] (F : M.ProperFlat) :
    chowFlatClass R M F ∈ chowPiece R M 1 :=
  (mem_chowPiece_iff R).mpr ⟨MvPolynomial.X F, MvPolynomial.isHomogeneous_X R F, rfl⟩

/-- Each incidence class `chowBetaClass R M e` lies in degree `1`. -/
@[simp] lemma chowBetaClass_mem_chowPiece_one (M : Matroid α) [M.Finite] (e : α) :
    chowBetaClass R M e ∈ chowPiece R M 1 :=
  (mem_chowPiece_iff R).mpr ⟨chowIncidenceForm R M e, isHomogeneous_chowIncidenceForm R M e, rfl⟩

/-- Each complement class `chowAlphaClass R M e` lies in degree `1`. -/
@[simp] lemma chowAlphaClass_mem_chowPiece_one (M : Matroid α) [M.Finite] (e : α) :
    chowAlphaClass R M e ∈ chowPiece R M 1 :=
  (mem_chowPiece_iff R).mpr ⟨chowComplForm R M e, isHomogeneous_chowComplForm R M e, rfl⟩

/-- The canonical Bergman incidence class `bergmanBetaClass R M` lies in degree `1`. -/
@[simp] lemma bergmanBetaClass_mem_chowPiece_one (M : Matroid α) [M.Finite] :
    bergmanBetaClass R M ∈ chowPiece R M 1 := by
  classical rw [bergmanBetaClass_def]; split_ifs with h
  exacts [chowBetaClass_mem_chowPiece_one R M h.some, (chowPiece R M 1).zero_mem]

/-- The canonical Bergman complement class `bergmanAlphaClass R M` lies in degree `1`. -/
@[simp] lemma bergmanAlphaClass_mem_chowPiece_one (M : Matroid α) [M.Finite] :
    bergmanAlphaClass R M ∈ chowPiece R M 1 := by
  classical rw [bergmanAlphaClass_def]; split_ifs with h
  exacts [chowAlphaClass_mem_chowPiece_one R M h.some, (chowPiece R M 1).zero_mem]

/-- Internal `ℕ`-graded `R`-algebra structure on `ChowRing R M` graded by `chowPiece R M`. -/
@[instance_reducible]
noncomputable def gradedAlgebraChowPiece (M : Matroid α) [M.Finite] :
    GradedAlgebra (chowPiece R M) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
    (MvPolynomial.homogeneousSubmodule M.ProperFlat R) (chowIdeal R M) (isHomogeneous_chowIdeal R M)

/-- Direct-sum decomposition of `ChowRing R M` into `chowPiece R M`. -/
theorem isInternal_chowPiece (M : Matroid α) [M.Finite] : DirectSum.IsInternal (chowPiece R M) :=
  (gradedAlgebraChowPiece R M).isInternal

/-- Multiplicative grading compatibility on `ChowRing R M`. -/
instance instGradedMonoidChowPiece (M : Matroid α) [M.Finite] :
    SetLike.GradedMonoid (chowPiece R M) := (gradedAlgebraChowPiece R M).toGradedMonoid

/-- Every polynomial in `chowIdeal R M` has zero constant coefficient. -/
lemma constantCoeff_eq_zero_of_mem_chowIdeal {M : Matroid α} [M.Finite]
    {p : MvPolynomial M.ProperFlat R} (hp : p ∈ chowIdeal R M) :
    MvPolynomial.constantCoeff p = 0 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hp
  have hu0 : MvPolynomial.constantCoeff u = 0 := Submodule.span_induction
    (fun _ ⟨F, G, _, hEq⟩ ↦ hEq ▸ ((MvPolynomial.isHomogeneous_X R F).mul
      (MvPolynomial.isHomogeneous_X R G)).constantCoeff_eq_zero (by omega))
    (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hu
  have hv0 : MvPolynomial.constantCoeff v = 0 := Submodule.span_induction
    (fun _ ⟨e₁, _, e₂, _, hEq⟩ ↦ by
      rw [hEq, map_sub, (isHomogeneous_chowIncidenceForm R M e₁).constantCoeff_eq_zero one_ne_zero,
        (isHomogeneous_chowIncidenceForm R M e₂).constantCoeff_eq_zero one_ne_zero, sub_self])
    (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hv
  simp [hu0, hv0]

/-- Canonical `R`-linear isomorphism $R \xrightarrow{\sim} A^0(M; R)$. -/
noncomputable def chowPieceZeroLinearEquiv (M : Matroid α) [M.Finite] :
    R ≃ₗ[R] chowPiece R M 0 :=
  LinearEquiv.ofLinearMap
    ((Algebra.ofId R (ChowRing R M)).toLinearMap.codRestrict (chowPiece R M 0) fun r ↦
      (mem_chowPiece_iff R).mpr ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r, rfl⟩)
    ((Ideal.Quotient.liftₐ (chowIdeal R M) (MvPolynomial.aeval fun _ : M.ProperFlat ↦ (0 : R))
      fun p hp ↦ by simpa [MvPolynomial.aeval_def, MvPolynomial.constantCoeff_eq] using
        constantCoeff_eq_zero_of_mem_chowIdeal R hp).toLinearMap.comp (chowPiece R M 0).subtype)
    (LinearMap.ext fun ⟨x, hx⟩ ↦ by
      obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ (chowIdeal R M)).mp hx
      rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hp
      obtain ⟨r, rfl⟩ := hp; ext; simp [← MvPolynomial.algebraMap_eq]; rfl)
    (LinearMap.ext fun r ↦ by simp)

/-- Coercion evaluation of `chowPieceZeroLinearEquiv R M` on a scalar `r : R`. -/
@[simp] lemma coe_chowPieceZeroLinearEquiv_apply (M : Matroid α) [M.Finite] (r : R) :
    (chowPieceZeroLinearEquiv R M r : ChowRing R M) = algebraMap R (ChowRing R M) r := rfl

/-- Inverse evaluation of `chowPieceZeroLinearEquiv R M` on `algebraMap R (ChowRing R M) r`. -/
@[simp] lemma chowPieceZeroLinearEquiv_symm_algebraMap (M : Matroid α) [M.Finite] (r : R) :
    (chowPieceZeroLinearEquiv R M).symm ⟨algebraMap R (ChowRing R M) r,
      (mem_chowPiece_iff R).mpr ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r, rfl⟩⟩ = r :=
  (chowPieceZeroLinearEquiv R M).symm_apply_apply r
end Grading
section FlagRefinement
variable {α : Type*} (R : Type*) [CommRing R]
/-- In `ChowRing R M`, the product of two incomparable proper-flat generators vanishes. -/
theorem chowFlatClass_mul_eq_zero_of_areIncomparableFlats {M : Matroid α} [M.Finite]
    {F G : M.ProperFlat} (h : AreIncomparableFlats F G) :
    chowFlatClass R M F * chowFlatClass R M G = 0 := by
  rw [chowFlatClass_def, chowFlatClass_def, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_sup_left (Ideal.subset_span ⟨F, G, h, rfl⟩)

/-- Any monomial `MvPolynomial.monomial d c` whose support is not a chain maps to `0`. -/
theorem chowMonomial_eq_zero_of_not_isChain_support {M : Matroid α} [M.Finite]
    {d : M.ProperFlat →₀ ℕ} (c : R) (hnot : ¬ IsChain (· ≤ ·) (d.support : Set M.ProperFlat)) :
    Ideal.Quotient.mk (chowIdeal R M) (MvPolynomial.monomial d c) = 0 := by classical
  simp only [IsChain, Set.Pairwise, Finset.mem_coe, not_forall] at hnot
  obtain ⟨F, hF, G, hG, hFG, hinc⟩ := hnot
  have hinc' : AreIncomparableFlats F G := by rw [areIncomparableFlats_iff]; tauto
  have hdF := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hF)
  have hdG := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hG)
  let r : M.ProperFlat →₀ ℕ := d - (Finsupp.single F 1 + Finsupp.single G 1)
  have hdr : d = Finsupp.single F 1 + Finsupp.single G 1 + r := by
    ext H; simp only [r, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hHF : H = F
    · subst hHF; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hFG]; omega
    · by_cases hHG : H = G
      · subst hHG; rw [Finsupp.single_eq_of_ne hHF, Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hHF, Finsupp.single_eq_of_ne hHG]; omega
  rw [show MvPolynomial.monomial d c =
      (MvPolynomial.X F * MvPolynomial.X G) * MvPolynomial.monomial r c by
    rw [hdr, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, one_mul], map_mul, map_mul]
  change (chowFlatClass R M F * chowFlatClass R M G) * _ = 0
  rw [chowFlatClass_mul_eq_zero_of_areIncomparableFlats R hinc', zero_mul]

/-- The squarefree flag monomial $\prod_{H \in s} \bar{x}_H \in A^*(M; R)$. -/
noncomputable def chowFlagMonomial (M : Matroid α) [M.Finite] (s : Finset M.ProperFlat) :
    ChowRing R M := ∏ H ∈ s, chowFlatClass R M H

/-- Definitional equation for `Matroid.chowFlagMonomial`. -/
lemma chowFlagMonomial_def (M : Matroid α) [M.Finite] (s : Finset M.ProperFlat) :
    chowFlagMonomial R M s = ∏ H ∈ s, chowFlatClass R M H := rfl

/-- The empty flag monomial equals `1`. -/
@[simp] lemma chowFlagMonomial_empty (M : Matroid α) [M.Finite] : chowFlagMonomial R M ∅ = 1 :=
  Finset.prod_empty

/-- Inserting a fresh flat `F ∉ s` multiplies `chowFlagMonomial R M s` by `chowFlatClass R M F`. -/
@[simp] lemma chowFlagMonomial_insert (M : Matroid α) [M.Finite] [DecidableEq M.ProperFlat]
    {F : M.ProperFlat} {s : Finset M.ProperFlat} (hF : F ∉ s) :
    chowFlagMonomial R M (insert F s) = chowFlatClass R M F * chowFlagMonomial R M s :=
  Finset.prod_insert hF

/-- Every flag monomial `chowFlagMonomial R M s` belongs to degree `s.card`. -/
lemma chowFlagMonomial_mem_chowPiece (M : Matroid α) [M.Finite] (s : Finset M.ProperFlat) :
    chowFlagMonomial R M s ∈ chowPiece R M s.card :=
  (mem_chowPiece_iff R).mpr ⟨∏ H ∈ s, MvPolynomial.X H, by
      simpa using MvPolynomial.IsHomogeneous.prod s _ (fun _ ↦ 1)
        fun H _ ↦ MvPolynomial.isHomogeneous_X R H,
    by simp [chowFlagMonomial_def, chowFlatClass_def]⟩

/-- Lower chain neighbor $F_{i - 1} \in \mathcal{L}(M)$ of `F` in `s` (`⊥` if minimal). -/
noncomputable def chowLowerNeighbor {M : Matroid α} (s : Finset M.ProperFlat)
    (F : M.ProperFlat) : M.Flat := sSup {K : M.Flat | ∃ H ∈ s, H < F ∧ K = H.carrier}

/-- Upper chain neighbor $F_{i + 1} \in \mathcal{L}(M)$ of `F` in `s` (`⊤` if maximal). -/
noncomputable def chowUpperNeighbor {M : Matroid α} (s : Finset M.ProperFlat)
    (F : M.ProperFlat) : M.Flat := sInf {K : M.Flat | ∃ H ∈ s, F < H ∧ K = H.carrier}

/-- In a chain `s`, `chowLowerNeighbor s F` is strictly below `F` and is either `⊥` or attained by
an element of `s`. -/
lemma chowLowerNeighbor_lt_of_isChain {M : Matroid α} {s : Finset M.ProperFlat}
    (hs : IsChain (· ≤ ·) (s : Set M.ProperFlat)) (F : M.ProperFlat) :
    chowLowerNeighbor s F < F.carrier ∧ (chowLowerNeighbor s F = ⊥ ∨
      ∃ H₀ ∈ s, H₀ < F ∧ chowLowerNeighbor s F = H₀.carrier) := by
  let S : Set M.ProperFlat := {H ∈ (s : Set M.ProperFlat) | H < F}
  rcases S.eq_empty_or_nonempty with hEmp | hNe
  · have hEq : {K : M.Flat | ∃ H ∈ s, H < F ∧ K = H.carrier} = ∅ := eq_empty_iff_forall_notMem.mpr
      fun _ ⟨H, hHs, hHF, _⟩ ↦ notMem_empty H (hEmp ▸ ⟨hHs, hHF⟩)
    have hbot : chowLowerNeighbor s F = ⊥ := by rw [chowLowerNeighbor, hEq, sSup_empty]
    exact ⟨hbot.trans_lt F.bot_lt, Or.inl hbot⟩
  · obtain ⟨H₀, hH₀⟩ := (show S.Finite from s.finite_toSet.subset fun _ h ↦ h.1).exists_maximal hNe
    have hsup : chowLowerNeighbor s F = H₀.carrier := le_antisymm
      (sSup_le <| by rintro _ ⟨H, hHs, hHF, rfl⟩; exact
        (hs.total hHs hH₀.prop.1).elim id fun hge ↦ hH₀.eq_of_ge ⟨hHs, hHF⟩ hge ▸ le_rfl)
      (le_sSup (s := {K : M.Flat | ∃ H ∈ s, H < F ∧ K = H.carrier})
        ⟨H₀, hH₀.prop.1, hH₀.prop.2, rfl⟩)
    exact ⟨hsup.trans_lt hH₀.prop.2, Or.inr ⟨H₀, hH₀.prop.1, hH₀.prop.2, hsup⟩⟩

/-- In a chain `s`, `chowUpperNeighbor s F` is strictly above `F` and is either `⊤` or attained by
an element of `s`. -/
lemma lt_chowUpperNeighbor_of_isChain {M : Matroid α} {s : Finset M.ProperFlat}
    (hs : IsChain (· ≤ ·) (s : Set M.ProperFlat)) (F : M.ProperFlat) :
    F.carrier < chowUpperNeighbor s F ∧ (chowUpperNeighbor s F = ⊤ ∨
      ∃ H₁ ∈ s, F < H₁ ∧ chowUpperNeighbor s F = H₁.carrier) := by
  let S : Set M.ProperFlat := {H ∈ (s : Set M.ProperFlat) | F < H}
  rcases S.eq_empty_or_nonempty with hEmp | hNe
  · have hEq : {K : M.Flat | ∃ H ∈ s, F < H ∧ K = H.carrier} = ∅ := eq_empty_iff_forall_notMem.mpr
      fun _ ⟨H, hHs, hFH, _⟩ ↦ notMem_empty H (hEmp ▸ ⟨hHs, hFH⟩)
    have htop : chowUpperNeighbor s F = ⊤ := by rw [chowUpperNeighbor, hEq, sInf_empty]
    exact ⟨F.lt_top.trans_eq htop.symm, Or.inl htop⟩
  · obtain ⟨H₁, hH₁⟩ := (show S.Finite from s.finite_toSet.subset fun _ h ↦ h.1).exists_minimal hNe
    have hinf : chowUpperNeighbor s F = H₁.carrier := le_antisymm
      (sInf_le (s := {K : M.Flat | ∃ H ∈ s, F < H ∧ K = H.carrier})
        ⟨H₁, hH₁.prop.1, hH₁.prop.2, rfl⟩)
      (le_sInf <| by rintro _ ⟨H, hHs, hFH, rfl⟩; exact
        (hs.total hH₁.prop.1 hHs).elim id fun hge ↦ hH₁.eq_of_le ⟨hHs, hFH⟩ hge ▸ le_rfl)
    exact ⟨(ProperFlat.carrier_lt_carrier.mpr hH₁.prop.2).trans_eq hinf.symm,
      Or.inr ⟨H₁, hH₁.prop.1, hH₁.prop.2, hinf⟩⟩

private lemma isChain_insert_of_between_lower {M : Matroid α} {s : Finset M.ProperFlat}
    (hs : IsChain (· ≤ ·) (s : Set M.ProperFlat)) {F G : M.ProperFlat} (hFs : F ∈ s)
    (hlow : chowLowerNeighbor s F < G.carrier) (hGF : G < F) :
    G ∉ s ∧ IsChain (· ≤ ·) ((insert G s : Set M.ProperFlat)) :=
  ⟨fun hGs ↦ (not_le_of_gt hlow)
    (le_sSup (s := {K : M.Flat | ∃ H ∈ s, H < F ∧ K = H.carrier}) ⟨G, hGs, hGF, rfl⟩),
    hs.insert fun H hHs _ ↦ (hs.total hHs hFs).elim
      (fun hHF ↦ (eq_or_lt_of_le hHF).elim (fun hEq ↦ Or.inl (hEq ▸ hGF.le)) fun hlt ↦ Or.inr <|
        ProperFlat.carrier_le_carrier.mp <|
          (le_sSup (s := {K : M.Flat | ∃ H ∈ s, H < F ∧ K = H.carrier})
            ⟨H, hHs, hlt, rfl⟩).trans hlow.le)
      (fun hFH ↦ Or.inl (hGF.le.trans hFH))⟩

private lemma isChain_insert_of_between_upper {M : Matroid α} {s : Finset M.ProperFlat}
    (hs : IsChain (· ≤ ·) (s : Set M.ProperFlat)) {F G : M.ProperFlat} (hFs : F ∈ s)
    (hFG : F < G) (hup : G.carrier < chowUpperNeighbor s F) :
    G ∉ s ∧ IsChain (· ≤ ·) ((insert G s : Set M.ProperFlat)) :=
  ⟨fun hGs ↦ (not_le_of_gt hup)
    (sInf_le (s := {K : M.Flat | ∃ H ∈ s, F < H ∧ K = H.carrier}) ⟨G, hGs, hFG, rfl⟩),
    hs.insert fun H hHs _ ↦ (hs.total hFs hHs).elim
      (fun hFH ↦ (eq_or_lt_of_le hFH).elim (fun hEq ↦ Or.inr (hEq ▸ hFG.le)) fun hlt ↦ Or.inl <|
        ProperFlat.carrier_le_carrier.mp <| hup.le.trans <|
          sInf_le (s := {K : M.Flat | ∃ H ∈ s, F < H ∧ K = H.carrier}) ⟨H, hHs, hlt, rfl⟩)
      (fun hHF ↦ Or.inr (hHF.trans hFG.le))⟩

/-- **Flag Refinement Identity**: for any chain `s : Finset M.ProperFlat`, `F ∈ s`,
`a ∈ F \ chowLowerNeighbor s F`, and `b ∈ chowUpperNeighbor s F \ F`,
`chowFlagMonomial R M s * chowFlatClass R M F` expands over refining proper flats `G` in the two
adjacent intervals. -/
theorem chowFlagMonomial_mul_chowFlatClass_eq {M : Matroid α} [M.Finite] [Fintype M.ProperFlat]
    {s : Finset M.ProperFlat} (hs : IsChain (· ≤ ·) (s : Set M.ProperFlat)) {F : M.ProperFlat}
    (hFs : F ∈ s) {a b : α} (ha : a ∈ (F : Set α) \ (chowLowerNeighbor s F : Set α))
    (hb : b ∈ (chowUpperNeighbor s F : Set α) \ (F : Set α))
    [DecidablePred (fun G : M.ProperFlat ↦
      chowLowerNeighbor s F < G.carrier ∧ G < F ∧ a ∈ (G : Set α))]
    [DecidablePred (fun G : M.ProperFlat ↦
      F < G ∧ G.carrier < chowUpperNeighbor s F ∧ b ∉ (G : Set α))] :
    chowFlagMonomial R M s * chowFlatClass R M F =
      - (∑ G : M.ProperFlat with chowLowerNeighbor s F < G.carrier ∧ G < F ∧ a ∈ (G : Set α),
          chowFlagMonomial R M s * chowFlatClass R M G) -
        (∑ G : M.ProperFlat with F < G ∧ G.carrier < chowUpperNeighbor s F ∧ b ∉ (G : Set α),
          chowFlagMonomial R M s * chowFlatClass R M G) := by classical
  have hrel : chowFlagMonomial R M s * (chowBetaClass R M a - chowBetaClass R M b) = 0 := by
    rw [chowBetaClass_eq_of_mem_sdiff_loops R
      ⟨F.subset_ground ha.1, fun haL ↦ ha.2 ((chowLowerNeighbor s F).loops_subset haL)⟩
      ⟨(chowUpperNeighbor s F).subset_ground hb.1, fun hbL ↦ hb.2 (F.carrier.loops_subset hbL)⟩,
      sub_self, mul_zero]
  rw [chowBetaClass_def, chowBetaClass_def, ← map_sub, chowIncidenceForm_eq_sum,
    chowIncidenceForm_eq_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    map_sum, Finset.mul_sum] at hrel
  let S₁ := Finset.univ.filter fun G : M.ProperFlat ↦
    chowLowerNeighbor s F < G.carrier ∧ G < F ∧ a ∈ (G : Set α)
  let S₂ := Finset.univ.filter fun G : M.ProperFlat ↦
    F < G ∧ G.carrier < chowUpperNeighbor s F ∧ b ∉ (G : Set α)
  have hterm : ∀ G : M.ProperFlat,
      chowFlagMonomial R M s * Ideal.Quotient.mk (chowIdeal R M)
        ((if a ∈ (G.carrier : Set α) then MvPolynomial.X G else 0) -
          (if b ∈ (G.carrier : Set α) then MvPolynomial.X G else 0)) =
      if G = F ∨ G ∈ S₁ ∪ S₂ then chowFlagMonomial R M s * chowFlatClass R M G else 0 := fun G ↦ by
    rw [show Ideal.Quotient.mk (chowIdeal R M)
        ((if a ∈ (G.carrier : Set α) then MvPolynomial.X G else 0) -
          (if b ∈ (G.carrier : Set α) then MvPolynomial.X G else 0)) =
        ((if a ∈ (G : Set α) then (1 : R) else 0) -
          (if b ∈ (G : Set α) then (1 : R) else 0)) • chowFlatClass R M G by
      by_cases haG : a ∈ (G : Set α) <;> by_cases hbG : b ∈ (G : Set α) <;>
        simp [haG, hbG, chowFlatClass_def]]
    by_cases hcomp : ∀ H ∈ s, H ≤ G ∨ G ≤ H
    · rcases (hcomp F hFs).imp eq_or_lt_of_le eq_or_lt_of_le with
        (rfl | hFG) | (rfl | hGF)
      · simp [ha.1, hb.2]
      · have haG : a ∈ (G : Set α) := hFG.le ha.1
        have hG₁ : G ∉ S₁ := fun hm ↦ not_lt_of_gt hFG (Finset.mem_filter.mp hm).2.2.1
        by_cases hup : G.carrier < chowUpperNeighbor s F
        · by_cases hbG : b ∈ (G : Set α)
          · simp [hFG.ne', hG₁, show G ∉ S₂ from fun hm ↦ (Finset.mem_filter.mp hm).2.2.2 hbG,
              haG, hbG]
          · simp [show G ∈ S₂ from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFG, hup, hbG⟩,
              haG, hbG]
        · have hbG : b ∈ (G : Set α) := by
            rcases (lt_chowUpperNeighbor_of_isChain hs F).2 with htop | ⟨H₁, hH₁s, _, hup_eq⟩
            · exact absurd (htop ▸ G.lt_top) hup
            · exact (show chowUpperNeighbor s F ≤ G.carrier by
                rw [hup_eq, ProperFlat.carrier_le_carrier]
                exact (hcomp H₁ hH₁s).elim id fun hge ↦
                  (eq_of_le_of_not_lt hge fun hlt ↦ hup (hup_eq ▸ hlt)).symm.le) hb.1
          simp [hFG.ne', hG₁, show G ∉ S₂ from fun hm ↦ hup (Finset.mem_filter.mp hm).2.2.1,
            haG, hbG]
      · simp [ha.1, hb.2]
      · have hbG : b ∉ (G : Set α) := fun h ↦ hb.2 (hGF.le h)
        have hG₂ : G ∉ S₂ := fun hm ↦ not_lt_of_gt hGF (Finset.mem_filter.mp hm).2.1
        by_cases hlow : chowLowerNeighbor s F < G.carrier
        · by_cases haG : a ∈ (G : Set α)
          · simp [show G ∈ S₁ from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow, hGF, haG⟩,
              haG, hbG]
          · simp [hGF.ne, show G ∉ S₁ from fun hm ↦ haG (Finset.mem_filter.mp hm).2.2.2,
              hG₂, haG, hbG]
        · have haG : a ∉ (G : Set α) := fun h ↦ ha.2 <| by
            rcases (chowLowerNeighbor_lt_of_isChain hs F).2 with hbot | ⟨H₀, hH₀s, _, hlow_eq⟩
            · exact absurd (hbot ▸ G.bot_lt) hlow
            · exact (show G.carrier ≤ chowLowerNeighbor s F by
                rw [hlow_eq, ProperFlat.carrier_le_carrier]
                exact (hcomp H₀ hH₀s).elim
                  (fun hle ↦ (eq_of_le_of_not_lt hle fun hlt ↦ hlow (hlow_eq ▸ hlt)).symm.le) id) h
          simp [hGF.ne, show G ∉ S₁ from fun hm ↦ hlow (Finset.mem_filter.mp hm).2.1,
            hG₂, haG, hbG]
    · push Not at hcomp; obtain ⟨H, hHs, hn1, hn2⟩ := hcomp
      have hG₁ : G ∉ S₁ := fun hm ↦ let hm' := (Finset.mem_filter.mp hm).2
        ((isChain_insert_of_between_lower hs hFs hm'.1 hm'.2.1).2.total
          (mem_insert_of_mem _ hHs) (mem_insert G s)).elim hn1 hn2
      have hG₂ : G ∉ S₂ := fun hm ↦ let hm' := (Finset.mem_filter.mp hm).2
        ((isChain_insert_of_between_upper hs hFs hm'.1 hm'.2.1).2.total
          (mem_insert_of_mem _ hHs) (mem_insert G s)).elim hn1 hn2
      have hvan : chowFlagMonomial R M s * chowFlatClass R M G = 0 := by
        rw [chowFlagMonomial_def, ← Finset.insert_erase hHs,
          Finset.prod_insert (Finset.notMem_erase H s), mul_right_comm,
          chowFlatClass_mul_eq_zero_of_areIncomparableFlats R ⟨hn1, hn2⟩, zero_mul]
      rw [mul_smul_comm, hvan, smul_zero]
      simp [show G ≠ F from fun hEq ↦ (hs.total hHs (hEq ▸ hFs)).elim hn1 (hEq ▸ hn2), hG₁, hG₂]
  rw [Finset.sum_congr rfl fun G _ ↦ hterm G, ← Finset.sum_filter,
    show Finset.univ.filter (fun G ↦ G = F ∨ G ∈ S₁ ∪ S₂) = insert F (S₁ ∪ S₂) by ext G; simp,
    Finset.sum_insert (by simp [S₁, S₂]),
    Finset.sum_union (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      lt_asymm (Finset.mem_filter.mp h₁).2.2.1 (Finset.mem_filter.mp h₂).2.1)] at hrel
  rw [show S₁ = Finset.univ.filter (fun G : M.ProperFlat ↦
      chowLowerNeighbor s F < G.carrier ∧ G < F ∧ a ∈ (G : Set α)) by ext G; simp [S₁],
    show S₂ = Finset.univ.filter (fun G : M.ProperFlat ↦
      F < G ∧ G.carrier < chowUpperNeighbor s F ∧ b ∉ (G : Set α)) by ext G; simp [S₂]] at hrel
  linear_combination hrel
end FlagRefinement
section SpanningAndVanishing
variable {α : Type*} (R : Type*) [CommRing R]
private lemma mk_monomial_mem_span_flagMonomials {M : Matroid α} [M.Finite] (k : ℕ) :
    ∀ (e : ℕ) {d : M.ProperFlat →₀ ℕ}, d.degree = k → k - d.support.card = e →
      Ideal.Quotient.mk (chowIdeal R M) (MvPolynomial.monomial d 1) ∈
        Submodule.span R {x : ChowRing R M | ∃ s : Finset M.ProperFlat,
          IsChain (· ≤ ·) (s : Set M.ProperFlat) ∧ s.card = k ∧ x = chowFlagMonomial R M s} := by
  classical
  have := Fintype.ofFinite M.ProperFlat
  have hmk_sqfree : ∀ {d : M.ProperFlat →₀ ℕ}, (∀ H, d H ≤ 1) →
      Ideal.Quotient.mk (chowIdeal R M) (MvPolynomial.monomial d 1) =
        chowFlagMonomial R M d.support := fun hle ↦ by
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod, map_prod,
      chowFlagMonomial_def]
    exact Finset.prod_congr rfl fun H hH ↦ by
      rw [le_antisymm (hle H) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hH)), pow_one,
        chowFlatClass_def]
  intro e; induction e with
  | zero =>
    intro d hdeg hex; by_cases hch : IsChain (· ≤ ·) (d.support : Set M.ProperFlat)
    · have hle_one : ∀ H : M.ProperFlat, d H ≤ 1 := by
        by_contra! hgt; obtain ⟨F, hFgt⟩ := hgt
        have hgt_sum : d.support.card < d.degree := by
          rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
          exact Finset.sum_lt_sum (fun H hH ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hH))
            ⟨F, Finsupp.mem_support_iff.mpr (by omega), hFgt⟩
        omega
      have hge_sum : d.support.card ≤ d.degree := by
        rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun H hH ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hH)
      rw [hmk_sqfree hle_one]; exact Submodule.subset_span ⟨d.support, hch, by omega, rfl⟩
    · rw [chowMonomial_eq_zero_of_not_isChain_support R 1 hch]; exact Submodule.zero_mem _
  | succ e ih =>
    intro d hdeg hex; by_cases hch : IsChain (· ≤ ·) (d.support : Set M.ProperFlat)
    · obtain ⟨F, hFs, hF2⟩ : ∃ F ∈ d.support, 2 ≤ d F := by
        by_contra! hle
        have hle_sum : d.degree ≤ d.support.card := by
          rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun H hH ↦ Nat.le_of_lt_succ (hle H hH)
        omega
      let s := d.support
      obtain ⟨a, ha⟩ := exists_of_ssubset
        (show (chowLowerNeighbor s F : Set α) ⊂ F from (chowLowerNeighbor_lt_of_isChain hch F).1)
      obtain ⟨b, hb⟩ := exists_of_ssubset
        (show (F : Set α) ⊂ chowUpperNeighbor s F from (lt_chowUpperNeighbor_of_isChain hch F).1)
      let s_ind : M.ProperFlat →₀ ℕ := ∑ H ∈ s, Finsupp.single H 1
      let r : M.ProperFlat →₀ ℕ := d - (s_ind + Finsupp.single F 1)
      have hs_ind : ∀ H : M.ProperFlat, s_ind H = if H ∈ s then 1 else 0 := fun H ↦ by
        simp [s_ind, Finsupp.single_apply]
      have hdr : d = r + (s_ind + Finsupp.single F 1) := by
        ext H; simp only [r, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, hs_ind]
        by_cases hHF : H = F
        · subst hHF; rw [ite_eq_left hFs, Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hHF]
          by_cases hHs : H ∈ s
          · have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hHs)
            rw [ite_eq_left hHs]; omega
          · rw [ite_eq_right hHs, Finsupp.notMem_support_iff.mp hHs]; omega
      have hmk_s : Ideal.Quotient.mk (chowIdeal R M) (MvPolynomial.monomial s_ind 1) =
          chowFlagMonomial R M s := by
        rw [hmk_sqfree (fun H ↦ by rw [hs_ind]; split_ifs <;> omega),
          show s_ind.support = s by ext H; simp [Finsupp.mem_support_iff, hs_ind]]
      have hmon_prod : ∀ G : M.ProperFlat,
          Ideal.Quotient.mk (chowIdeal R M) (MvPolynomial.monomial r 1) *
            (chowFlagMonomial R M s * chowFlatClass R M G) =
            Ideal.Quotient.mk (chowIdeal R M)
              (MvPolynomial.monomial (r + (s_ind + Finsupp.single G 1)) 1) := fun G ↦ by
        rw [show MvPolynomial.monomial (r + (s_ind + Finsupp.single G 1)) (1 : R) =
          MvPolynomial.monomial r 1 * (MvPolynomial.monomial s_ind 1 * MvPolynomial.X G) by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
              MvPolynomial.monomial_mul_monomial, one_mul, one_mul],
          map_mul, map_mul, hmk_s, ← chowFlatClass_def]
      let W := Submodule.span R {x : ChowRing R M | ∃ t : Finset M.ProperFlat,
        IsChain (· ≤ ·) (t : Set M.ProperFlat) ∧ t.card = k ∧ x = chowFlagMonomial R M t}
      rw [hdr, ← hmon_prod F,
        chowFlagMonomial_mul_chowFlatClass_eq R hch hFs ⟨ha.1, ha.2⟩ ⟨hb.1, hb.2⟩,
        mul_sub, mul_neg (Ideal.Quotient.mk (chowIdeal R M) (MvPolynomial.monomial r 1)),
        Finset.mul_sum, Finset.mul_sum]
      have hrefine : ∀ G : M.ProperFlat, G ∉ s →
          Ideal.Quotient.mk (chowIdeal R M) (MvPolynomial.monomial r 1) *
            (chowFlagMonomial R M s * chowFlatClass R M G) ∈ W := fun G hGs ↦ by
        let d' : M.ProperFlat →₀ ℕ := r + (s_ind + Finsupp.single G 1)
        have hd_deg : d.degree = r.degree + (s_ind.degree + 1) := by
          conv_lhs => rw [hdr]; rw [map_add, map_add, Finsupp.degree_single]
        have hd'_supp : d'.support = insert G s := by
          ext H; simp only [d', Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
            hs_ind, Finsupp.single_apply, Finset.mem_insert]
          by_cases hHG : H = G
          · subst hHG; simp [hGs]
          · by_cases hHs : H ∈ s
            · simp [hHG, Ne.symm hHG, hHs]
            · simp [hHG, Ne.symm hHG, hHs, r, hs_ind, Finsupp.notMem_support_iff.mp hHs]
        rw [hmon_prod G]
        exact ih (by rw [map_add, map_add, Finsupp.degree_single]; omega) (by
          rw [hd'_supp, Finset.card_insert_of_notMem hGs]
          change k - (d.support.card + 1) = e; omega)
      exact Submodule.sub_mem W
        (Submodule.neg_mem W <| Submodule.sum_mem W fun G hG ↦ hrefine G <|
          (isChain_insert_of_between_lower hch hFs (Finset.mem_filter.mp hG).2.1
            (Finset.mem_filter.mp hG).2.2.1).1)
        (Submodule.sum_mem W fun G hG ↦ hrefine G <|
          (isChain_insert_of_between_upper hch hFs (Finset.mem_filter.mp hG).2.1
            (Finset.mem_filter.mp hG).2.2.1).1)
    · rw [chowMonomial_eq_zero_of_not_isChain_support R 1 hch]; exact Submodule.zero_mem _

/-- **Squarefree Flag Spanning**: every graded piece `chowPiece R M k` is spanned over `R` by
squarefree flag monomials `chowFlagMonomial R M s` over chains `s` of cardinality `k`. -/
theorem chowPiece_eq_span_flagMonomials (M : Matroid α) [M.Finite] (k : ℕ) :
    chowPiece R M k = Submodule.span R {x : ChowRing R M | ∃ s : Finset M.ProperFlat,
      IsChain (· ≤ ·) (s : Set M.ProperFlat) ∧ s.card = k ∧ x = chowFlagMonomial R M s} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨s, _, hcard, hEq⟩ ↦
    hEq ▸ hcard ▸ chowFlagMonomial_mem_chowPiece R M s)
  have hspan : MvPolynomial.homogeneousSubmodule M.ProperFlat R k =
      Submodule.span R ((fun d : M.ProperFlat →₀ ℕ ↦ MvPolynomial.monomial d (1 : R)) ''
        {d | d.degree = k}) := by
    rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
      AddMonoidAlgebra.supported_eq_span_single]; rfl
  rw [chowPiece_def, TauCeti.GradedAlgebra.quotientPiece_le_iff_of_eq_span _ (chowIdeal R M) hspan]
  rintro _ ⟨d, hd, rfl⟩; exact mk_monomial_mem_span_flagMonomials R k (k - d.support.card) hd rfl

/-- **Top-Degree Vanishing (Rank Zero)**: if `M.rank = 0`, `chowPiece R M k = ⊥` for `1 ≤ k`. -/
theorem chowPiece_eq_bot_of_rank_eq_zero {M : Matroid α} [M.Finite] (hr : M.rank = 0) {k : ℕ}
    (hk : 1 ≤ k) : chowPiece R M k = ⊥ := by
  have : IsEmpty M.ProperFlat := ProperFlat.isEmpty_of_rank_le_one (by omega)
  rw [chowPiece_eq_span_flagMonomials, Submodule.span_eq_bot]; rintro _ ⟨s, _, rfl, rfl⟩
  have := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty s); omega

/-- **Top-Degree Vanishing**: for `1 ≤ M.rank`, `chowPiece R M k = ⊥` whenever `M.rank ≤ k`. -/
theorem chowPiece_eq_bot_of_rank_le {M : Matroid α} [M.Finite] (hr : 1 ≤ M.rank) {k : ℕ}
    (hk : M.rank ≤ k) : chowPiece R M k = ⊥ := by classical
  rw [chowPiece_eq_span_flagMonomials, Submodule.span_eq_bot]; rintro _ ⟨s, hs, rfl, rfl⟩
  have hinj : Set.InjOn (fun F : M.ProperFlat ↦ M.rk (F : Set α)) (s : Set M.ProperFlat) := by
    intro F₁ hF₁ F₂ hF₂ hEq; rcases hs.total hF₁ hF₂ with hle | hle
    · exact eq_of_le_of_not_lt hle fun hlt ↦ (ProperFlat.rk_lt_rk_of_lt hlt).ne hEq
    · exact (eq_of_le_of_not_lt hle fun hlt ↦ (ProperFlat.rk_lt_rk_of_lt hlt).ne hEq.symm).symm
  have hle_card : s.card ≤ (Finset.Ico 1 M.rank).card := (Finset.card_image_of_injOn hinj).symm ▸
    Finset.card_le_card fun _ hj ↦ let ⟨F, _, hF⟩ := Finset.mem_image.mp hj
      hF ▸ Finset.mem_Ico.mpr ⟨F.one_le_rk, F.rk_lt_rank⟩
  rw [Nat.card_Ico] at hle_card; omega

/-- The formal top piece `chowPiece R M (M.rank - 1)` is spanned by maximal-flag monomials. -/
theorem chowPiece_sub_one_eq_span_maximalFlags (M : Matroid α) [M.Finite] :
    chowPiece R M (M.rank - 1) = Submodule.span R {x : ChowRing R M | ∃ s : Finset M.ProperFlat,
      IsChain (· ≤ ·) (s : Set M.ProperFlat) ∧ s.card = M.rank - 1 ∧
        x = chowFlagMonomial R M s} := chowPiece_eq_span_flagMonomials R M (M.rank - 1)

/-- When `M.rank ≤ 1`, `ChowRing R M` is canonically isomorphic as an `R`-algebra to `R`. -/
noncomputable def chowRingAlgEquivOfRankLeOne {M : Matroid α} [M.Finite] (hr : M.rank ≤ 1) :
    ChowRing R M ≃ₐ[R] R := by
  have : IsEmpty M.ProperFlat := ProperFlat.isEmpty_of_rank_le_one hr
  have hbot : chowIdeal R M = ⊥ := eq_bot_iff.mpr fun p hp ↦ by
    have hpC : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := MvPolynomial.eq_C_of_isEmpty p
    rw [hpC, constantCoeff_eq_zero_of_mem_chowIdeal R hp, map_zero]; exact Submodule.zero_mem ⊥
  exact (Ideal.quotientEquivAlgOfEq R hbot).trans
    ((AlgEquiv.quotientBot R (MvPolynomial M.ProperFlat R)).trans
      (MvPolynomial.isEmptyAlgEquiv R M.ProperFlat))

/-- Forward evaluation of `chowRingAlgEquivOfRankLeOne` on `algebraMap R (ChowRing R M) r`. -/
lemma chowRingAlgEquivOfRankLeOne_algebraMap {M : Matroid α} [M.Finite] (hr : M.rank ≤ 1)
    (r : R) : chowRingAlgEquivOfRankLeOne R hr (algebraMap R (ChowRing R M) r) = r :=
  (chowRingAlgEquivOfRankLeOne R hr).commutes r

/-- Forward evaluation of `chowRingAlgEquivOfRankLeOne` on a quotient class `mk p`. -/
@[simp] lemma chowRingAlgEquivOfRankLeOne_mk {M : Matroid α} [M.Finite] (hr : M.rank ≤ 1)
    (p : MvPolynomial M.ProperFlat R) :
    chowRingAlgEquivOfRankLeOne R hr (Ideal.Quotient.mk (chowIdeal R M) p) =
      MvPolynomial.constantCoeff p := by
  have : IsEmpty M.ProperFlat := ProperFlat.isEmpty_of_rank_le_one hr
  conv_lhs => rw [MvPolynomial.eq_C_of_isEmpty p, ← MvPolynomial.algebraMap_eq]
  exact chowRingAlgEquivOfRankLeOne_algebraMap R hr _

/-- Inverse evaluation of `chowRingAlgEquivOfRankLeOne` on a scalar `r : R`. -/
@[simp] lemma chowRingAlgEquivOfRankLeOne_symm_apply {M : Matroid α} [M.Finite] (hr : M.rank ≤ 1)
    (r : R) : (chowRingAlgEquivOfRankLeOne R hr).symm r = algebraMap R (ChowRing R M) r :=
  (chowRingAlgEquivOfRankLeOne R hr).symm.commutes r
end SpanningAndVanishing
section RankTwo
variable {α : Type*}
private lemma rk_eq_one_of_rk2 {M : Matroid α} [RankFinite M] (hr : M.rank = 2)
    (P : M.ProperFlat) : M.rk (P : Set α) = 1 := by have := P.one_le_rk; have := P.rk_lt_rank; omega

/-- In rank `2`, the closure of any nonloop `{e}` is a proper flat (`⊥ < cl {e} < ⊤`). -/
lemma properFlat_of_nonloop_of_rank_eq_two {M : Matroid α}
    (hr : M.rank = 2) {e : α} (he : e ∈ M.E \ M.loops) :
    ⊥ < Flat.ofClosure M {e} ∧ Flat.ofClosure M {e} < ⊤ := by
  have hnl : M.IsNonloop e := isNonloop_iff_mem_compl_loops.mpr he
  refine ⟨show M.loops ⊂ M.closure {e} from ssubset_of_subset_of_ne
      (M.closure_subset_closure (empty_subset _)) fun hEq ↦ he.2 (hEq ▸ M.mem_closure_self e he.1),
    show M.closure {e} ⊂ M.E from ssubset_of_subset_of_ne (M.closure_subset_ground _) fun hEq ↦ ?_⟩
  have hrk : M.rk (M.closure {e}) = M.rank := by rw [hEq, rk_ground]
  rw [rk_closure_eq, hnl.indep.rk_eq_ncard, ncard_singleton] at hrk; omega

private lemma eq_ofClosure_of_mem_of_rank_eq_two {M : Matroid α} [RankFinite M] (hr : M.rank = 2)
    {P : M.ProperFlat} {e : α} (heP : e ∈ (P : Set α)) (he : e ∈ M.E \ M.loops) :
    P = ⟨Flat.ofClosure M {e}, (properFlat_of_nonloop_of_rank_eq_two hr he).1,
      (properFlat_of_nonloop_of_rank_eq_two hr he).2⟩ := by
  refine (eq_of_le_of_not_lt (show (⟨Flat.ofClosure M {e}, _, _⟩ : M.ProperFlat) ≤ P by
    change M.closure {e} ⊆ (P.carrier : Set α)
    rw [← P.carrier.closure_coe]; exact M.closure_subset_closure (singleton_subset_iff.mpr heP))
    fun hlt ↦ ?_).symm
  have hrk := ProperFlat.rk_lt_rk_of_lt hlt; rw [rk_eq_one_of_rk2 hr, rk_eq_one_of_rk2 hr] at hrk
  omega

/-- In rank `2`, the incidence linear form of a nonloop `e` is the single variable `X (cl {e})`. -/
lemma chowIncidenceForm_eq_X_of_rank_eq_two (R : Type*) [CommSemiring R] {M : Matroid α}
    [M.Finite] (hr : M.rank = 2) {e : α} (he : e ∈ M.E \ M.loops) :
    chowIncidenceForm R M e = MvPolynomial.X ⟨Flat.ofClosure M {e},
      (properFlat_of_nonloop_of_rank_eq_two hr he).1,
      (properFlat_of_nonloop_of_rank_eq_two hr he).2⟩ := by classical
  have := Fintype.ofFinite M.ProperFlat
  let Pe : M.ProperFlat := ⟨Flat.ofClosure M {e},
    (properFlat_of_nonloop_of_rank_eq_two hr he).1, (properFlat_of_nonloop_of_rank_eq_two hr he).2⟩
  rw [chowIncidenceForm_eq_sum, show (Finset.univ.filter fun P : M.ProperFlat ↦
      e ∈ (P.carrier : Set α)) = {Pe} by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun heP ↦ eq_ofClosure_of_mem_of_rank_eq_two hr heP he,
      fun hEq ↦ hEq ▸ M.mem_closure_self e he.1⟩, Finset.sum_singleton]

/-- In any matroid `M` of rank `2`, there exist at least two distinct proper flats (atoms). -/
theorem exists_pair_ne_properFlat_of_rank_eq_two {M : Matroid α} (hr : M.rank = 2) :
    ∃ P Q : M.ProperFlat, P ≠ Q := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.mp (hB.ncard_eq_rank.trans hr)
  have ha_nl : a ∈ M.E \ M.loops := ⟨hB.subset_ground (mem_insert a _), (indep_singleton.mp
    (hB.indep.subset (singleton_subset_iff.mpr (mem_insert a _)))).not_isLoop⟩
  have hb_nl : b ∈ M.E \ M.loops := ⟨hB.subset_ground (mem_insert_of_mem a (mem_singleton b)),
    (indep_singleton.mp (hB.indep.subset
      (singleton_subset_iff.mpr (mem_insert_of_mem a (mem_singleton b))))).not_isLoop⟩
  refine ⟨⟨Flat.ofClosure M {a}, (properFlat_of_nonloop_of_rank_eq_two hr ha_nl).1,
      (properFlat_of_nonloop_of_rank_eq_two hr ha_nl).2⟩,
    ⟨Flat.ofClosure M {b}, (properFlat_of_nonloop_of_rank_eq_two hr hb_nl).1,
      (properFlat_of_nonloop_of_rank_eq_two hr hb_nl).2⟩, fun hEq ↦ ?_⟩
  have hset : M.closure {a} = M.closure {b} := congrArg (fun P : M.ProperFlat ↦ (P : Set α)) hEq
  exact ((indep_singleton.mpr (isNonloop_iff_mem_compl_loops.mpr ha_nl)).insert_indep_iff_of_notMem
    (mem_singleton_iff.not.mpr hab.symm) |>.mp (pair_comm a b ▸ hB.indep)).2
    (hset.symm ▸ M.mem_closure_self b hb_nl.1)

/-- In a finite matroid `M` of rank `2`, all proper-flat Chow classes `chowFlatClass R M P` are
equal to one another. -/
theorem chowFlatClass_eq_of_rank_eq_two (R : Type*) [CommRing R] {M : Matroid α} [M.Finite]
    (hr : M.rank = 2) (P Q : M.ProperFlat) : chowFlatClass R M P = chowFlatClass R M Q := by
  obtain ⟨e₁, he₁P, he₁_nl⟩ := P.exists_mem_sdiff_loops
  obtain ⟨e₂, he₂Q, he₂_nl⟩ := Q.exists_mem_sdiff_loops
  have hX : ∀ (A : M.ProperFlat) (e : α) (heA : e ∈ (A : Set α)) (he : e ∈ M.E \ M.loops),
      chowFlatClass R M A = chowBetaClass R M e := fun A e heA he ↦ by
    rw [chowBetaClass_def, chowIncidenceForm_eq_X_of_rank_eq_two R hr he,
      ← eq_ofClosure_of_mem_of_rank_eq_two hr heA he, chowFlatClass_def]
  rw [hX P e₁ he₁P he₁_nl, hX Q e₂ he₂Q he₂_nl, chowBetaClass_eq_of_mem_sdiff_loops R he₁_nl he₂_nl]

/-- In a finite matroid `M` of rank `2`, $\bar{x}_P \bar{x}_Q = 0$ for all `P, Q : M.ProperFlat`. -/
theorem chowFlatClass_mul_eq_zero_of_rank_eq_two (R : Type*) [CommRing R] {M : Matroid α}
    [M.Finite] (hr : M.rank = 2) (P Q : M.ProperFlat) :
    chowFlatClass R M P * chowFlatClass R M Q = 0 := by
  obtain ⟨P₁, P₂, hne⟩ := exists_pair_ne_properFlat_of_rank_eq_two hr
  have hnot_lt : ∀ A B : M.ProperFlat, ¬ A < B := fun A B hlt ↦ by
    have := ProperFlat.rk_lt_rk_of_lt hlt; rw [rk_eq_one_of_rk2 hr, rk_eq_one_of_rk2 hr] at this
    omega
  rw [chowFlatClass_eq_of_rank_eq_two R hr P P₁, chowFlatClass_eq_of_rank_eq_two R hr Q P₂]
  exact chowFlatClass_mul_eq_zero_of_areIncomparableFlats R
    ⟨fun hle ↦ hne (eq_of_le_of_not_lt hle (hnot_lt P₁ P₂)),
      fun hge ↦ hne (eq_of_le_of_not_lt hge (hnot_lt P₂ P₁)).symm⟩

/-- In rank `2`, $\alpha_M = (|\mathcal{L}^*(M)| - 1) \cdot \bar{x}_{P_0}$ for every atom `P₀`. -/
theorem bergmanAlphaClass_eq_nsmul_of_rank_eq_two (R : Type*) [CommRing R] {M : Matroid α}
    [M.Finite] [Fintype M.ProperFlat] (hr : M.rank = 2) (P₀ : M.ProperFlat) :
    bergmanAlphaClass R M = (Fintype.card M.ProperFlat - 1) • chowFlatClass R M P₀ := by
  obtain ⟨e, _, he_nl⟩ := P₀.exists_mem_sdiff_loops
  have hbeta : bergmanBetaClass R M = chowFlatClass R M P₀ := by
    rw [← chowBetaClass_eq_bergmanBetaClass R he_nl, chowBetaClass_def,
      chowIncidenceForm_eq_X_of_rank_eq_two R hr he_nl, ← chowFlatClass_def]
    exact chowFlatClass_eq_of_rank_eq_two R hr _ P₀
  have hsum := bergmanBetaClass_add_bergmanAlphaClass R ⟨e, he_nl⟩
  rw [show (Set.toFinite (Set.univ : Set M.ProperFlat)).toFinset = Finset.univ by ext P; simp,
    Finset.sum_congr rfl fun P _ ↦ chowFlatClass_eq_of_rank_eq_two R hr P P₀,
    Finset.sum_const, Finset.card_univ, hbeta] at hsum
  have hcard : 1 ≤ Fintype.card M.ProperFlat := Fintype.card_pos_iff.mpr ⟨P₀⟩
  exact add_left_cancel (hsum.trans <| by
    conv_lhs => rw [show Fintype.card M.ProperFlat = 1 + (Fintype.card M.ProperFlat - 1) by omega]
    rw [add_nsmul, one_nsmul])

/-- Explicit `R`-algebra isomorphism $A^*(M; R) \xrightarrow{\sim} R[X] / (X^2)$ when
`M.rank = 2`. -/
noncomputable def chowRingAlgEquivQuotientXSqOfRankTwo (R : Type*) [CommRing R] {M : Matroid α}
    [M.Finite] (hr : M.rank = 2) :
    ChowRing R M ≃ₐ[R] R[X] ⧸ Ideal.span {(Polynomial.X : R[X]) ^ 2} := by
  let P₀ : M.ProperFlat := (exists_pair_ne_properFlat_of_rank_eq_two hr).choose
  let I₂ : Ideal R[X] := Ideal.span {(Polynomial.X : R[X]) ^ 2}
  let xBar : R[X] ⧸ I₂ := Ideal.Quotient.mk I₂ Polynomial.X
  have hxBar_sq : xBar * xBar = 0 := by
    change Ideal.Quotient.mk I₂ Polynomial.X * Ideal.Quotient.mk I₂ Polynomial.X = 0
    rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  let φ0 : MvPolynomial M.ProperFlat R →ₐ[R] R[X] ⧸ I₂ := MvPolynomial.aeval fun _ ↦ xBar
  let fwd : ChowRing R M →ₐ[R] R[X] ⧸ I₂ := Ideal.Quotient.liftₐ (chowIdeal R M) φ0 fun p hp ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hp
    have hu0 : φ0 u = 0 := Submodule.span_induction
      (by rintro _ ⟨_, _, _, rfl⟩; simp [φ0, hxBar_sq])
      (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hu
    have hv0 : φ0 v = 0 := Submodule.span_induction (by
        rintro _ ⟨e₁, he₁, e₂, he₂, rfl⟩; rw [map_sub, chowIncidenceForm_eq_X_of_rank_eq_two R hr
          he₁, chowIncidenceForm_eq_X_of_rank_eq_two R hr he₂]; simp [φ0])
      (by simp) (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hv
    simp [hu0, hv0]
  let ψ0 : R[X] →ₐ[R] ChowRing R M := Polynomial.aeval (chowFlatClass R M P₀)
  let bwd : R[X] ⧸ I₂ →ₐ[R] ChowRing R M := Ideal.Quotient.liftₐ I₂ ψ0 fun q hq ↦ by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hq
    rw [map_mul, sq, map_mul, show ψ0 Polynomial.X = chowFlatClass R M P₀ from Polynomial.aeval_X _,
      chowFlatClass_mul_eq_zero_of_rank_eq_two R hr P₀ P₀, zero_mul]
  exact AlgEquiv.ofAlgHom fwd bwd
    (Ideal.Quotient.algHom_ext R <| Polynomial.algHom_ext <| by
      change fwd (bwd xBar) = xBar
      rw [show bwd xBar = chowFlatClass R M P₀ from Polynomial.aeval_X _]
      exact MvPolynomial.aeval_X _ P₀)
    (Ideal.Quotient.algHom_ext R <| MvPolynomial.algHom_ext fun P ↦ by
      change bwd (fwd (chowFlatClass R M P)) = chowFlatClass R M P
      rw [show fwd (chowFlatClass R M P) = xBar from MvPolynomial.aeval_X _ P,
        show bwd xBar = chowFlatClass R M P₀ from Polynomial.aeval_X _]
      exact chowFlatClass_eq_of_rank_eq_two R hr P₀ P)

/-- Forward image of any flat class `chowFlatClass R M P` under
`chowRingAlgEquivQuotientXSqOfRankTwo`. -/
@[simp] lemma chowRingAlgEquivQuotientXSqOfRankTwo_chowFlatClass (R : Type*) [CommRing R]
    {M : Matroid α} [M.Finite] (hr : M.rank = 2) (P : M.ProperFlat) :
    chowRingAlgEquivQuotientXSqOfRankTwo R hr (chowFlatClass R M P) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ 2}) Polynomial.X :=
  MvPolynomial.aeval_X _ P

/-- Forward image of `bergmanBetaClass R M` under `chowRingAlgEquivQuotientXSqOfRankTwo`. -/
@[simp] lemma chowRingAlgEquivQuotientXSqOfRankTwo_bergmanBetaClass (R : Type*) [CommRing R]
    {M : Matroid α} [M.Finite] (hr : M.rank = 2) :
    chowRingAlgEquivQuotientXSqOfRankTwo R hr (bergmanBetaClass R M) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ 2}) Polynomial.X := by
  let P₀ : M.ProperFlat := (exists_pair_ne_properFlat_of_rank_eq_two hr).choose
  obtain ⟨e, _, he_nl⟩ := P₀.exists_mem_sdiff_loops
  rw [← chowBetaClass_eq_bergmanBetaClass R he_nl, chowBetaClass_def,
    chowIncidenceForm_eq_X_of_rank_eq_two R hr he_nl, ← chowFlatClass_def]
  exact chowRingAlgEquivQuotientXSqOfRankTwo_chowFlatClass R hr _

/-- Inverse image of $\bar{X}$ under `chowRingAlgEquivQuotientXSqOfRankTwo`. -/
@[simp] lemma chowRingAlgEquivQuotientXSqOfRankTwo_symm_mk_X (R : Type*) [CommRing R]
    {M : Matroid α} [M.Finite] (hr : M.rank = 2) :
    (chowRingAlgEquivQuotientXSqOfRankTwo R hr).symm
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ 2}) Polynomial.X) =
      bergmanBetaClass R M :=
  (chowRingAlgEquivQuotientXSqOfRankTwo_bergmanBetaClass R hr) ▸
    (chowRingAlgEquivQuotientXSqOfRankTwo R hr).symm_apply_apply _

/-- In rank `2`, `(chowRingAlgEquivQuotientXSqOfRankTwo R hr).symm` maps $\bar{X}$ to
`chowFlatClass R M P` for every atom `P : M.ProperFlat`. -/
theorem chowRingAlgEquivQuotientXSqOfRankTwo_symm_mk_X_eq_chowFlatClass (R : Type*) [CommRing R]
    {M : Matroid α} [M.Finite] (hr : M.rank = 2) (P : M.ProperFlat) :
    (chowRingAlgEquivQuotientXSqOfRankTwo R hr).symm
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : R[X]) ^ 2}) Polynomial.X) =
      chowFlatClass R M P :=
  (chowRingAlgEquivQuotientXSqOfRankTwo_chowFlatClass R hr P) ▸
    (chowRingAlgEquivQuotientXSqOfRankTwo R hr).symm_apply_apply _

/-- Degree-`1` coefficient functional on `R[X] ⧸ (X ^ 2)`. -/
noncomputable def coeffOneModXSq (R : Type*) [CommRing R] :
    (R[X] ⧸ Ideal.span {(Polynomial.X : R[X]) ^ 2}) →ₗ[R] R where
  toFun := Quot.lift (fun p : R[X] ↦ p.coeff 1) fun p q hpq ↦ sub_eq_zero.mp <|
    Polynomial.coeff_sub p q 1 ▸ (Polynomial.X_pow_dvd_iff.mp <|
      Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hpq)) 1 (by omega)
  map_add' x y := by obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨q, rfl⟩ :=
    Ideal.Quotient.mk_surjective y; exact Polynomial.coeff_add p q 1
  map_smul' r x := by obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x; exact
    AddMonoidAlgebra.coeff_smul_apply r p 1

/-- Explicit `R`-linear isomorphism $R \xrightarrow{\sim} A^1(M; R)$ when `M.rank = 2`, sending
$c \mapsto c \cdot \bar{x}_{P_0}$ (inverse sending every atom class $\bar{x}_P$ to `1`). -/
noncomputable def chowPieceOneLinearEquivOfRankTwo (R : Type*) [CommRing R] {M : Matroid α}
    [M.Finite] (hr : M.rank = 2) (P₀ : M.ProperFlat) : R ≃ₗ[R] chowPiece R M 1 where
  toFun c := ⟨c • chowFlatClass R M P₀,
    (chowPiece R M 1).smul_mem c (chowFlatClass_mem_chowPiece_one R M P₀)⟩
  map_add' c₁ c₂ := by ext; exact add_smul c₁ c₂ _
  map_smul' r c := by ext; exact mul_smul r c _
  invFun y := coeffOneModXSq R (chowRingAlgEquivQuotientXSqOfRankTwo R hr y.1)
  left_inv c := by
    dsimp only; rw [map_smul, chowRingAlgEquivQuotientXSqOfRankTwo_chowFlatClass, map_smul]
    change c • (Polynomial.X : R[X]).coeff 1 = c; simp
  right_inv := fun ⟨y, hy⟩ ↦ by
    have hy_span : y ∈ Submodule.span R {chowFlatClass R M P₀} := by
      rw [chowPiece_eq_span_flagMonomials] at hy
      refine Submodule.span_induction (fun _ ⟨s, _, hcard, hEq⟩ ↦ ?_) (Submodule.zero_mem _)
        (fun _ _ _ _ ↦ Submodule.add_mem _) (fun r _ _ ↦ Submodule.smul_mem _ r) hy
      obtain ⟨P, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [hEq, chowFlagMonomial_def, Finset.prod_singleton,
        chowFlatClass_eq_of_rank_eq_two R hr P P₀]
      exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy_span
    apply Subtype.ext; dsimp only
    rw [map_smul, chowRingAlgEquivQuotientXSqOfRankTwo_chowFlatClass, map_smul]
    change (c • (Polynomial.X : R[X]).coeff 1) • chowFlatClass R M P₀ = _; simp

/-- Coercion evaluation of `chowPieceOneLinearEquivOfRankTwo` on a scalar `c : R`. -/
@[simp] lemma coe_chowPieceOneLinearEquivOfRankTwo_apply (R : Type*) [CommRing R] {M : Matroid α}
    [M.Finite] (hr : M.rank = 2) (P₀ : M.ProperFlat) (c : R) :
    (chowPieceOneLinearEquivOfRankTwo R hr P₀ c : ChowRing R M) = c • chowFlatClass R M P₀ := rfl

/-- Inverse evaluation of `chowPieceOneLinearEquivOfRankTwo` on any atom class `chowFlatClass`. -/
@[simp] lemma chowPieceOneLinearEquivOfRankTwo_symm_chowFlatClass (R : Type*) [CommRing R]
    {M : Matroid α} [M.Finite] (hr : M.rank = 2) (P₀ P : M.ProperFlat) :
    (chowPieceOneLinearEquivOfRankTwo R hr P₀).symm
      ⟨chowFlatClass R M P, chowFlatClass_mem_chowPiece_one R M P⟩ = 1 := by
  rw [show (⟨chowFlatClass R M P, chowFlatClass_mem_chowPiece_one R M P⟩ : chowPiece R M 1) =
    chowPieceOneLinearEquivOfRankTwo R hr P₀ 1 by
      ext; exact (chowFlatClass_eq_of_rank_eq_two R hr P P₀).trans (one_smul _ _).symm,
    LinearEquiv.symm_apply_apply]
end RankTwo
end Matroid
