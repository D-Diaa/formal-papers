module

public import PaperLib.GroupTheory.Semigroup.PartitionIdempotent
public import PaperLib.GroupTheory.Semigroup.SingularSquare

/-!
# Non-Transversal Stratification, Ehresmann Projections, and $\mathcal{P}_X^{i, j}$

Formalizes the second half of Section `\label{sec:partition-idempotents}` of `PartitionMonoid.tex`
for `Semigroup.PartitionDiagram X`: non-transversal counts (`ntu`, `ntd`, `ntTotal`), the
stratification of `dClass X r` (`dNtu`, `dNtd`, `dNtuNtd`, `eNtuNtd`, `pNtu`) and nonemptiness of
every nonempty-index stratum, Ehresmann projections (`projOfSetoid`, `ehresmannD`, `ehresmannR`),
NT-reducing Ehresmann singular squares, and the regular $*$-submonoid `pijSubsemigroup X i j` with
its isomorphism `pijSubmonoidMulEquiv` onto `PartitionDiagram {x : X // x ≠ j}` (and
`pijFinMulEquiv` onto `PartitionDiagram (Fin n)`).

## Main declarations

- `Semigroup.PartitionDiagram.ntu`, `Semigroup.PartitionDiagram.ntd`,
  `Semigroup.PartitionDiagram.ntTotal`, `Semigroup.PartitionDiagram.ntu_add_rank`,
  `Semigroup.PartitionDiagram.ntd_add_rank`,
  `Semigroup.PartitionDiagram.ntu_eq_zero_iff_dom_eq_univ`,
  `Semigroup.PartitionDiagram.ntu_add_rank_eq_natCard_iff_ker_eq_bot`,
  `Semigroup.PartitionDiagram.ntu_eq_of_greenR`, `Semigroup.PartitionDiagram.ntd_eq_of_greenL`:
  non-transversal counts and `prop:partition-nt-strata`(1)-(3).
- `Semigroup.PartitionDiagram.dClass`, `Semigroup.PartitionDiagram.eClass`,
  `Semigroup.PartitionDiagram.pClass`, `Semigroup.PartitionDiagram.dNtu`,
  `Semigroup.PartitionDiagram.dNtd`, `Semigroup.PartitionDiagram.dNtuNtd`,
  `Semigroup.PartitionDiagram.eNtuNtd`, `Semigroup.PartitionDiagram.pNtu`,
  `Semigroup.PartitionDiagram.eNtuNtd_nonempty_fin`: `def:partition-stratification` and
  `prop:partition-nt-strata`(4).
- `Semigroup.PartitionDiagram.projOfSetoid`, `Semigroup.PartitionDiagram.ehresmannD`,
  `Semigroup.PartitionDiagram.ehresmannR`, `Semigroup.PartitionDiagram.projOfSetoid_mul`,
  `Semigroup.PartitionDiagram.ehresmannD_mul_self`,
  `Semigroup.PartitionDiagram.mul_ehresmannR_self`: `def:ehresmann-pij`(1)-(2) and
  `prop:ehresmann-pij`(1).
- `Semigroup.PartitionDiagram.ehresmann_isRLSingularSquareWith`,
  `Semigroup.PartitionDiagram.ehresmann_singularSquare_nt_lt`,
  `Semigroup.PartitionDiagram.ehresmann_canonical_isRL_and_isDUSingularSquareWith`:
  NT-reducing Ehresmann singular squares (`prop:ehresmann-pij`(2)).
- `Semigroup.PartitionDiagram.pijSubsemigroup`, `Semigroup.PartitionDiagram.pijOne`,
  `Semigroup.PartitionDiagram.pijSubmonoidMulEquiv`,
  `Semigroup.PartitionDiagram.pijFinMulEquiv`: `def:ehresmann-pij`(3) and `prop:ehresmann-pij`(3).
- `Semigroup.PartitionDiagram.exists_ehresmann_singularSquare_nt_lt_fin3`,
  `Semigroup.PartitionDiagram.exists_not_mem_pijSubsemigroup_fin3`: `[Nontrivial]` witnesses.
-/

@[expose] public section

universe u v

namespace Semigroup

namespace PartitionDiagram

/-! ### 1. Non-Transversal Counts and Identities (`prop:partition-nt-strata`(1)-(3)) -/

section NonTransversal

variable {X : Type u}

/-- The number of upper non-transversal blocks of `a : PartitionDiagram X`. -/
noncomputable def ntu (a : PartitionDiagram X) : ℕ :=
  Nat.card (Quotient (a.ker.comap (Subtype.val : (a.domᶜ : Set X) → X)))

lemma ntu_def (a : PartitionDiagram X) :
    a.ntu = Nat.card (Quotient (a.ker.comap (Subtype.val : (a.domᶜ : Set X) → X))) := rfl

/-- The number of lower non-transversal blocks of `a : PartitionDiagram X`. -/
noncomputable def ntd (a : PartitionDiagram X) : ℕ :=
  Nat.card (Quotient (a.coker.comap (Subtype.val : (a.codomᶜ : Set X) → X)))

lemma ntd_def (a : PartitionDiagram X) :
    a.ntd = Nat.card (Quotient (a.coker.comap (Subtype.val : (a.codomᶜ : Set X) → X))) := rfl

/-- Total non-transversal count $\mathrm{NT}(a) = \mathrm{NT}_u(a) + \mathrm{NT}_d(a)$. -/
noncomputable def ntTotal (a : PartitionDiagram X) : ℕ := a.ntu + a.ntd

lemma ntTotal_def (a : PartitionDiagram X) : a.ntTotal = a.ntu + a.ntd := rfl

private lemma natCard_quotient_congr {s t : Set X} {r₁ r₂ : Setoid X}
    (hs : s = t) (hr : r₁ = r₂) :
    Nat.card (Quotient (r₁.comap (Subtype.val : s → X))) =
      Nat.card (Quotient (r₂.comap (Subtype.val : t → X))) := by subst hs; subst hr; rfl

@[simp] theorem ntu_star (a : PartitionDiagram X) : (star a).ntu = a.ntd :=
  natCard_quotient_congr (by rw [dom_star]) (ker_star a)

@[simp] theorem ntd_star (a : PartitionDiagram X) : (star a).ntd = a.ntu := by
  simpa only [star_star] using (ntu_star (star a)).symm

@[simp] theorem ntTotal_star (a : PartitionDiagram X) : (star a).ntTotal = a.ntTotal := by
  rw [ntTotal_def, ntTotal_def, ntu_star, ntd_star, add_comm]

@[simp] theorem ntu_one (X : Type u) : (1 : PartitionDiagram X).ntu = 0 := by
  rw [ntu_def, dom_one, Set.compl_univ]
  exact Nat.card_eq_zero.mpr (Or.inl ⟨Quotient.ind fun x ↦ x.2⟩)

@[simp] theorem ntd_one (X : Type u) : (1 : PartitionDiagram X).ntd = 0 := by
  rw [ntd_def, codom_one, Set.compl_univ]
  exact Nat.card_eq_zero.mpr (Or.inl ⟨Quotient.ind fun x ↦ x.2⟩)

@[simp] theorem ntTotal_one (X : Type u) : (1 : PartitionDiagram X).ntTotal = 0 := by
  rw [ntTotal_def, ntu_one, ntd_one]

/-- Decomposition of `Quotient a.ker` into domain and upper non-transversal classes. -/
noncomputable def quotientKerEquivSum (a : PartitionDiagram X) :
    Quotient a.ker ≃
      Quotient (a.ker.comap (Subtype.val : a.dom → X)) ⊕
        Quotient (a.ker.comap (Subtype.val : (a.domᶜ : Set X) → X)) := by
  classical
  refine
    { toFun := Quotient.lift (fun x ↦ if hx : x ∈ a.dom then
          Sum.inl (Quotient.mk _ ⟨x, hx⟩) else Sum.inr (Quotient.mk _ ⟨x, hx⟩))
        fun x₁ x₂ h ↦ by
          by_cases hx₁ : x₁ ∈ a.dom
          · simp only [hx₁, dom_closed_ker hx₁ h, ↓reduceDIte]
            exact congrArg Sum.inl (Quotient.sound h)
          · have hx₂ : x₂ ∉ a.dom := fun h2 ↦ hx₁ (dom_closed_ker h2 (a.rel_symm h))
            simp only [hx₁, hx₂, ↓reduceDIte]; exact congrArg Sum.inr (Quotient.sound h)
      invFun := Sum.elim
        (Quotient.lift (fun x ↦ Quotient.mk a.ker x.1) fun _ _ h ↦ Quotient.sound h)
        (Quotient.lift (fun x ↦ Quotient.mk a.ker x.1) fun _ _ h ↦ Quotient.sound h)
      left_inv := Quotient.ind fun x ↦ by simp only [Quotient.lift_mk]; split_ifs <;> rfl
      right_inv := by
        rintro (q | q)
        · induction q using Quotient.inductionOn with
          | _ x => simp only [Sum.elim_inl, Quotient.lift_mk, x.2, ↓reduceDIte]
        · induction q using Quotient.inductionOn with
          | _ x =>
            simp only [Sum.elim_inr, Quotient.lift_mk, show x.1 ∉ a.dom from x.2, ↓reduceDIte] }

/-- `a.ntu + a.rank = Nat.card (Quotient a.ker)` (`prop:partition-nt-strata`(1)). -/
theorem ntu_add_rank [Finite X] (a : PartitionDiagram X) :
    a.ntu + a.rank = Nat.card (Quotient a.ker) := by
  rw [ntu_def, rank_eq_natCard_dom_quotKer, add_comm, ← Nat.card_sum]
  exact (Nat.card_congr a.quotientKerEquivSum).symm

theorem ntu_eq_natCard_quotient_ker_sub_rank [Finite X] (a : PartitionDiagram X) :
    a.ntu = Nat.card (Quotient a.ker) - a.rank := by have := a.ntu_add_rank; omega

/-- `a.ntd + a.rank = Nat.card (Quotient a.coker)` (`prop:partition-nt-strata`(1)). -/
theorem ntd_add_rank [Finite X] (a : PartitionDiagram X) :
    a.ntd + a.rank = Nat.card (Quotient a.coker) := by
  simpa only [ntu_star, rank_star, ker_star] using (star a).ntu_add_rank

theorem ntd_eq_natCard_quotient_coker_sub_rank [Finite X] (a : PartitionDiagram X) :
    a.ntd = Nat.card (Quotient a.coker) - a.rank := by have := a.ntd_add_rank; omega

theorem ntu_add_rank_le_natCard [Finite X] (a : PartitionDiagram X) :
    a.ntu + a.rank ≤ Nat.card X := by
  rw [a.ntu_add_rank]
  exact Nat.card_le_card_of_surjective Quotient.mk'' Quotient.mk''_surjective

theorem ntu_le_natCard_sub_rank [Finite X] (a : PartitionDiagram X) :
    a.ntu ≤ Nat.card X - a.rank := by have := a.ntu_add_rank_le_natCard; omega

theorem ntd_add_rank_le_natCard [Finite X] (a : PartitionDiagram X) :
    a.ntd + a.rank ≤ Nat.card X := by
  simpa only [ntu_star, rank_star] using (star a).ntu_add_rank_le_natCard

theorem ntd_le_natCard_sub_rank [Finite X] (a : PartitionDiagram X) :
    a.ntd ≤ Nat.card X - a.rank := by have := a.ntd_add_rank_le_natCard; omega

theorem ntu_eq_zero_iff_dom_eq_univ [Finite X] {a : PartitionDiagram X} :
    a.ntu = 0 ↔ a.dom = Set.univ := by
  rw [ntu_def]
  let _ : Finite (Quotient (a.ker.comap (Subtype.val : (a.domᶜ : Set X) → X))) :=
    @Quotient.finite _ Subtype.finite _
  rw [Nat.card_eq_zero, or_iff_left (not_infinite_iff_finite.mpr inferInstance), isEmpty_iff]
  refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun x ↦ by
      by_contra hx; exact h (Quotient.mk _ ⟨x, hx⟩),
    fun h ↦ Quotient.ind fun x ↦ False.elim (x.2 (Set.eq_univ_iff_forall.mp h x.1))⟩

theorem ntd_eq_zero_iff_codom_eq_univ [Finite X] {a : PartitionDiagram X} :
    a.ntd = 0 ↔ a.codom = Set.univ := by
  simpa only [ntu_star, dom_star] using (ntu_eq_zero_iff_dom_eq_univ (a := star a))

theorem ntu_add_rank_eq_natCard_iff_ker_eq_bot [Finite X] {a : PartitionDiagram X} :
    a.ntu + a.rank = Nat.card X ↔ a.ker = ⊥ := by
  rw [a.ntu_add_rank]
  constructor
  · intro h
    let _ := Fintype.ofFinite X
    let _ := Fintype.ofFinite (Quotient a.ker)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    have hbij := (Fintype.bijective_iff_surjective_and_card (Quotient.mk a.ker)).mpr
      ⟨Quotient.mk''_surjective, h.symm⟩
    exact Setoid.ext fun x y ↦
      ⟨fun hxy ↦ hbij.1 (Quotient.sound hxy), fun h ↦ h ▸ a.ker.refl' x⟩
  · intro hk; rw [hk]; exact Nat.card_congr Setoid.quotientBotEquiv

theorem ntu_eq_natCard_sub_rank_iff_ker_eq_bot [Finite X] {a : PartitionDiagram X} :
    a.ntu = Nat.card X - a.rank ↔ a.ker = ⊥ := by
  have h1 := a.ntu_add_rank_le_natCard
  rw [← a.ntu_add_rank_eq_natCard_iff_ker_eq_bot]; omega

theorem ntd_add_rank_eq_natCard_iff_coker_eq_bot [Finite X] {a : PartitionDiagram X} :
    a.ntd + a.rank = Nat.card X ↔ a.coker = ⊥ := by
  simpa only [ntu_star, rank_star, ker_star] using
    (ntu_add_rank_eq_natCard_iff_ker_eq_bot (a := star a))

theorem ntd_eq_natCard_sub_rank_iff_coker_eq_bot [Finite X] {a : PartitionDiagram X} :
    a.ntd = Nat.card X - a.rank ↔ a.coker = ⊥ := by
  have h1 := a.ntd_add_rank_le_natCard
  rw [← a.ntd_add_rank_eq_natCard_iff_coker_eq_bot]; omega

theorem ntu_pos_of_rank_eq_zero [Finite X] [Nonempty X] {a : PartitionDiagram X}
    (hr : a.rank = 0) : 0 < a.ntu := by
  by_contra h
  have h0 : a.ntu = 0 := Nat.eq_zero_of_not_pos h
  have hcard : 0 < Nat.card (Quotient a.ker) := by
    let _ : Finite (Quotient a.ker) := Quotient.finite a.ker
    let _ : Nonempty (Quotient a.ker) := Nonempty.map (Quotient.mk a.ker) inferInstance
    exact Nat.card_pos
  have := a.ntu_add_rank; omega

theorem ntd_pos_of_rank_eq_zero [Finite X] [Nonempty X] {a : PartitionDiagram X}
    (hr : a.rank = 0) : 0 < a.ntd := by
  simpa only [ntu_star] using ntu_pos_of_rank_eq_zero (a := star a) (by simpa only [rank_star])

theorem ntu_eq_of_greenR {a b : PartitionDiagram X} (hR : GreenR a b) : a.ntu = b.ntu := by
  obtain ⟨hdom, hker⟩ := greenR_iff.mp hR
  exact natCard_quotient_congr (congrArg compl hdom) hker

theorem ntd_eq_of_greenL {a b : PartitionDiagram X} (hL : GreenL a b) : a.ntd = b.ntd := by
  obtain ⟨hcod, hcok⟩ := greenL_iff.mp hL
  exact natCard_quotient_congr (congrArg compl hcod) hcok

theorem ntu_eq_ntd_of_mem_projections {p : PartitionDiagram X}
    (hp : p ∈ RegularStarSemigroup.projections (PartitionDiagram X)) : p.ntu = p.ntd := by
  simpa only [hp.2] using ntu_star p

end NonTransversal

/-! ### 2. Stratification of $D(n, r)$ and Nonemptiness
(`def:partition-stratification`, `prop:partition-nt-strata`(4)) -/

section Stratification

variable {X : Type u}

/-- The rank-`r` $\mathcal{D}$-class
$D(X, r) = \{a \in \mathcal{P}_X \mid \mathrm{rank}(a) = r\}$. -/
def dClass (X : Type u) (r : ℕ) : Set (PartitionDiagram X) := {a | a.rank = r}

lemma dClass_def (X : Type u) (r : ℕ) : dClass X r = {a | a.rank = r} := rfl

@[simp, grind =] theorem mem_dClass_iff {a : PartitionDiagram X} {r : ℕ} :
    a ∈ dClass X r ↔ a.rank = r := Iff.rfl

/-- The set $E(X, r)$ of rank-`r` idempotents in `PartitionDiagram X`. -/
def eClass (X : Type u) (r : ℕ) : Set (PartitionDiagram X) :=
  {e | IsIdempotentElem e ∧ e.rank = r}

lemma eClass_def (X : Type u) (r : ℕ) :
    eClass X r = {e | IsIdempotentElem e ∧ e.rank = r} := rfl

@[simp, grind =] theorem mem_eClass_iff {e : PartitionDiagram X} {r : ℕ} :
    e ∈ eClass X r ↔ IsIdempotentElem e ∧ e.rank = r := Iff.rfl

/-- The set $P(X, r)$ of rank-`r` projections in `PartitionDiagram X`. -/
def pClass (X : Type u) (r : ℕ) : Set (PartitionDiagram X) :=
  {p | p ∈ RegularStarSemigroup.projections (PartitionDiagram X) ∧ p.rank = r}

lemma pClass_def (X : Type u) (r : ℕ) :
    pClass X r = {p | p ∈ RegularStarSemigroup.projections (PartitionDiagram X) ∧ p.rank = r} := rfl

@[simp, grind =] theorem mem_pClass_iff {p : PartitionDiagram X} {r : ℕ} :
    p ∈ pClass X r ↔
      p ∈ RegularStarSemigroup.projections (PartitionDiagram X) ∧ p.rank = r := Iff.rfl

/-- Horizontal strip $D^k(X, r) = \{a \in D(X, r) \mid \mathrm{NT}_u(a) = k\}$. -/
def dNtu (X : Type u) (r k : ℕ) : Set (PartitionDiagram X) := {a | a.rank = r ∧ a.ntu = k}

lemma dNtu_def (X : Type u) (r k : ℕ) : dNtu X r k = {a | a.rank = r ∧ a.ntu = k} := rfl

@[simp, grind =] theorem mem_dNtu_iff {a : PartitionDiagram X} {r k : ℕ} :
    a ∈ dNtu X r k ↔ a.rank = r ∧ a.ntu = k := Iff.rfl

/-- Vertical strip $D_l(X, r) = \{a \in D(X, r) \mid \mathrm{NT}_d(a) = l\}$. -/
def dNtd (X : Type u) (r l : ℕ) : Set (PartitionDiagram X) := {a | a.rank = r ∧ a.ntd = l}

lemma dNtd_def (X : Type u) (r l : ℕ) : dNtd X r l = {a | a.rank = r ∧ a.ntd = l} := rfl

@[simp, grind =] theorem mem_dNtd_iff {a : PartitionDiagram X} {r l : ℕ} :
    a ∈ dNtd X r l ↔ a.rank = r ∧ a.ntd = l := Iff.rfl

/-- Non-transversal stratum $D^k_l(X, r) = D^k(X, r) \cap D_l(X, r)$. -/
def dNtuNtd (X : Type u) (r k l : ℕ) : Set (PartitionDiagram X) :=
  {a | a.rank = r ∧ a.ntu = k ∧ a.ntd = l}

lemma dNtuNtd_def (X : Type u) (r k l : ℕ) :
    dNtuNtd X r k l = {a | a.rank = r ∧ a.ntu = k ∧ a.ntd = l} := rfl

@[simp, grind =] theorem mem_dNtuNtd_iff {a : PartitionDiagram X} {r k l : ℕ} :
    a ∈ dNtuNtd X r k l ↔ a.rank = r ∧ a.ntu = k ∧ a.ntd = l := Iff.rfl

/-- Idempotent non-transversal stratum $E^k_l(X, r) = E(X, r) \cap D^k_l(X, r)$. -/
def eNtuNtd (X : Type u) (r k l : ℕ) : Set (PartitionDiagram X) :=
  {e | IsIdempotentElem e ∧ e.rank = r ∧ e.ntu = k ∧ e.ntd = l}

lemma eNtuNtd_def (X : Type u) (r k l : ℕ) :
    eNtuNtd X r k l = {e | IsIdempotentElem e ∧ e.rank = r ∧ e.ntu = k ∧ e.ntd = l} := rfl

@[simp, grind =] theorem mem_eNtuNtd_iff {e : PartitionDiagram X} {r k l : ℕ} :
    e ∈ eNtuNtd X r k l ↔
      IsIdempotentElem e ∧ e.rank = r ∧ e.ntu = k ∧ e.ntd = l := Iff.rfl

/-- Projection stratum $P_k(X, r) = \{p \in P(X, r) \mid \mathrm{NT}_u(p) = k\}$. -/
def pNtu (X : Type u) (r k : ℕ) : Set (PartitionDiagram X) :=
  {p | p ∈ RegularStarSemigroup.projections (PartitionDiagram X) ∧ p.rank = r ∧ p.ntu = k}

lemma pNtu_def (X : Type u) (r k : ℕ) :
    pNtu X r k = {p | p ∈ RegularStarSemigroup.projections (PartitionDiagram X) ∧
      p.rank = r ∧ p.ntu = k} := rfl

@[simp, grind =] theorem mem_pNtu_iff {p : PartitionDiagram X} {r k : ℕ} :
    p ∈ pNtu X r k ↔
      p ∈ RegularStarSemigroup.projections (PartitionDiagram X) ∧ p.rank = r ∧ p.ntu = k := Iff.rfl

theorem pNtu_pairwiseDisjoint (X : Type u) (r : ℕ) :
    Set.PairwiseDisjoint Set.univ (fun k ↦ pNtu X r k) := fun _ _ _ _ hne ↦
  Set.disjoint_left.mpr fun _ hp1 hp2 ↦ hne (hp1.2.2.symm.trans hp2.2.2)

theorem pClass_eq_biUnion_pNtu [Finite X] (r : ℕ) :
    pClass X r = ⋃ k ∈ Set.Icc 0 (Nat.card X - r), pNtu X r k := by
  ext p; simp only [mem_pClass_iff, Set.mem_iUnion, Set.mem_Icc, zero_le, true_and, mem_pNtu_iff]
  refine ⟨fun ⟨hp, hr⟩ ↦ ⟨p.ntu, hr ▸ p.ntu_le_natCard_sub_rank, hp, hr, rfl⟩,
    fun ⟨_, _, hp, hr, _⟩ ↦ ⟨hp, hr⟩⟩

theorem pClass_zero_eq_biUnion_pNtu [Finite X] [Nonempty X] :
    pClass X 0 = ⋃ k ∈ Set.Icc 1 (Nat.card X), pNtu X 0 k := by
  ext p; simp only [mem_pClass_iff, Set.mem_iUnion, Set.mem_Icc, mem_pNtu_iff]
  refine ⟨fun ⟨hp, hr⟩ ↦ ⟨p.ntu, ⟨ntu_pos_of_rank_eq_zero hr,
      by have := p.ntu_le_natCard_sub_rank; rw [hr, Nat.sub_zero] at this; exact this⟩,
      hp, hr, rfl⟩,
    fun ⟨_, _, hp, hr, _⟩ ↦ ⟨hp, hr⟩⟩

private lemma natCard_quotient_ker_min {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    Nat.card (Quotient (Setoid.ker fun x : Fin n ↦ min x.1 (m - 1))) = m := by
  let f : Fin n → Fin m := fun x ↦ ⟨min x.1 (m - 1), by omega⟩
  have hf_eq : Setoid.ker (fun x : Fin n ↦ min x.1 (m - 1)) = Setoid.ker f :=
    Setoid.ext fun x y ↦ by simp only [Setoid.ker_def, f, Fin.ext_iff]
  have hf_surj : Function.Surjective f := fun y ↦
    ⟨⟨y.1, Nat.lt_of_lt_of_le y.2 hmn⟩,
      Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt y.2))⟩
  rw [hf_eq]
  refine (Nat.card_congr (Equiv.ofBijective
    (Quotient.lift f fun _ _ h ↦ h) ⟨fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ x₁ =>
      induction q₂ using Quotient.inductionOn with | _ x₂ =>
      exact Quotient.sound h,
      fun y ↦ let ⟨x, hx⟩ := hf_surj y; ⟨Quotient.mk _ x, hx⟩⟩)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma natCard_tail_fin {n k : ℕ} (hk : k ≤ n) :
    Nat.card {x : Fin n // n - k ≤ x.1} = k := by
  refine (Nat.card_congr
    ({ toFun := fun x ↦ ⟨x.1.1 - (n - k), by have := x.2; omega⟩
       invFun := fun y ↦ ⟨⟨n - k + y.1, by have := y.2; omega⟩, Nat.le_add_right _ _⟩
       left_inv := fun ⟨⟨i, hi⟩, h⟩ ↦ Subtype.ext (Fin.ext (by dsimp at h ⊢; omega))
       right_inv := fun ⟨j, hj⟩ ↦ Fin.ext (by dsimp; omega) } :
      {x : Fin n // n - k ≤ x.1} ≃ Fin k)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

private def strataLbl (n r k l : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n) :
    Fin n ⊕ Fin n → Fin n ⊕ Fin n ⊕ Fin n
  | Sum.inl x => if x.1 < r - 1 then Sum.inl x
      else if x.1 < n - k then Sum.inl ⟨r - 1, by omega⟩ else Sum.inr (Sum.inl x)
  | Sum.inr y => if y.1 < r - 1 then Sum.inl y
      else if y.1 < n - l then Sum.inl ⟨r - 1, by omega⟩ else Sum.inr (Sum.inr y)

private lemma ntu_of_strataLbl {n r k l : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hk : k ≤ n - r)
    (hdom : (⟨Setoid.ker (strataLbl n r k l hr hrn)⟩ : PartitionDiagram (Fin n)).dom =
      {x : Fin n | x.1 < n - k}) :
    (⟨Setoid.ker (strataLbl n r k l hr hrn)⟩ : PartitionDiagram (Fin n)).ntu = k := by
  let e : PartitionDiagram (Fin n) := ⟨Setoid.ker (strataLbl n r k l hr hrn)⟩
  rw [ntu_def, natCard_quotient_congr (congrArg compl hdom) rfl]
  have hbot : (e.ker.comap (Subtype.val : ({x : Fin n | x.1 < n - k}ᶜ : Set (Fin n)) → Fin n)) =
      ⊥ := Setoid.ext fun x₁ x₂ ↦ by
    have hx₁ : ¬ x₁.1.1 < n - k := x₁.2; have hx₂ : ¬ x₂.1.1 < n - k := x₂.2
    have hx₁' : ¬ x₁.1.1 < r - 1 := by omega
    have hx₂' : ¬ x₂.1.1 < r - 1 := by omega
    refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by subst h; exact (e.ker.comap _).refl' _⟩
    change strataLbl n r k l hr hrn (Sum.inl x₁.1) =
      strataLbl n r k l hr hrn (Sum.inl x₂.1) at h
    simp only [strataLbl, hx₁', hx₂', hx₁, hx₂, ↓reduceIte] at h
    exact Sum.inl.inj (Sum.inr.inj h)
  rw [hbot, Nat.card_congr Setoid.quotientBotEquiv]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_lt)).trans
    (natCard_tail_fin (by omega))

/-- Nonemptiness of every nonempty idempotent stratum $E^k_l(n, r)$
(`prop:partition-nt-strata`(4)). -/
theorem eNtuNtd_nonempty_fin {n r k l : ℕ}
    (h : (1 ≤ r ∧ r ≤ n ∧ k ≤ n - r ∧ l ≤ n - r) ∨
      (r = 0 ∧ 1 ≤ n ∧ 1 ≤ k ∧ k ≤ n ∧ 1 ≤ l ∧ l ≤ n)) :
    (eNtuNtd (Fin n) r k l).Nonempty := by
  rcases h with ⟨hr1, hrn, hk, hl⟩ | ⟨rfl, hn, hk1, hkn, hl1, hln⟩
  · let e : PartitionDiagram (Fin n) := ⟨Setoid.ker (strataLbl n r k l hr1 hrn)⟩
    have hrel_lr : ∀ x y : Fin n, e.Rel (Sum.inl x) (Sum.inr y) ↔
        (x.1 < r - 1 ∧ y = x) ∨
          (r - 1 ≤ x.1 ∧ x.1 < n - k ∧ r - 1 ≤ y.1 ∧ y.1 < n - l) := by
      intro x y
      change strataLbl n r k l hr1 hrn (Sum.inl x) = strataLbl n r k l hr1 hrn (Sum.inr y) ↔ _
      dsimp only [strataLbl]
      by_cases hx1 : x.1 < r - 1 <;> by_cases hy1 : y.1 < r - 1
      · conv_lhs => simp only [hx1, hy1, ↓reduceIte, Sum.inl.injEq]
        exact ⟨fun h ↦ Or.inl ⟨hx1, h.symm⟩,
          fun h ↦ h.elim (fun h ↦ h.2.symm) (fun h ↦ absurd hx1 (not_lt.mpr h.1))⟩
      · by_cases hy2 : y.1 < n - l
        · conv_lhs => simp only [hx1, hy1, hy2, ↓reduceIte, Sum.inl.injEq]
          exact ⟨fun h ↦ False.elim (by have := congrArg Fin.val h; dsimp at this; omega),
            fun h ↦ h.elim (fun h ↦ False.elim (hy1 (h.2 ▸ hx1)))
              (fun h ↦ False.elim (not_lt.mpr h.1 hx1))⟩
        · conv_lhs => simp only [hx1, hy1, hy2, ↓reduceIte]
          exact ⟨fun h ↦ False.elim (by cases h),
            fun h ↦ h.elim (fun h ↦ False.elim (hy1 (h.2 ▸ hx1)))
              (fun h ↦ False.elim (not_lt.mpr h.1 hx1))⟩
      · by_cases hx2 : x.1 < n - k
        · conv_lhs => simp only [hx1, hx2, hy1, ↓reduceIte, Sum.inl.injEq]
          exact ⟨fun h ↦ False.elim (by have := congrArg Fin.val h; dsimp at this; omega),
            fun h ↦ h.elim (fun h ↦ False.elim (hx1 h.1))
              (fun h ↦ False.elim (not_lt.mpr h.2.2.1 hy1))⟩
        · conv_lhs => simp only [hx1, hx2, hy1, ↓reduceIte]
          exact ⟨fun h ↦ False.elim (by cases h),
            fun h ↦ h.elim (fun h ↦ False.elim (hx1 h.1)) (fun h ↦ False.elim (hx2 h.2.1))⟩
      · by_cases hx2 : x.1 < n - k <;> by_cases hy2 : y.1 < n - l <;>
          conv_lhs => simp only [hx1, hx2, hy1, hy2, ↓reduceIte]
        · exact ⟨fun _ ↦ Or.inr ⟨le_of_not_gt hx1, hx2, le_of_not_gt hy1, hy2⟩,
            fun _ ↦ trivial⟩
        · exact ⟨fun h ↦ False.elim (by cases h),
            fun h ↦ h.elim (fun h ↦ False.elim (hx1 h.1))
              (fun h ↦ False.elim (hy2 h.2.2.2))⟩
        · exact ⟨fun h ↦ False.elim (by cases h),
            fun h ↦ h.elim (fun h ↦ False.elim (hx1 h.1)) (fun h ↦ False.elim (hx2 h.2.1))⟩
        · exact ⟨fun h ↦ False.elim (by cases Sum.inr.inj h),
            fun h ↦ h.elim (fun h ↦ False.elim (hx1 h.1)) (fun h ↦ False.elim (hx2 h.2.1))⟩
    have hdom : e.dom = {x : Fin n | x.1 < n - k} := Set.ext fun x ↦ by
      simp only [mem_dom_iff, Set.mem_ofPred_eq, hrel_lr]
      refine ⟨fun ⟨y, hy⟩ ↦ hy.elim (fun h ↦ by omega) (fun h ↦ h.2.1), fun hx ↦ ?_⟩
      by_cases hx1 : x.1 < r - 1
      · exact ⟨x, Or.inl ⟨hx1, rfl⟩⟩
      · exact ⟨⟨r - 1, by omega⟩,
          Or.inr ⟨by omega, hx, le_rfl, show r - 1 < n - l by omega⟩⟩
    have hcod : e.codom = {y : Fin n | y.1 < n - l} := Set.ext fun y ↦ by
      simp only [mem_codom_iff, Set.mem_ofPred_eq, hrel_lr]
      refine ⟨fun ⟨x, hx⟩ ↦ hx.elim (fun h ↦ by omega) (fun h ↦ h.2.2.2),
        fun hy ↦ ?_⟩
      by_cases hy1 : y.1 < r - 1
      · exact ⟨y, Or.inl ⟨hy1, rfl⟩⟩
      · exact ⟨⟨r - 1, by omega⟩,
          Or.inr ⟨le_rfl, show r - 1 < n - k by omega, by omega, hy⟩⟩
    have hker_dom : ∀ {x₁ x₂ : Fin n}, x₁ ∈ e.dom → x₂ ∈ e.dom →
        (e.ker x₁ x₂ ↔ min x₁.1 (r - 1) = min x₂.1 (r - 1)) :=
      fun {x₁ x₂} h1 h2 ↦ by
      rw [hdom] at h1 h2
      have hx1' : x₁.1 < n - k := h1
      have hx2' : x₂.1 < n - k := h2
      change strataLbl n r k l hr1 hrn (Sum.inl x₁) =
        strataLbl n r k l hr1 hrn (Sum.inl x₂) ↔ _
      dsimp only [strataLbl]
      by_cases hx1 : x₁.1 < r - 1 <;> by_cases hx2 : x₂.1 < r - 1 <;>
        simp only [hx1, hx2, hx1', hx2', ↓reduceIte, Sum.inl.injEq, Fin.ext_iff]
      · simp only [Nat.min_eq_left (le_of_lt hx1), Nat.min_eq_left (le_of_lt hx2)]
      · simp only [Nat.min_eq_left (le_of_lt hx1), Nat.min_eq_right (le_of_not_gt hx2)]
      · simp only [Nat.min_eq_right (le_of_not_gt hx1), Nat.min_eq_left (le_of_lt hx2)]
      · simp only [Nat.min_eq_right (le_of_not_gt hx1), Nat.min_eq_right (le_of_not_gt hx2)]
    have hsup_lt : ∀ {x₁ x₂ : Fin n},
        e.superKer x₁ x₂ → x₁.1 < r - 1 → x₁ = x₂ := by
      intro x₁ x₂ hsup hx1
      let ψ : Fin n → Option (Fin n) := fun z ↦ if z.1 < r - 1 then some z else none
      have hle : e.superKer ≤ Setoid.ker ψ := sup_le
        (fun u v huv ↦ by
          change strataLbl n r k l hr1 hrn (Sum.inl u) =
            strataLbl n r k l hr1 hrn (Sum.inl v) at huv
          dsimp only [strataLbl] at huv
          change ψ u = ψ v; dsimp only [ψ]
          by_cases hu : u.1 < r - 1 <;> by_cases hv : v.1 < r - 1 <;>
            simp only [hu, hv, ↓reduceIte] at huv ⊢
          · exact congrArg some (Sum.inl.inj huv)
          · by_cases hv2 : v.1 < n - k
            · simp only [hv2, ↓reduceIte, Sum.inl.injEq, Fin.ext_iff] at huv
              exact absurd huv (by omega)
            · simp only [hv2, ↓reduceIte] at huv; cases huv
          · by_cases hu2 : u.1 < n - k
            · simp only [hu2, ↓reduceIte, Sum.inl.injEq, Fin.ext_iff] at huv
              exact absurd huv (by omega)
            · simp only [hu2, ↓reduceIte] at huv; cases huv)
        (fun u v huv ↦ by
          change strataLbl n r k l hr1 hrn (Sum.inr u) =
            strataLbl n r k l hr1 hrn (Sum.inr v) at huv
          dsimp only [strataLbl] at huv
          change ψ u = ψ v; dsimp only [ψ]
          by_cases hu : u.1 < r - 1 <;> by_cases hv : v.1 < r - 1 <;>
            simp only [hu, hv, ↓reduceIte] at huv ⊢
          · exact congrArg some (Sum.inl.inj huv)
          · by_cases hv2 : v.1 < n - l
            · simp only [hv2, ↓reduceIte, Sum.inl.injEq, Fin.ext_iff] at huv
              exact absurd huv (by omega)
            · simp only [hv2, ↓reduceIte] at huv; cases huv
          · by_cases hu2 : u.1 < n - l
            · simp only [hu2, ↓reduceIte, Sum.inl.injEq, Fin.ext_iff] at huv
              exact absurd huv (by omega)
            · simp only [hu2, ↓reduceIte] at huv; cases huv)
      have hψ := hle hsup; change ψ x₁ = ψ x₂ at hψ; dsimp only [ψ] at hψ
      simp only [hx1, ↓reduceIte] at hψ
      by_cases hx2 : x₂.1 < r - 1
      · simp only [hx2, ↓reduceIte, Option.some.injEq] at hψ; exact hψ
      · simp only [hx2, ↓reduceIte] at hψ; cases hψ
    have hidem : IsIdempotentElem e := isIdempotentElem_iff_superKer_rel.mpr ⟨fun x y hxy ↦ by
        rcases (hrel_lr x y).mp hxy with ⟨_, rfl⟩ | ⟨hx1, hx2, hy1, hy2⟩
        · exact e.superKer.refl' _
        · have hk1 : e.ker x ⟨r - 1, by omega⟩ := (hker_dom (hdom ▸ hx2)
            (hdom ▸ show r - 1 < n - k by omega)).mpr (by simp [Nat.min_eq_right hx1])
          have hc1 : e.coker ⟨r - 1, by omega⟩ y := by
            change strataLbl n r k l hr1 hrn (Sum.inr ⟨r - 1, by omega⟩) =
              strataLbl n r k l hr1 hrn (Sum.inr y)
            dsimp only [strataLbl]
            have hrr : ¬ (⟨r - 1, by omega⟩ : Fin n).1 < r - 1 := lt_irrefl _
            have hrnl : (⟨r - 1, by omega⟩ : Fin n).1 < n - l := by dsimp; omega
            have hy1' : ¬ y.1 < r - 1 := not_lt.mpr hy1
            simp only [hrr, hrnl, hy1', hy2, ↓reduceIte]
          exact e.superKer.trans' ((le_sup_left : e.ker ≤ _) hk1)
            ((le_sup_right : e.coker ≤ _) hc1),
      fun x₁ x₂ y₁ y₂ h1 h2 hsup ↦ by
        by_cases hx1 : x₁.1 < r - 1
        · rw [hsup_lt hsup hx1]
        · have hx2 : ¬ x₂.1 < r - 1 :=
            fun hlt ↦ hx1 (hsup_lt (e.superKer.symm' hsup) hlt ▸ hlt)
          exact (hker_dom ⟨y₁, h1⟩ ⟨y₂, h2⟩).mpr (by
            rw [Nat.min_eq_right (le_of_not_gt hx1), Nat.min_eq_right (le_of_not_gt hx2)])⟩
    have hrank : e.rank = r := by
      rw [rank_eq_natCard_dom_quotKer]
      let f : e.dom → Fin r := fun x ↦ ⟨min x.1.1 (r - 1), by omega⟩
      have hf_eq : e.ker.comap (Subtype.val : e.dom → Fin n) = Setoid.ker f :=
        Setoid.ext fun x₁ x₂ ↦ (hker_dom x₁.2 x₂.2).trans (by simp [f, Fin.ext_iff])
      have hf_surj : Function.Surjective f := fun y ↦
        ⟨⟨⟨y.1, Nat.lt_of_lt_of_le y.2 hrn⟩,
          hdom.symm ▸ show y.1 < n - k by have := y.2; omega⟩,
          Fin.ext (Nat.min_eq_left (Nat.le_sub_one_of_lt y.2))⟩
      rw [hf_eq]
      refine (Nat.card_congr (Equiv.ofBijective (Quotient.lift f fun _ _ h ↦ h)
        ⟨fun q₁ q₂ h ↦ by
          induction q₁ using Quotient.inductionOn with | _ x₁ =>
          induction q₂ using Quotient.inductionOn with | _ x₂ => exact Quotient.sound h,
        fun y ↦ let ⟨x, hx⟩ := hf_surj y; ⟨Quotient.mk _ x, hx⟩⟩)).trans ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    have hntu : e.ntu = k := ntu_of_strataLbl hr1 hrn hk hdom
    have hntd : e.ntd = l := by
      have hstar : star e = ⟨Setoid.ker (strataLbl n r l k hr1 hrn)⟩ := by
        refine ext_rel_iff.mpr fun u v ↦ ?_
        rw [star_rel_iff]
        change strataLbl n r k l hr1 hrn u.swap = strataLbl n r k l hr1 hrn v.swap ↔
          strataLbl n r l k hr1 hrn u = strataLbl n r l k hr1 hrn v
        have hswap : ∀ w : Fin n ⊕ Fin n, strataLbl n r k l hr1 hrn w.swap =
            Sum.map id Sum.swap (strataLbl n r l k hr1 hrn w) := by
          rintro (x | y) <;> dsimp only [Sum.swap_inl, Sum.swap_inr, strataLbl] <;>
            split_ifs <;> rfl
        rw [hswap u, hswap v]
        exact (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.sumComm (Fin n) (Fin n))).injective.eq_iff
      rw [← ntu_star, hstar]
      exact ntu_of_strataLbl hr1 hrn hl (by rw [← hstar, dom_star, hcod])
    exact ⟨e, hidem, hrank, hntu, hntd⟩
  · let σ : Setoid (Fin n) := Setoid.ker fun x : Fin n ↦ min x.1 (k - 1)
    let τ : Setoid (Fin n) := Setoid.ker fun y : Fin n ↦ min y.1 (l - 1)
    refine ⟨rankZero σ τ, isIdempotentElem_rankZero σ τ, rankZero_rank σ τ, ?_, ?_⟩
    · rw [ntu_eq_natCard_quotient_ker_sub_rank, rankZero_ker, rankZero_rank, Nat.sub_zero]
      exact natCard_quotient_ker_min hk1 hkn
    · rw [ntd_eq_natCard_quotient_coker_sub_rank, rankZero_coker, rankZero_rank, Nat.sub_zero]
      exact natCard_quotient_ker_min hl1 hln

end Stratification

/-! ### 3. Ehresmann Projections (`def:ehresmann-pij`, `prop:ehresmann-pij`(1)) -/

section EhresmannProjections

variable {X : Type u}

/-- The full-domain projection $\mathrm{id}_\sigma \in P(\mathcal{P}_X)$ associated to an
equivalence relation `σ : Setoid X`, whose blocks are $A \sqcup A'$ for each `σ`-class $A$. -/
def projOfSetoid (σ : Setoid X) : PartitionDiagram X :=
  ⟨Setoid.ker (Quotient.mk σ ∘ Sum.elim id id)⟩

lemma projOfSetoid_def (σ : Setoid X) :
    projOfSetoid σ = ⟨Setoid.ker (Quotient.mk σ ∘ Sum.elim id id)⟩ := rfl

@[simp, grind =] theorem projOfSetoid_rel_iff {σ : Setoid X} {u v : X ⊕ X} :
    (projOfSetoid σ).Rel u v ↔ σ (Sum.elim id id u) (Sum.elim id id v) := Quotient.eq

@[simp] theorem projOfSetoid_ker (σ : Setoid X) : (projOfSetoid σ).ker = σ :=
  Setoid.ext fun _ _ ↦ projOfSetoid_rel_iff

@[simp] theorem projOfSetoid_coker (σ : Setoid X) : (projOfSetoid σ).coker = σ :=
  Setoid.ext fun _ _ ↦ projOfSetoid_rel_iff

@[simp] theorem projOfSetoid_dom (σ : Setoid X) : (projOfSetoid σ).dom = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x ↦ ⟨x, projOfSetoid_rel_iff.mpr (σ.refl' x)⟩

@[simp] theorem projOfSetoid_codom (σ : Setoid X) : (projOfSetoid σ).codom = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun y ↦ ⟨y, projOfSetoid_rel_iff.mpr (σ.refl' y)⟩

@[simp] theorem projOfSetoid_bot : projOfSetoid (⊥ : Setoid X) = 1 :=
  ext_rel_iff.mpr fun _ _ ↦ projOfSetoid_rel_iff.trans one_rel_iff.symm

@[simp] theorem projOfSetoid_star (σ : Setoid X) : star (projOfSetoid σ) = projOfSetoid σ :=
  ext_rel_iff.mpr fun u v ↦ by
    rw [star_rel_iff, projOfSetoid_rel_iff, projOfSetoid_rel_iff]
    cases u <;> cases v <;> rfl

theorem projOfSetoid_mem_projections (σ : Setoid X) :
    projOfSetoid σ ∈ RegularStarSemigroup.projections (PartitionDiagram X) :=
  mem_projections_iff.mpr ⟨by simp, by simp, fun x _ ↦ projOfSetoid_rel_iff.mpr (σ.refl' x)⟩

theorem projOfSetoid_isIdempotentElem (σ : Setoid X) : IsIdempotentElem (projOfSetoid σ) :=
  (projOfSetoid_mem_projections σ).1

@[simp] theorem projOfSetoid_rank (σ : Setoid X) :
    (projOfSetoid σ).rank = Nat.card (Quotient σ) := by
  rw [rank_eq_natCard_dom_quotKer, projOfSetoid_dom, projOfSetoid_ker]
  exact Nat.card_congr
    { toFun := Quotient.lift (fun x ↦ Quotient.mk σ x.1) fun _ _ h ↦ Quotient.sound h
      invFun := Quotient.lift (fun x ↦ Quotient.mk _ ⟨x, Set.mem_univ x⟩)
        fun _ _ h ↦ Quotient.sound h
      left_inv := Quotient.ind fun _ ↦ rfl
      right_inv := Quotient.ind fun _ ↦ rfl }

@[simp] theorem projOfSetoid_ntu [Finite X] (σ : Setoid X) : (projOfSetoid σ).ntu = 0 :=
  ntu_eq_zero_iff_dom_eq_univ.mpr (projOfSetoid_dom σ)

@[simp] theorem projOfSetoid_ntd [Finite X] (σ : Setoid X) : (projOfSetoid σ).ntd = 0 :=
  ntd_eq_zero_iff_codom_eq_univ.mpr (projOfSetoid_codom σ)

/-- Multiplication of `projOfSetoid` corresponds to join in `Setoid X` (`prop:ehresmann-pij`(1)). -/
theorem projOfSetoid_mul (σ τ : Setoid X) :
    projOfSetoid σ * projOfSetoid τ = projOfSetoid (σ ⊔ τ) := by
  refine ext_rel_three (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
  · rw [mul_rel_inl_inl_iff, projOfSetoid_ker, projOfSetoid_coker, projOfSetoid_ker,
      projOfSetoid_rel_iff]
    refine ⟨?_, fun h ↦ Or.inr ⟨x, y, projOfSetoid_rel_iff.mpr (σ.refl' x),
      projOfSetoid_rel_iff.mpr (σ.refl' y), h⟩⟩
    rintro (h | ⟨w₁, w₂, h1, h2, hS⟩); · exact (le_sup_left : σ ≤ _) h
    exact (σ ⊔ τ).trans' ((le_sup_left : σ ≤ _) (projOfSetoid_rel_iff.mp h1))
      ((σ ⊔ τ).trans' hS ((le_sup_left : σ ≤ _) (σ.symm' (projOfSetoid_rel_iff.mp h2))))
  · rw [mul_rel_inl_inr_iff, projOfSetoid_coker, projOfSetoid_ker, projOfSetoid_rel_iff]
    refine ⟨fun ⟨w₁, w₂, h1, h2, hS⟩ ↦ ?_, fun h ↦
      ⟨x, y, projOfSetoid_rel_iff.mpr (σ.refl' x), projOfSetoid_rel_iff.mpr (τ.refl' y), h⟩⟩
    exact (σ ⊔ τ).trans' ((le_sup_left : σ ≤ _) (projOfSetoid_rel_iff.mp h1))
      ((σ ⊔ τ).trans' hS ((le_sup_right : τ ≤ _) (projOfSetoid_rel_iff.mp h2)))
  · rw [mul_rel_inr_inr_iff, projOfSetoid_coker τ, projOfSetoid_coker σ, projOfSetoid_ker,
      projOfSetoid_rel_iff]
    refine ⟨?_, fun h ↦ Or.inr ⟨x, y, projOfSetoid_rel_iff.mpr (τ.refl' x),
      projOfSetoid_rel_iff.mpr (τ.refl' y), h⟩⟩
    rintro (h | ⟨w₁, w₂, h1, h2, hS⟩); · exact (le_sup_right : τ ≤ _) h
    exact (σ ⊔ τ).trans' ((le_sup_right : τ ≤ _) (τ.symm' (projOfSetoid_rel_iff.mp h1)))
      ((σ ⊔ τ).trans' hS ((le_sup_right : τ ≤ _) (projOfSetoid_rel_iff.mp h2)))

theorem ker_projOfSetoid_mul (σ : Setoid X) (a : PartitionDiagram X) :
    (projOfSetoid σ * a).ker = σ ⊔ a.ker := by
  refine Setoid.ext fun x₁ x₂ ↦ ?_
  rw [ker_rel_iff, mul_rel_inl_inl_iff, projOfSetoid_ker, projOfSetoid_coker]
  refine ⟨?_, fun h ↦ Or.inr ⟨x₁, x₂, projOfSetoid_rel_iff.mpr (σ.refl' x₁),
    projOfSetoid_rel_iff.mpr (σ.refl' x₂), h⟩⟩
  rintro (h | ⟨w₁, w₂, h1, h2, hS⟩); · exact (le_sup_left : σ ≤ _) h
  exact (σ ⊔ a.ker).trans' ((le_sup_left : σ ≤ _) (projOfSetoid_rel_iff.mp h1))
    ((σ ⊔ a.ker).trans' hS ((le_sup_left : σ ≤ _) (σ.symm' (projOfSetoid_rel_iff.mp h2))))

theorem coker_mul_projOfSetoid (a : PartitionDiagram X) (σ : Setoid X) :
    (a * projOfSetoid σ).coker = a.coker ⊔ σ := by
  have h := ker_projOfSetoid_mul σ (star a)
  rw [← projOfSetoid_star σ, ← star_mul_eq, ker_star, ker_star] at h
  rwa [sup_comm] at h

theorem projOfSetoid_mul_eq_self_iff {σ : Setoid X} {a : PartitionDiagram X} :
    projOfSetoid σ * a = a ↔ σ ≤ a.ker := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hk := congrArg ker h; rw [ker_projOfSetoid_mul] at hk; exact hk ▸ le_sup_left
  · have hS : (projOfSetoid σ).coker ⊔ a.ker = a.ker := by
      rw [projOfSetoid_coker, sup_eq_right.mpr h]
    refine ext_rel_three (fun x y ↦ ?_) (fun x y ↦ ?_) (fun x y ↦ ?_)
    · rw [mul_rel_inl_inl_iff, projOfSetoid_ker, hS]
      refine ⟨?_, fun hxy ↦ Or.inr ⟨x, y, projOfSetoid_rel_iff.mpr (σ.refl' x),
        projOfSetoid_rel_iff.mpr (σ.refl' y), hxy⟩⟩
      rintro (hxy | ⟨_, _, h1, h2, hxy⟩); · exact h hxy
      exact a.ker.trans' (h (projOfSetoid_rel_iff.mp h1))
        (a.ker.trans' hxy (h (σ.symm' (projOfSetoid_rel_iff.mp h2))))
    · rw [mul_rel_inl_inr_iff, hS]
      refine ⟨fun ⟨_, _, h1, h2, hxy⟩ ↦ ?_, fun hxy ↦
        ⟨x, x, projOfSetoid_rel_iff.mpr (σ.refl' x), hxy, a.ker.refl' x⟩⟩
      exact a.rel_trans (h (projOfSetoid_rel_iff.mp h1)) (a.rel_trans hxy h2)
    · rw [mul_rel_inr_inr_iff, hS]
      refine ⟨?_, fun hxy ↦ Or.inl hxy⟩
      rintro (hxy | ⟨_, _, h1, h2, hxy⟩); · exact hxy
      exact a.rel_trans (a.rel_symm h1) (a.rel_trans hxy h2)

theorem mul_projOfSetoid_eq_self_iff {a : PartitionDiagram X} {σ : Setoid X} :
    a * projOfSetoid σ = a ↔ σ ≤ a.coker := by
  have h := projOfSetoid_mul_eq_self_iff (σ := σ) (a := star a)
  rw [← projOfSetoid_star σ, ← star_mul_eq, star_inj, ker_star] at h
  exact h

/-- The Ehresmann domain projection $D(a) = \mathrm{id}_{\ker(a)}$ of `a : PartitionDiagram X`. -/
def ehresmannD (a : PartitionDiagram X) : PartitionDiagram X := projOfSetoid a.ker

lemma ehresmannD_def (a : PartitionDiagram X) : a.ehresmannD = projOfSetoid a.ker := rfl

/-- The Ehresmann range projection $R(a) = \mathrm{id}_{\mathrm{coker}(a)}$
of `a : PartitionDiagram X`. -/
def ehresmannR (a : PartitionDiagram X) : PartitionDiagram X := projOfSetoid a.coker

lemma ehresmannR_def (a : PartitionDiagram X) : a.ehresmannR = projOfSetoid a.coker := rfl

@[simp] theorem ehresmannD_ker (a : PartitionDiagram X) : a.ehresmannD.ker = a.ker :=
  projOfSetoid_ker a.ker

@[simp] theorem ehresmannD_coker (a : PartitionDiagram X) : a.ehresmannD.coker = a.ker :=
  projOfSetoid_coker a.ker

@[simp] theorem ehresmannD_dom (a : PartitionDiagram X) : a.ehresmannD.dom = Set.univ :=
  projOfSetoid_dom a.ker

@[simp] theorem ehresmannD_codom (a : PartitionDiagram X) : a.ehresmannD.codom = Set.univ :=
  projOfSetoid_codom a.ker

@[simp] theorem ehresmannD_star (a : PartitionDiagram X) : star a.ehresmannD = a.ehresmannD :=
  projOfSetoid_star a.ker

theorem ehresmannD_mem_projections (a : PartitionDiagram X) :
    a.ehresmannD ∈ RegularStarSemigroup.projections (PartitionDiagram X) :=
  projOfSetoid_mem_projections a.ker

theorem ehresmannD_isIdempotentElem (a : PartitionDiagram X) : IsIdempotentElem a.ehresmannD :=
  projOfSetoid_isIdempotentElem a.ker

@[simp] theorem ehresmannR_ker (a : PartitionDiagram X) : a.ehresmannR.ker = a.coker :=
  projOfSetoid_ker a.coker

@[simp] theorem ehresmannR_coker (a : PartitionDiagram X) : a.ehresmannR.coker = a.coker :=
  projOfSetoid_coker a.coker

@[simp] theorem ehresmannR_dom (a : PartitionDiagram X) : a.ehresmannR.dom = Set.univ :=
  projOfSetoid_dom a.coker

@[simp] theorem ehresmannR_codom (a : PartitionDiagram X) : a.ehresmannR.codom = Set.univ :=
  projOfSetoid_codom a.coker

@[simp] theorem ehresmannR_star (a : PartitionDiagram X) : star a.ehresmannR = a.ehresmannR :=
  projOfSetoid_star a.coker

theorem ehresmannR_mem_projections (a : PartitionDiagram X) :
    a.ehresmannR ∈ RegularStarSemigroup.projections (PartitionDiagram X) :=
  projOfSetoid_mem_projections a.coker

theorem ehresmannR_isIdempotentElem (a : PartitionDiagram X) : IsIdempotentElem a.ehresmannR :=
  projOfSetoid_isIdempotentElem a.coker

@[simp] theorem ehresmannD_mul_self (a : PartitionDiagram X) : a.ehresmannD * a = a :=
  projOfSetoid_mul_eq_self_iff.mpr le_rfl

@[simp] theorem mul_ehresmannR_self (a : PartitionDiagram X) : a * a.ehresmannR = a :=
  mul_projOfSetoid_eq_self_iff.mpr le_rfl

theorem ehresmannD_mul_eq_self_iff {a b : PartitionDiagram X} :
    a.ehresmannD * b = b ↔ a.ker ≤ b.ker := projOfSetoid_mul_eq_self_iff

theorem mul_ehresmannR_eq_self_iff {a b : PartitionDiagram X} :
    b * a.ehresmannR = b ↔ a.coker ≤ b.coker := mul_projOfSetoid_eq_self_iff

theorem ker_ehresmannR_mul (a : PartitionDiagram X) :
    (a.ehresmannR * a).ker = a.coker ⊔ a.ker := ker_projOfSetoid_mul a.coker a

theorem coker_mul_ehresmannD (a : PartitionDiagram X) :
    (a * a.ehresmannD).coker = a.coker ⊔ a.ker := coker_mul_projOfSetoid a a.ker

end EhresmannProjections

/-! ### 4. NT-Reducing Ehresmann Singular Squares (`prop:ehresmann-pij`(2)) -/

section EhresmannSquares

variable {X : Type u}

private lemma natCard_quotient_lt_of_lt [Finite X] {r₁ r₂ : Setoid X} (hle : r₁ ≤ r₂)
    (hne : r₁ ≠ r₂) : Nat.card (Quotient r₂) < Nat.card (Quotient r₁) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (Quotient r₁)
  let _ := Fintype.ofFinite (Quotient r₂)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsurj : Function.Surjective (Setoid.map_of_le hle) :=
    Quotient.ind fun x ↦ ⟨Quotient.mk r₁ x, rfl⟩
  have hnot_inj : ¬ Function.Injective (Setoid.map_of_le hle) := fun hinj ↦ hne <|
    Setoid.ext fun x y ↦ ⟨fun h ↦ hle h, fun h ↦ Quotient.exact (hinj (Quotient.sound h))⟩
  exact Fintype.card_lt_of_surjective_not_injective (Setoid.map_of_le hle) hsurj hnot_inj

/-- Ehresmann RL singular square $\begin{pmatrix} f D(e) & f \\ e D(e) & e \end{pmatrix}$
singularised by $D(e)$ (`prop:ehresmann-pij`(2)). -/
theorem ehresmann_isRLSingularSquareWith {e f : PartitionDiagram X} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hLef : GreenL e f) (hker : e.ker ≤ f.ker) :
    IsRLSingularSquareWith (f * e.ehresmannD) f (e * e.ehresmannD) e e.ehresmannD :=
  isLRSingularSquareWith_of_greenL hf he (ehresmannD_isIdempotentElem e) hLef.symm
    (ehresmannD_mul_eq_self_iff.mpr hker) (ehresmannD_mul_self e)

/-- Strict non-transversal count reduction across an Ehresmann singular square when
$\ker(e) \ne \ker(f)$ and $\ker(e) \not\subseteq \mathrm{coker}(e)$ (`prop:ehresmann-pij`(2)). -/
theorem ehresmann_singularSquare_nt_lt [Finite X] {e f : PartitionDiagram X}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hLef : GreenL e f)
    (hker : e.ker ≤ f.ker) (hne : e.ker ≠ f.ker) (hnot : ¬ e.ker ≤ e.coker) :
    f.ntu < e.ntu ∧ (e * e.ehresmannD).ntd < e.ntd ∧
      (f * e.ehresmannD).ntTotal < e.ntTotal ∧ f.ntTotal < e.ntTotal ∧
      (e * e.ehresmannD).ntTotal < e.ntTotal := by
  have hsq := ehresmann_isRLSingularSquareWith he hf hLef hker
  have hsq_id := (isRLSingularSquareWith_iff.mp hsq).1
  have hrank_f : f.rank = e.rank := greenD_iff.mp (GreenL.greenD hLef).symm
  have hrank_eD : (e * e.ehresmannD).rank = e.rank :=
    greenD_iff.mp (GreenR.greenD hsq_id.2.2.2.2.2.1)
  have hntu_f : f.ntu < e.ntu := by
    have hlt := natCard_quotient_lt_of_lt hker hne
    rw [← f.ntu_add_rank, ← e.ntu_add_rank, hrank_f] at hlt; omega
  have hntd_eD : (e * e.ehresmannD).ntd < e.ntd := by
    have hle : e.coker ≤ (e * e.ehresmannD).coker := by
      rw [coker_mul_ehresmannD]; exact le_sup_left
    have hne' : e.coker ≠ (e * e.ehresmannD).coker := fun heq ↦
      hnot (by rw [heq, coker_mul_ehresmannD]; exact le_sup_right)
    have hlt := natCard_quotient_lt_of_lt hle hne'
    rw [← (e * e.ehresmannD).ntd_add_rank, ← e.ntd_add_rank, hrank_eD] at hlt; omega
  have hntu_fD : (f * e.ehresmannD).ntu = f.ntu := ntu_eq_of_greenR hsq_id.2.2.2.2.1
  have hntd_f : f.ntd = e.ntd := ntd_eq_of_greenL hLef.symm
  have hntu_eD : (e * e.ehresmannD).ntu = e.ntu := ntu_eq_of_greenR hsq_id.2.2.2.2.2.1
  have hntd_fD : (f * e.ehresmannD).ntd = (e * e.ehresmannD).ntd :=
    ntd_eq_of_greenL hsq_id.2.2.2.2.2.2.1
  refine ⟨hntu_f, hntd_eD, ?_, ?_, ?_⟩
  · rw [ntTotal_def, ntTotal_def, hntu_fD, hntd_fD]; omega
  · rw [ntTotal_def, ntTotal_def, hntd_f]; omega
  · rw [ntTotal_def, ntTotal_def, hntu_eD]; omega

/-- Canonical doubly singular Ehresmann square
$\begin{pmatrix} R(e) e D(e) & R(e) e \\ e D(e) & e \end{pmatrix}$, RL-singularised by $D(e)$
and DU-singularised by $R(e)$ (`prop:ehresmann-pij`(2)). -/
theorem ehresmann_canonical_isRL_and_isDUSingularSquareWith {e : PartitionDiagram X}
    (he : IsIdempotentElem e) :
    IsRLSingularSquareWith (e.ehresmannR * e * e.ehresmannD) (e.ehresmannR * e)
      (e * e.ehresmannD) e e.ehresmannD ∧
    IsDUSingularSquareWith (e.ehresmannR * e * e.ehresmannD) (e.ehresmannR * e)
      (e * e.ehresmannD) e e.ehresmannR := by
  have hRe_idem : IsIdempotentElem (e.ehresmannR * e) := by
    rw [IsIdempotentElem, mul_assoc e.ehresmannR e (e.ehresmannR * e),
      ← mul_assoc e e.ehresmannR e, mul_ehresmannR_self, he.eq]
  have hL : GreenL e (e.ehresmannR * e) :=
    ⟨⟨e, (WithOne.coe_mul e (e.ehresmannR * e)).symm.trans (congrArg _ (by
        rw [← mul_assoc, mul_ehresmannR_self, he.eq]))⟩,
     greenLLE_mul_left e.ehresmannR e⟩
  have hker : e.ker ≤ (e.ehresmannR * e).ker := by rw [ker_ehresmannR_mul]; exact le_sup_right
  have hRL := ehresmann_isRLSingularSquareWith he hRe_idem hL hker
  refine ⟨hRL, isDUSingularSquareWith_iff.mpr ⟨(isRLSingularSquareWith_iff.mp hRL).1,
    ehresmannR_isIdempotentElem e, ?_, mul_ehresmannR_self e,
    (mul_assoc e.ehresmannR e e.ehresmannD).symm, rfl⟩⟩
  rw [mul_ehresmannR_eq_self_iff, coker_mul_ehresmannD]; exact le_sup_left

end EhresmannSquares

/-! ### 5. The $\mathcal{P}_X^{i, j}$ Submonoid and Isomorphism
(`def:ehresmann-pij`(3), `prop:ehresmann-pij`(3)) -/

section PijSubmonoid

variable {X : Type u}

/-- The subsemigroup $\mathcal{P}_X^{i, j} = \{a \in \mathcal{P}_X \mid (i, j) \in \ker(a) \land
(i, j) \in \mathrm{coker}(a)\}$. -/
def pijSubsemigroup (X : Type u) (i j : X) : Subsemigroup (PartitionDiagram X) where
  carrier := {a | a.ker i j ∧ a.coker i j}
  mul_mem' ha hb := ⟨ker_le_ker_mul _ _ ha.1, coker_le_coker_mul _ _ hb.2⟩

@[simp, grind =] theorem mem_pijSubsemigroup_iff {i j : X} {a : PartitionDiagram X} :
    a ∈ pijSubsemigroup X i j ↔ a.ker i j ∧ a.coker i j := Iff.rfl

theorem star_mem_pijSubsemigroup {i j : X} {a : PartitionDiagram X}
    (ha : a ∈ pijSubsemigroup X i j) : star a ∈ pijSubsemigroup X i j := by
  rw [mem_pijSubsemigroup_iff, ker_star, coker_star]; exact ⟨ha.2, ha.1⟩

/-- Equivalence relation on `X` identifying `i` and `j` (and fixing all other elements). -/
noncomputable def pairSetoid (i j : X) : Setoid X :=
  let _ := Classical.decEq X
  Setoid.ker (fun x ↦ if x = j then i else x)

lemma pairSetoid_def (i j : X) : pairSetoid i j =
    (let _ := Classical.decEq X; Setoid.ker (fun x ↦ if x = j then i else x)) := rfl

private lemma pairSetoid_le {i j : X} {r : Setoid X} (h : r i j) :
    pairSetoid i j ≤ r := fun x y hxy ↦ by
  classical
  rw [pairSetoid_def] at hxy
  change (if x = j then i else x) = (if y = j then i else y) at hxy
  by_cases hx : x = j <;> by_cases hy : y = j <;> simp only [hx, hy, ↓reduceIte] at hxy
  · rw [hx, hy]
  · rw [hx, ← hxy]; exact r.symm' h
  · rw [hy, hxy]; exact h
  · rw [hxy]

/-- The local identity of `pijSubsemigroup X i j`,
namely $\mathrm{id}_{\Delta_X \cup \{(i, j), (j, i)\}}$. -/
noncomputable def pijOne (i j : X) : pijSubsemigroup X i j :=
  ⟨projOfSetoid (pairSetoid i j), by
    rw [mem_pijSubsemigroup_iff, projOfSetoid_ker, projOfSetoid_coker, pairSetoid_def]
    simp only [Setoid.ker_def]
    exact ⟨by split_ifs <;> simp_all, by split_ifs <;> simp_all⟩⟩

lemma pijOne_val (i j : X) : (pijOne i j).1 = projOfSetoid (pairSetoid i j) := rfl

noncomputable instance instMonoidPijSubsemigroup (i j : X) : Monoid (pijSubsemigroup X i j) where
  one := pijOne i j
  one_mul a := Subtype.ext (by
    change (pijOne i j).1 * a.1 = a.1; rw [pijOne_val]
    exact projOfSetoid_mul_eq_self_iff.mpr (pairSetoid_le a.2.1))
  mul_one a := Subtype.ext (by
    change a.1 * (pijOne i j).1 = a.1; rw [pijOne_val]
    exact mul_projOfSetoid_eq_self_iff.mpr (pairSetoid_le a.2.2))

@[simp] theorem coe_one_pijSubsemigroup (i j : X) :
    ((1 : pijSubsemigroup X i j) : PartitionDiagram X) = (pijOne i j).1 := rfl

instance instStarMulPijSubsemigroup (i j : X) : StarMul (pijSubsemigroup X i j) where
  star a := ⟨star a.1, star_mem_pijSubsemigroup a.2⟩
  star_involutive a := Subtype.ext (star_star a.1)
  star_mul a b := Subtype.ext (star_mul a.1 b.1)

@[simp] theorem coe_star_pijSubsemigroup {i j : X} (a : pijSubsemigroup X i j) :
    ((star a : pijSubsemigroup X i j) : PartitionDiagram X) = star a.1 := rfl

instance instRegularStarSemigroupPijSubsemigroup (i j : X) :
    RegularStarSemigroup (pijSubsemigroup X i j) where
  mul_star_mul_self a := Subtype.ext (mul_star_mul_self_eq a.1)

/-- Retraction `X → {y : X // y ≠ j}` sending `j` to `i` and fixing `y ≠ j`. -/
noncomputable def dropProj {i j : X} (hij : i ≠ j) (x : X) : {y : X // y ≠ j} :=
  let _ := Classical.decEq X
  if h : x = j then ⟨i, hij⟩ else ⟨x, h⟩

lemma dropProj_def {i j : X} (hij : i ≠ j) (x : X) : dropProj hij x =
    (let _ := Classical.decEq X; if h : x = j then ⟨i, hij⟩ else ⟨x, h⟩) := rfl

@[simp] theorem dropProj_coe {i j : X} (hij : i ≠ j) (y : {y : X // y ≠ j}) :
    dropProj hij y.1 = y := by
  classical
  dsimp only [dropProj]; simp only [y.2, ↓reduceDIte]

@[simp] theorem dropProj_self_left {i j : X} (hij : i ≠ j) :
    dropProj hij i = ⟨i, hij⟩ := by
  classical
  dsimp only [dropProj]; simp only [hij, ↓reduceDIte]

@[simp] theorem dropProj_self_right {i j : X} (hij : i ≠ j) :
    dropProj hij j = ⟨i, hij⟩ := by
  classical
  dsimp only [dropProj]; simp only [↓reduceDIte]

private lemma rel_dropProj_of_mem {i j : X} (hij : i ≠ j) {a : PartitionDiagram X}
    (ha : a ∈ pijSubsemigroup X i j) (u : X ⊕ X) :
    a.Rel (Sum.map (fun x ↦ (dropProj hij x).1) (fun x ↦ (dropProj hij x).1) u) u := by
  classical
  rcases u with x | x <;> dsimp only [Sum.map_inl, Sum.map_inr, dropProj] <;>
    by_cases hx : x = j <;> simp only [hx, ↓reduceDIte]
  · exact ha.1
  · exact a.rel_refl _
  · exact ha.2
  · exact a.rel_refl _

/-- Canonical $*$-monoid isomorphism $\mathcal{P}_X^{i, j} \simeq^* \mathcal{P}_{X \setminus \{j\}}$
for distinct `i ≠ j` in `X` (`prop:ehresmann-pij`(3)). -/
noncomputable def pijSubmonoidMulEquiv {i j : X} (hij : i ≠ j) :
    pijSubsemigroup X i j ≃* PartitionDiagram {y : X // y ≠ j} where
  toFun a := a.1.restrict {y : X | y ≠ j}
  invFun b := ⟨⟨b.toSetoid.comap (Sum.map (dropProj hij) (dropProj hij))⟩, by
    refine ⟨?_, ?_⟩
    · change b.Rel (Sum.inl (dropProj hij i)) (Sum.inl (dropProj hij j))
      rw [dropProj_self_left, dropProj_self_right]
    · change b.Rel (Sum.inr (dropProj hij i)) (Sum.inr (dropProj hij j))
      rw [dropProj_self_left, dropProj_self_right]⟩
  left_inv a := Subtype.ext <| ext_rel_iff.mpr fun u v ↦ by
    change a.1.Rel (Sum.map Subtype.val Subtype.val (Sum.map (dropProj hij) (dropProj hij) u))
      (Sum.map Subtype.val Subtype.val (Sum.map (dropProj hij) (dropProj hij) v)) ↔ a.1.Rel u v
    rw [Sum.map_map, Sum.map_map]
    have hu := rel_dropProj_of_mem hij a.2 u
    have hv := rel_dropProj_of_mem hij a.2 v
    exact ⟨fun h ↦ a.1.rel_trans (a.1.rel_symm hu) (a.1.rel_trans h hv),
      fun h ↦ a.1.rel_trans hu (a.1.rel_trans h (a.1.rel_symm hv))⟩
  right_inv b := ext_rel_iff.mpr fun u v ↦ by
    change b.Rel (Sum.map (dropProj hij) (dropProj hij) (Sum.map Subtype.val Subtype.val u))
      (Sum.map (dropProj hij) (dropProj hij) (Sum.map Subtype.val Subtype.val v)) ↔ b.Rel u v
    rcases u with u | u <;> rcases v with v | v <;> simp [dropProj_coe]
  map_mul' a b := by
    let Y := {y : X // y ≠ j}
    let a' : PartitionDiagram Y := a.1.restrict {y : X | y ≠ j}
    let b' : PartitionDiagram Y := b.1.restrict {y : X | y ≠ j}
    have hle : prodGraphSetoid a' b' ≤
        (prodGraphSetoid a.1 b.1).comap (fun p : Fin 3 × Y ↦ (p.1, p.2.1)) := by
      rw [prodGraphSetoid_def]; refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
      · rintro (y | y) (y' | y') h <;> exact (le_prodUpper a.1 b.1) h
      · rintro (y | y) (y' | y') h <;> exact (le_prodLower a.1 b.1) h
    have hge : prodGraphSetoid a.1 b.1 ≤
        (prodGraphSetoid a' b').comap (fun p : Fin 3 × X ↦ (p.1, dropProj hij p.2)) := by
      have ha_rel : ∀ u v : X ⊕ X, a.1.Rel u v →
          a'.Rel (Sum.map (dropProj hij) (dropProj hij) u)
            (Sum.map (dropProj hij) (dropProj hij) v) := fun u v h ↦ by
        rw [restrict_rel_iff, Sum.map_map, Sum.map_map]
        exact a.1.rel_trans (rel_dropProj_of_mem hij a.2 u)
          (a.1.rel_trans h (a.1.rel_symm (rel_dropProj_of_mem hij a.2 v)))
      have hb_rel : ∀ u v : X ⊕ X, b.1.Rel u v →
          b'.Rel (Sum.map (dropProj hij) (dropProj hij) u)
            (Sum.map (dropProj hij) (dropProj hij) v) := fun u v h ↦ by
        rw [restrict_rel_iff, Sum.map_map, Sum.map_map]
        exact b.1.rel_trans (rel_dropProj_of_mem hij b.2 u)
          (b.1.rel_trans h (b.1.rel_symm (rel_dropProj_of_mem hij b.2 v)))
      rw [prodGraphSetoid_def]; refine sup_le ?_ ?_ <;> rw [Setoid.gc_map_comap.le_iff_le]
      · rintro (x | x) (x' | x') h <;> exact (le_prodUpper a' b') (ha_rel _ _ h)
      · rintro (x | x) (x' | x') h <;> exact (le_prodLower a' b') (hb_rel _ _ h)
    refine ext_rel_iff.mpr fun u v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := hge (mul_rel_iff.mp h)
      change (prodGraphSetoid a' b') _ _ at h'
      rcases u with u | u <;> rcases v with v | v
      · simp only [Sum.map_inl, Sum.elim_inl, dropProj_coe] at h'; exact mul_rel_iff.mpr h'
      · simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, dropProj_coe] at h'
        exact mul_rel_iff.mpr h'
      · simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, dropProj_coe] at h'
        exact mul_rel_iff.mpr h'
      · simp only [Sum.map_inr, Sum.elim_inr, dropProj_coe] at h'; exact mul_rel_iff.mpr h'
    · have h' := hle (mul_rel_iff.mp h)
      change (prodGraphSetoid a.1 b.1) _ _ at h'
      rcases u with u | u <;> rcases v with v | v <;> exact mul_rel_iff.mpr h'

@[simp] theorem pijSubmonoidMulEquiv_apply {i j : X} (hij : i ≠ j)
    (a : pijSubsemigroup X i j) :
    pijSubmonoidMulEquiv hij a = a.1.restrict {y : X | y ≠ j} := rfl

theorem pijSubmonoidMulEquiv_rel_iff {i j : X} (hij : i ≠ j)
    (a : pijSubsemigroup X i j) (u v : {y : X // y ≠ j} ⊕ {y : X // y ≠ j}) :
    (pijSubmonoidMulEquiv hij a).Rel u v ↔
      a.1.Rel (Sum.map Subtype.val Subtype.val u) (Sum.map Subtype.val Subtype.val v) := Iff.rfl

theorem pijSubmonoidMulEquiv_star {i j : X} (hij : i ≠ j) (a : pijSubsemigroup X i j) :
    pijSubmonoidMulEquiv hij (star a) = star (pijSubmonoidMulEquiv hij a) :=
  ext_rel_iff.mpr fun u v ↦ by rcases u with x | x <;> rcases v with y | y <;> rfl

theorem pijSubmonoidMulEquiv_mem_projections_iff {i j : X} (hij : i ≠ j)
    {a : pijSubsemigroup X i j} :
    pijSubmonoidMulEquiv hij a ∈ RegularStarSemigroup.projections _ ↔
      a.1 ∈ RegularStarSemigroup.projections (PartitionDiagram X) := by
  simp only [RegularStarSemigroup.mem_projections_iff,
    ← pijSubmonoidMulEquiv_star, ← map_mul, (pijSubmonoidMulEquiv hij).injective.eq_iff,
    Subtype.ext_iff, MulMemClass.coe_mul, coe_star_pijSubsemigroup]

theorem pijSubmonoidMulEquiv_isIdempotentElem_iff {i j : X} (hij : i ≠ j)
    {a : pijSubsemigroup X i j} :
    IsIdempotentElem (pijSubmonoidMulEquiv hij a) ↔ IsIdempotentElem a.1 := by
  simp only [IsIdempotentElem, ← map_mul, (pijSubmonoidMulEquiv hij).injective.eq_iff,
    Subtype.ext_iff, MulMemClass.coe_mul]

theorem pijSubmonoidMulEquiv_isSingularSquare_iff {i j : X} (hij : i ≠ j)
    {a b c d : pijSubsemigroup X i j} :
    IsSingularSquare (pijSubmonoidMulEquiv hij a) (pijSubmonoidMulEquiv hij b)
      (pijSubmonoidMulEquiv hij c) (pijSubmonoidMulEquiv hij d) ↔
      IsSingularSquare a b c d :=
  (pijSubmonoidMulEquiv hij).isSingularSquare_iff

private lemma dropProj_mem_dom {i j : X} (hij : i ≠ j) {a : pijSubsemigroup X i j} {x : X}
    (hx : x ∈ a.1.dom) : dropProj hij x ∈ (pijSubmonoidMulEquiv hij a).dom := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨dropProj hij z, ?_⟩
  rw [pijSubmonoidMulEquiv_rel_iff]
  exact a.1.rel_trans (rel_dropProj_of_mem hij a.2 (Sum.inl x))
    (a.1.rel_trans hz (a.1.rel_symm (rel_dropProj_of_mem hij a.2 (Sum.inr z))))

private lemma val_mem_dom_of_mem_pijDom {i j : X} (hij : i ≠ j) {a : pijSubsemigroup X i j}
    {y : {y : X // y ≠ j}} (hy : y ∈ (pijSubmonoidMulEquiv hij a).dom) : y.1 ∈ a.1.dom := by
  obtain ⟨z, hz⟩ := hy
  exact ⟨z.1, (pijSubmonoidMulEquiv_rel_iff hij a _ _).mp hz⟩

theorem pijSubmonoidMulEquiv_rank {i j : X} (hij : i ≠ j) (a : pijSubsemigroup X i j) :
    (pijSubmonoidMulEquiv hij a).rank = a.1.rank := by
  let b := pijSubmonoidMulEquiv hij a
  rw [rank_eq_natCard_dom_quotKer, rank_eq_natCard_dom_quotKer]
  refine Nat.card_congr
    { toFun := Quotient.lift (fun y ↦ Quotient.mk _ ⟨y.1.1, val_mem_dom_of_mem_pijDom hij y.2⟩)
        fun _ _ h ↦ Quotient.sound ((pijSubmonoidMulEquiv_rel_iff hij a _ _).mp h)
      invFun := Quotient.lift (fun x ↦ Quotient.mk _ ⟨dropProj hij x.1, dropProj_mem_dom hij x.2⟩)
        fun x₁ x₂ h ↦ Quotient.sound <| by
          change a.1.Rel (Sum.inl (dropProj hij x₁.1).1) (Sum.inl (dropProj hij x₂.1).1)
          exact a.1.rel_trans (rel_dropProj_of_mem hij a.2 (Sum.inl x₁.1))
            (a.1.rel_trans h (a.1.rel_symm (rel_dropProj_of_mem hij a.2 (Sum.inl x₂.1))))
      left_inv := Quotient.ind fun y ↦ Quotient.sound (by
        change b.Rel (Sum.inl (dropProj hij y.1.1)) (Sum.inl y.1)
        rw [dropProj_coe])
      right_inv := Quotient.ind fun x ↦ Quotient.sound (rel_dropProj_of_mem hij a.2 (Sum.inl x.1)) }

theorem pijSubmonoidMulEquiv_ntu {i j : X} (hij : i ≠ j) (a : pijSubsemigroup X i j) :
    (pijSubmonoidMulEquiv hij a).ntu = a.1.ntu := by
  let b := pijSubmonoidMulEquiv hij a
  have h1 : ∀ {x : X}, x ∉ a.1.dom → dropProj hij x ∉ b.dom := fun {x} hx hb ↦
    hx (let ⟨z, hz⟩ := val_mem_dom_of_mem_pijDom hij hb
        ⟨z, a.1.rel_trans (a.1.rel_symm (rel_dropProj_of_mem hij a.2 (Sum.inl x))) hz⟩)
  have h2 : ∀ {y : {y : X // y ≠ j}}, y ∉ b.dom → y.1 ∉ a.1.dom := fun {y} hy ha ↦ by
    have h' := dropProj_mem_dom hij ha; rw [dropProj_coe] at h'; exact hy h'
  rw [ntu_def, ntu_def]
  refine Nat.card_congr
    { toFun := Quotient.lift (fun y ↦ Quotient.mk _ ⟨y.1.1, h2 y.2⟩)
        fun _ _ h ↦ Quotient.sound ((pijSubmonoidMulEquiv_rel_iff hij a _ _).mp h)
      invFun := Quotient.lift (fun x ↦ Quotient.mk _ ⟨dropProj hij x.1, h1 x.2⟩)
        fun x₁ x₂ h ↦ Quotient.sound <| by
          change a.1.Rel (Sum.inl (dropProj hij x₁.1).1) (Sum.inl (dropProj hij x₂.1).1)
          exact a.1.rel_trans (rel_dropProj_of_mem hij a.2 (Sum.inl x₁.1))
            (a.1.rel_trans h (a.1.rel_symm (rel_dropProj_of_mem hij a.2 (Sum.inl x₂.1))))
      left_inv := Quotient.ind fun y ↦ Quotient.sound (by
        change b.Rel (Sum.inl (dropProj hij y.1.1)) (Sum.inl y.1)
        rw [dropProj_coe])
      right_inv := Quotient.ind fun x ↦ Quotient.sound (rel_dropProj_of_mem hij a.2 (Sum.inl x.1)) }

theorem pijSubmonoidMulEquiv_ntd {i j : X} (hij : i ≠ j) (a : pijSubsemigroup X i j) :
    (pijSubmonoidMulEquiv hij a).ntd = a.1.ntd := by
  simpa only [ntu_star, pijSubmonoidMulEquiv_star, coe_star_pijSubsemigroup] using
    pijSubmonoidMulEquiv_ntu hij (star a)

/-- Specialization of `pijSubmonoidMulEquiv` on `Fin (n + 1)` to `PartitionDiagram (Fin n)`
(`prop:ehresmann-pij`(3)). -/
noncomputable def pijFinMulEquiv {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    pijSubsemigroup (Fin (n + 1)) i j ≃* PartitionDiagram (Fin n) :=
  (pijSubmonoidMulEquiv hij).trans (congr (finSuccAboveEquiv j).symm)

end PijSubmonoid

/-! ### 6. `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `Fin 3`: `singleTransversal {0, 1} {1, 2}` yields a
canonical Ehresmann singular square with strictly smaller non-transversal counts on the remaining
three corners. -/
theorem exists_ehresmann_singularSquare_nt_lt_fin3 :
    ∃ e : PartitionDiagram (Fin 3), IsIdempotentElem e ∧
      IsRLSingularSquareWith (e.ehresmannR * e * e.ehresmannD) (e.ehresmannR * e)
        (e * e.ehresmannD) e e.ehresmannD ∧
      IsDUSingularSquareWith (e.ehresmannR * e * e.ehresmannD) (e.ehresmannR * e)
        (e * e.ehresmannD) e e.ehresmannR ∧
      (e.ehresmannR * e).ntu < e.ntu ∧ (e * e.ehresmannD).ntd < e.ntd ∧
      (e.ehresmannR * e * e.ehresmannD).ntTotal < e.ntTotal := by
  let e : PartitionDiagram (Fin 3) := singleTransversal {0, 1} {1, 2}
  have he : IsIdempotentElem e :=
    isIdempotentElem_singleTransversal fun _ _ ↦ ⟨1, by simp, by simp⟩
  have hker_01 : e.ker 0 1 := by
    rw [ker_rel_iff]; dsimp only [e]; rw [singleTransversal_def, rel_def]
    have h0 : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
    have h1 : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
    change Setoid.ker _ (Sum.inl 0) (Sum.inl 1)
    simp only [Setoid.ker_def, Sum.elim_inl, h0, h1, ↓reduceIte]
  have hcok_12 : e.coker 1 2 := by
    rw [coker_rel_iff]; dsimp only [e]; rw [singleTransversal_def, rel_def]
    have h1 : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by simp
    have h2 : (2 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by simp
    change Setoid.ker _ (Sum.inr 1) (Sum.inr 2)
    simp only [Setoid.ker_def, Sum.elim_inr, h1, h2, ↓reduceIte]
  have hnot_kc : ¬ e.ker ≤ e.coker := fun h ↦ by
    have hc := h hker_01
    rw [coker_rel_iff] at hc; dsimp only [e] at hc; rw [singleTransversal_def, rel_def] at hc
    have h0 : (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3)) := by simp
    have h1 : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := by simp
    change Setoid.ker _ (Sum.inr 0) (Sum.inr 1) at hc
    simp only [Setoid.ker_def, Sum.elim_inr, h0, h1, ↓reduceIte] at hc
    cases hc
  have hnot_ck : ¬ e.coker ≤ e.ker := fun h ↦ by
    have hk := h hcok_12
    rw [ker_rel_iff] at hk; dsimp only [e] at hk; rw [singleTransversal_def, rel_def] at hk
    have h1 : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
    have h2 : (2 : Fin 3) ∉ ({0, 1} : Set (Fin 3)) := by simp
    change Setoid.ker _ (Sum.inl 1) (Sum.inl 2) at hk
    simp only [Setoid.ker_def, Sum.elim_inl, h1, h2, ↓reduceIte] at hk
    cases hk
  have hsq := ehresmann_canonical_isRL_and_isDUSingularSquareWith he
  have hsq_id := (isRLSingularSquareWith_iff.mp hsq.1).1
  have hRe_idem : IsIdempotentElem (e.ehresmannR * e) := hsq_id.2.1
  have hL : GreenL e (e.ehresmannR * e) := hsq_id.2.2.2.2.2.2.2.symm
  have hker : e.ker ≤ (e.ehresmannR * e).ker := by rw [ker_ehresmannR_mul]; exact le_sup_right
  have hne : e.ker ≠ (e.ehresmannR * e).ker := fun heq ↦
    hnot_ck (by rw [heq, ker_ehresmannR_mul]; exact le_sup_left)
  have hlt := ehresmann_singularSquare_nt_lt he hRe_idem hL hker hne hnot_kc
  exact ⟨e, he, hsq.1, hsq.2, hlt.1, hlt.2.1, hlt.2.2.1⟩

/-- Negative `[Nontrivial]` witness on `Fin 3`: `1 ∉ pijSubsemigroup (Fin 3) 0 1`, and a
projection does not strictly reduce `ntd` under right multiplication by `ehresmannD`. -/
theorem exists_not_mem_pijSubsemigroup_fin3 :
    (1 : PartitionDiagram (Fin 3)) ∉ pijSubsemigroup (Fin 3) 0 1 ∧
      ∀ p : PartitionDiagram (Fin 3),
        p ∈ RegularStarSemigroup.projections (PartitionDiagram (Fin 3)) →
        (p * p.ehresmannD).ntd = p.ntd := by
  refine ⟨fun h ↦ absurd (show (0 : Fin 3) = 1 from (mem_pijSubsemigroup_iff.mp h).1)
    (by decide), fun p hp ↦ ?_⟩
  have hk : p.ker = p.coker := (mem_projections_iff.mp hp).1
  have hmul : p * p.ehresmannD = p := by
    rw [ehresmannD_def, hk, ← ehresmannR_def, mul_ehresmannR_self]
  rw [hmul]

end Witnesses

end PartitionDiagram

end Semigroup
