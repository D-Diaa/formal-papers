module

public import PaperLib.Order.Partition.Noncrossing
public import PaperLib.Order.Partition.Pairing
public import PaperLib.Order.Partition.BipartitePairing
public import PaperLib.Order.Partition.Join
public import PaperLib.Order.Partition.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace

/-!
# Involution-Colored Noncrossing Pairings and Temperley–Lieb Diagram Category

This module develops the unified involution-colored noncrossing pairing calculus and
Temperley–Lieb morphism spaces on `EuclideanSpace ℂ (Fin k → Fin N)` for an arbitrary color
alphabet `α` equipped with an involution `inv : α → α`.

- Specializing to `α = Unit`, `inv = id` recovers uncolored noncrossing pairings `NC₂(k)`.
- Specializing to `α = Bool`, `inv = Bool.not` recovers bipartite noncrossing pairings `NC₂(k, c)`.

## Main definitions

- `PaperLib.CStarAlgebra.IsInvPairing`, `PaperLib.CStarAlgebra.invPairings`,
  `PaperLib.CStarAlgebra.invPartVec`, and `PaperLib.CStarAlgebra.invPartSpan`.
- `PaperLib.CStarAlgebra.cupAdjCLM` and `PaperLib.CStarAlgebra.capAdjCLM`: adjacent cup and cap
  operators.
- `PaperLib.CStarAlgebra.bendOp`, `PaperLib.CStarAlgebra.diagramOp`, and
  `PaperLib.CStarAlgebra.tlHomSpace`: Frobenius bending, diagram operators, and colored
  Temperley–Lieb morphism spaces.

## Main results

- `PaperLib.CStarAlgebra.starProjection_comp_cupAdjCLM` and
  `PaperLib.CStarAlgebra.capAdjCLM_comp_starProjection`: projection intertwining with adjacent
  cups and caps.
- `PaperLib.CStarAlgebra.inner_bendOp` and `PaperLib.CStarAlgebra.tlHomSpace_eq_span_diagramOp`:
  Hilbert–Schmidt isometry of bending and diagram-operator spanning of `tlHomSpace`.

## References

- T. Banica, *Théorie des représentations du groupe quantique compact libre $O(n)$*,
  C. R. Acad. Sci. Paris Sér. I Math. **322** (1996), 241–244.
- T. Banica, *Le groupe quantique compact libre $U(n)$*,
  Commun. Math. Phys. **190** (1997), 143–172.
- T. Banica and R. Speicher, *Liberation of orthogonal Lie groups*,
  Adv. Math. **222** (2009), 1461–1501.
-/

public section

namespace PaperLib.CStarAlgebra

open scoped ComplexOrder InnerProductSpace

/-! ### Section 1: Involution-Colored Noncrossing Pairings and Partition Vectors -/

/-- A partition `π` of `Fin k` is an involution-colored noncrossing pairing for color word
`c : Fin k → α` and involution `inv : α → α` if `π` is noncrossing, every block has size `2`,
and paired elements have involution-opposite colors. -/
def IsInvPairing {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α)
    (π : Finpartition (Finset.univ : Finset (Fin k))) : Prop :=
  π.IsNoncrossing ∧ π.IsPairing ∧ ∀ {a b : Fin k}, {a, b} ∈ π.parts → c a = inv (c b)

/-- Characterization of involution-colored noncrossing pairings. -/
theorem isInvPairing_iff {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α)
    (π : Finpartition (Finset.univ : Finset (Fin k))) :
    IsInvPairing inv c π ↔
      π.IsNoncrossing ∧ π.IsPairing ∧ ∀ {a b : Fin k}, {a, b} ∈ π.parts → c a = inv (c b) :=
  Iff.rfl

/-- For `α = Unit` and `inv = id`, `IsInvPairing` reduces to uncolored noncrossing pairings. -/
theorem isInvPairing_unit_iff {k : ℕ} (c : Fin k → Unit)
    (π : Finpartition (Finset.univ : Finset (Fin k))) :
    IsInvPairing id c π ↔ π.IsNoncrossing ∧ π.IsPairing := by
  simp [isInvPairing_iff]

/-- For `α = Bool` and `inv = Bool.not`, `IsInvPairing` reduces to bipartite noncrossing
pairings. -/
theorem isInvPairing_bool_iff {k : ℕ} (c : Fin k → Bool)
    (π : Finpartition (Finset.univ : Finset (Fin k))) :
    IsInvPairing Bool.not c π ↔ π.IsNoncrossing ∧ π.IsBipartitePairing c := by
  simp only [isInvPairing_iff, Finpartition.isBipartitePairing_iff]
  constructor
  · rintro ⟨hnc, hp, hcol⟩
    refine ⟨hnc, hp, fun a b hab ↦ ?_⟩
    have h := hcol hab
    cases ha : c a <;> cases hb : c b <;> simp_all
  · rintro ⟨hnc, hp, hcol⟩
    refine ⟨hnc, hp, fun {a b} hab ↦ ?_⟩
    have h := hcol hab
    cases ha : c a <;> cases hb : c b <;> simp_all

/-- The finite set of all involution-colored noncrossing pairings for color word `c`. -/
noncomputable def invPairings {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α) :
    Finset (Finpartition (Finset.univ : Finset (Fin k))) :=
  @Finset.filter _ (IsInvPairing inv c) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_invPairings {α : Type*} {inv : α → α} {k : ℕ} {c : Fin k → α}
    {π : Finpartition (Finset.univ : Finset (Fin k))} :
    π ∈ invPairings inv c ↔ IsInvPairing inv c π := by
  classical
  simp [invPairings]

/-- The partition vector `ξ_π ∈ EuclideanSpace ℂ (Fin k → Fin N)` associated to a partition `π`
of `Fin k`, given by the Kronecker delta of `π.toSetoid`. -/
noncomputable def invPartVec (N : ℕ) {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k))) :
    EuclideanSpace ℂ (Fin k → Fin N) :=
  WithLp.toLp 2 (fun i : Fin k → Fin N ↦
    (Setoid.kroneckerDelta (R := ℂ) π.toSetoid
      (fun a : ↥(Finset.univ : Finset (Fin k)) ↦ i a.1)))

@[simp]
theorem invPartVec_apply (N : ℕ) {k : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin k))) (i : Fin k → Fin N) :
    invPartVec N π i =
      Setoid.kroneckerDelta (R := ℂ) π.toSetoid
        (fun a : ↥(Finset.univ : Finset (Fin k)) ↦ i a.1) := by
  simp [invPartVec]

/-- The linear span of involution-colored noncrossing pairing vectors in
`EuclideanSpace ℂ (Fin k → Fin N)`. -/
noncomputable def invPartSpan (N : ℕ) {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α) :
    Submodule ℂ (EuclideanSpace ℂ (Fin k → Fin N)) :=
  Submodule.span ℂ (invPartVec N '' (invPairings inv c : Set _))

theorem invPartSpan_def (N : ℕ) {α : Type*} (inv : α → α) {k : ℕ} (c : Fin k → α) :
    invPartSpan N inv c = Submodule.span ℂ (invPartVec N '' (invPairings inv c : Set _)) := by
  simp [invPartSpan]

theorem invPartVec_mem_invPartSpan (N : ℕ) {α : Type*} {inv : α → α} {k : ℕ} {c : Fin k → α}
    {π : Finpartition (Finset.univ : Finset (Fin k))} (hπ : π ∈ invPairings inv c) :
    invPartVec N π ∈ invPartSpan N inv c :=
  Submodule.subset_span ⟨π, hπ, rfl⟩

/-! ### Private Pairing-Involution Machinery -/

/-- Build a pairing `Finpartition (Finset.univ : Finset (Fin n))` from a fixed-point-free
involution `f : Fin n → Fin n`. -/
private def mkPairingOfInv {n : ℕ} (f : Fin n → Fin n)
    (hinv : Function.Involutive f) (_hne : ∀ x, f x ≠ x) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := Finset.univ.image fun x : Fin n ↦ ({x, f x} : Finset (Fin n))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨x, -, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨y, -, rfl⟩
    change Disjoint ({x, f x} : Finset (Fin n)) {y, f y}
    rw [Finset.disjoint_left]
    intro z hzA hzB
    apply hAB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzA hzB
    rcases hzA with rfl | rfl <;> rcases hzB with rfl | hzy
    · rfl
    · rw [hzy, hinv y, Finset.pair_comm]
    · rw [hinv x, Finset.pair_comm]
    · have : x = y := hinv.injective hzy
      rw [this]
  sup_parts := by
    ext x
    rw [Finset.sup_eq_biUnion]
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨{x, f x}, ⟨x, rfl⟩, Finset.mem_insert_self x _⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x h
    have hx : x ∈ ({x, f x} : Finset (Fin n)) := Finset.mem_insert_self x _
    rw [h] at hx
    exact Finset.notMem_empty x hx

private theorem mem_parts_mkPairingOfInv {n : ℕ} {f : Fin n → Fin n}
    (hinv : Function.Involutive f) (hne : ∀ x, f x ≠ x) {B : Finset (Fin n)} :
    B ∈ (mkPairingOfInv f hinv hne).parts ↔ ∃ x : Fin n, {x, f x} = B := by
  simp [mkPairingOfInv]

private theorem pair_mem_parts_mkPairingOfInv {n : ℕ} {f : Fin n → Fin n}
    (hinv : Function.Involutive f) (hne : ∀ x, f x ≠ x) {a b : Fin n} :
    {a, b} ∈ (mkPairingOfInv f hinv hne).parts ↔ b = f a := by
  rw [mem_parts_mkPairingOfInv]
  constructor
  · rintro ⟨x, hx⟩
    have ha : a ∈ ({x, f x} : Finset (Fin n)) := by rw [hx]; simp
    have hb : b ∈ ({x, f x} : Finset (Fin n)) := by rw [hx]; simp
    have hxmem : x ∈ ({a, b} : Finset (Fin n)) := by rw [← hx]; simp
    have hfxmem : f x ∈ ({a, b} : Finset (Fin n)) := by rw [← hx]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hxmem hfxmem
    rcases ha with rfl | rfl
    · rcases hfxmem with h | h
      · exact (hne a h).elim
      · exact h.symm
    · rcases hxmem with h | h
      · exact (hne x h.symm).elim
      · rw [hinv x, h]
  · rintro rfl
    exact ⟨a, rfl⟩

private theorem isPairing_mkPairingOfInv {n : ℕ} {f : Fin n → Fin n}
    (hinv : Function.Involutive f) (hne : ∀ x, f x ≠ x) :
    (mkPairingOfInv f hinv hne).IsPairing := by
  rw [Finpartition.isPairing_iff]
  intro B hB
  rcases (mem_parts_mkPairingOfInv hinv hne).mp hB with ⟨x, rfl⟩
  exact Finset.card_pair (hne x).symm

private theorem sameBlock_mkPairingOfInv {n : ℕ} {f : Fin n → Fin n}
    (hinv : Function.Involutive f) (hne : ∀ x, f x ≠ x) {a b : Fin n} :
    (mkPairingOfInv f hinv hne).SameBlock a b ↔ b = a ∨ b = f a := by
  rw [Finpartition.sameBlock_iff]
  constructor
  · rintro ⟨B, hB, ha, hb⟩
    rcases (mem_parts_mkPairingOfInv hinv hne).mp hB with ⟨x, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr (hinv _).symm
    · exact Or.inl rfl
  · rintro (h | h)
    · rw [h]
      exact ⟨{a, f a}, (mem_parts_mkPairingOfInv hinv hne).mpr ⟨a, rfl⟩,
        Finset.mem_insert_self a _, Finset.mem_insert_self a _⟩
    · rw [h]
      exact ⟨{a, f a}, (mem_parts_mkPairingOfInv hinv hne).mpr ⟨a, rfl⟩,
        Finset.mem_insert_self a _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

private theorem toSetoid_le_ker_mkPairingOfInv {n : ℕ} {β : Type*} {f : Fin n → Fin n}
    (hinv : Function.Involutive f) (hne : ∀ x, f x ≠ x) (i : Fin n → β) :
    (mkPairingOfInv f hinv hne).toSetoid ≤
      Setoid.ker (fun a : ↥(Finset.univ : Finset (Fin n)) ↦ i a.1) ↔
      ∀ x : Fin n, i (f x) = i x := by
  constructor
  · intro h x
    have hs : (mkPairingOfInv f hinv hne).toSetoid ⟨x, Finset.mem_univ x⟩
        ⟨f x, Finset.mem_univ (f x)⟩ := by
      rw [Finpartition.toSetoid_r_iff, sameBlock_mkPairingOfInv]
      exact Or.inr rfl
    exact (h hs).symm
  · intro h a b hab
    rw [Finpartition.toSetoid_r_iff, sameBlock_mkPairingOfInv] at hab
    rcases hab with hba | hba
    · exact congrArg i hba.symm
    · change i a.1 = i b.1
      rw [hba, h a.1]

private theorem isNoncrossing_mkPairingOfInv_iff {n : ℕ} {f : Fin n → Fin n}
    (hinv : Function.Involutive f) (hne : ∀ x, f x ≠ x) :
    (mkPairingOfInv f hinv hne).IsNoncrossing ↔
      ∀ a b : Fin n, a < b → b < f a → a < f b ∧ f b < f a := by
  rw [Finpartition.isNoncrossing_iff]
  constructor
  · intro hnc a b hab hbfa
    have hB : {a, f a} ∈ (mkPairingOfInv f hinv hne).parts :=
      (mem_parts_mkPairingOfInv hinv hne).mpr ⟨a, rfl⟩
    have hC : {b, f b} ∈ (mkPairingOfInv f hinv hne).parts :=
      (mem_parts_mkPairingOfInv hinv hne).mpr ⟨b, rfl⟩
    have hneBC : ({a, f a} : Finset (Fin n)) ≠ {b, f b} := by
      intro heq
      have hb : b ∈ ({a, f a} : Finset (Fin n)) := by rw [heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with h | h
      · exact (lt_irrefl b (h ▸ hab)).elim
      · exact (lt_irrefl b (h ▸ hbfa)).elim
    have hfb_ne_a : f b ≠ a := by
      intro h; apply hneBC
      rw [← h, hinv b, Finset.pair_comm]
    have hfb_ne_fa : f b ≠ f a := by
      intro h; exact (ne_of_lt hab) (hinv.injective h.symm)
    constructor
    · by_contra hle
      push Not at hle
      have hlt : f b < a := lt_of_le_of_ne hle hfb_ne_a
      exact hneBC (hnc _ hC _ hB (f b) (by simp) a (by simp) b (by simp) (f a) (by simp)
        hlt hab hbfa).symm
    · by_contra hle
      push Not at hle
      have hlt : f a < f b := lt_of_le_of_ne hle hfb_ne_fa.symm
      exact hneBC (hnc _ hB _ hC a (by simp) b (by simp) (f a) (by simp) (f b) (by simp)
        hab hbfa hlt)
  · intro h B hB C hC a ha b hb c hc d hd hab hbc hcd
    rcases (mem_parts_mkPairingOfInv hinv hne).mp hB with ⟨x, rfl⟩
    rcases (mem_parts_mkPairingOfInv hinv hne).mp hC with ⟨y, rfl⟩
    have hca : c = f a := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
      rcases ha with rfl | rfl <;> rcases hc with h1 | h1
      · exact (lt_irrefl _ (h1 ▸ hab.trans hbc)).elim
      · exact h1
      · rw [h1, hinv]
      · exact (lt_irrefl _ (h1 ▸ hab.trans hbc)).elim
    have hdb : d = f b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb hd
      rcases hb with rfl | rfl <;> rcases hd with h1 | h1
      · exact (lt_irrefl _ (h1 ▸ hbc.trans hcd)).elim
      · exact h1
      · rw [h1, hinv]
      · exact (lt_irrefl _ (h1 ▸ hbc.trans hcd)).elim
    subst hca hdb
    have ⟨_, hlt⟩ := h a b hab hbc
    exact (lt_irrefl _ (hcd.trans hlt)).elim

/-- Partner involution extracted from any pairing `π` of `Fin n`. -/
private noncomputable def partner {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (hπ : π.IsPairing) (x : Fin n) : Fin n :=
  (hπ.existsUnique_partner (Finset.mem_univ x)).choose

private theorem partner_mem_parts {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) (x : Fin n) :
    {x, partner π hπ x} ∈ π.parts :=
  (hπ.existsUnique_partner (Finset.mem_univ x)).choose_spec.1.2

private theorem partner_ne {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) (x : Fin n) :
    partner π hπ x ≠ x := by
  have h := (hπ.existsUnique_partner (Finset.mem_univ x)).choose_spec.1.1
  exact (Finset.mem_erase.mp h).1

private theorem partner_eq_of_mem_parts {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) {x y : Fin n}
    (hxy : {x, y} ∈ π.parts) : partner π hπ x = y := by
  have hne : y ≠ x := by
    intro h
    subst h
    have hcard := (Finpartition.isPairing_iff.mp hπ) {y, y} hxy
    simp at hcard
  exact ((hπ.existsUnique_partner (Finset.mem_univ x)).choose_spec.2 y
    ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩, hxy⟩).symm

private theorem partner_involutive {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) :
    Function.Involutive (partner π hπ) := by
  intro x
  have h := partner_mem_parts hπ x
  rw [Finset.pair_comm] at h
  exact partner_eq_of_mem_parts hπ h

private theorem mkPairingOfInv_partner {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) :
    mkPairingOfInv (partner π hπ) (partner_involutive hπ) (partner_ne hπ) = π := by
  ext B
  rw [mem_parts_mkPairingOfInv]
  constructor
  · rintro ⟨x, rfl⟩
    exact partner_mem_parts hπ x
  · intro hB
    have hcard := (Finpartition.isPairing_iff.mp hπ) B hB
    rcases Finset.card_eq_two.mp hcard with ⟨x, y, -, rfl⟩
    exact ⟨x, by rw [partner_eq_of_mem_parts hπ hB]⟩

private theorem toSetoid_le_ker_iff_partner {n : ℕ} {β : Type*}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) (i : Fin n → β) :
    π.toSetoid ≤ Setoid.ker (fun a : ↥(Finset.univ : Finset (Fin n)) ↦ i a.1) ↔
      ∀ x : Fin n, i (partner π hπ x) = i x := by
  conv_lhs => rw [← mkPairingOfInv_partner hπ]
  exact toSetoid_le_ker_mkPairingOfInv (partner_involutive hπ) (partner_ne hπ) i

private theorem isNoncrossing_iff_partner {n : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hπ : π.IsPairing) :
    π.IsNoncrossing ↔
      ∀ a b : Fin n, a < b → b < partner π hπ a →
        a < partner π hπ b ∧ partner π hπ b < partner π hπ a := by
  conv_lhs => rw [← mkPairingOfInv_partner hπ]
  exact isNoncrossing_mkPairingOfInv_iff (partner_involutive hπ) (partner_ne hπ)

/-! ### Section 2: Adjacent Insertion/Contraction and Projection Intertwining -/

/-- Strictly monotone injection `Fin m → Fin (m + 2)` skipping the adjacent pair
`p.castSucc` and `p.succ`. -/
def skipAdj {m : ℕ} (p : Fin (m + 1)) (t : Fin m) : Fin (m + 2) :=
  ⟨if t.val < p.val then t.val else t.val + 2, by split_ifs <;> omega⟩

@[simp]
theorem val_skipAdj {m : ℕ} (p : Fin (m + 1)) (t : Fin m) :
    (skipAdj p t).val = if t.val < p.val then t.val else t.val + 2 := by
  simp [skipAdj]

theorem strictMono_skipAdj {m : ℕ} (p : Fin (m + 1)) : StrictMono (skipAdj p) := by
  intro a b hab
  change (skipAdj p a).val < (skipAdj p b).val
  simp only [val_skipAdj]
  split_ifs <;> omega

theorem skipAdj_ne_castSucc {m : ℕ} (p : Fin (m + 1)) (t : Fin m) :
    skipAdj p t ≠ p.castSucc := by
  intro h
  have hv := congrArg Fin.val h
  simp only [val_skipAdj, Fin.val_castSucc] at hv
  split_ifs at hv <;> omega

theorem skipAdj_ne_succ {m : ℕ} (p : Fin (m + 1)) (t : Fin m) :
    skipAdj p t ≠ p.succ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [val_skipAdj, Fin.val_succ] at hv
  split_ifs at hv <;> omega

/-- Partial inverse of `skipAdj p` on elements `x ≠ p.castSucc, p.succ`. -/
private def unskipAdj {m : ℕ} (p : Fin (m + 1)) (x : Fin (m + 2))
    (h1 : x ≠ p.castSucc) (h2 : x ≠ p.succ) : Fin m :=
  ⟨if x.val < p.val then x.val else x.val - 2, by
    have hv1 : x.val ≠ p.val := fun h ↦ h1 (Fin.ext h)
    have hv2 : x.val ≠ p.val + 1 := fun h ↦ h2 (Fin.ext h)
    split_ifs <;> omega⟩

private theorem skipAdj_unskipAdj {m : ℕ} (p : Fin (m + 1)) (x : Fin (m + 2))
    (h1 : x ≠ p.castSucc) (h2 : x ≠ p.succ) :
    skipAdj p (unskipAdj p x h1 h2) = x := by
  apply Fin.ext
  have hv1 : x.val ≠ p.val := fun h ↦ h1 (Fin.ext h)
  have hv2 : x.val ≠ p.val + 1 := fun h ↦ h2 (Fin.ext h)
  simp only [val_skipAdj, unskipAdj]
  split_ifs <;> omega

private theorem unskipAdj_skipAdj {m : ℕ} (p : Fin (m + 1)) (t : Fin m) :
    unskipAdj p (skipAdj p t) (skipAdj_ne_castSucc p t) (skipAdj_ne_succ p t) = t := by
  exact (strictMono_skipAdj p).injective (skipAdj_unskipAdj p _ _ _)

/-- Insert the value `r` at the two adjacent coordinates `p.castSucc` and `p.succ` of a tuple
`j : Fin m → β`, placing `j t` at `skipAdj p t`. -/
def extendAdj {β : Type*} {m : ℕ} (p : Fin (m + 1)) (j : Fin m → β) (r : β) :
    Fin (m + 2) → β :=
  fun x ↦
    if h1 : x.val < p.val then j ⟨x.val, by omega⟩
    else if h2 : x.val = p.val ∨ x.val = p.val + 1 then r
    else j ⟨x.val - 2, by omega⟩

@[simp]
theorem extendAdj_castSucc {β : Type*} {m : ℕ} (p : Fin (m + 1)) (j : Fin m → β) (r : β) :
    extendAdj p j r p.castSucc = r := by
  simp [extendAdj]

@[simp]
theorem extendAdj_succ {β : Type*} {m : ℕ} (p : Fin (m + 1)) (j : Fin m → β) (r : β) :
    extendAdj p j r p.succ = r := by
  simp [extendAdj]

@[simp]
theorem extendAdj_skipAdj {β : Type*} {m : ℕ} (p : Fin (m + 1)) (j : Fin m → β) (r : β)
    (t : Fin m) : extendAdj p j r (skipAdj p t) = j t := by
  simp only [extendAdj, val_skipAdj]
  by_cases h : t.val < p.val
  · simp [h]
  · have h1 : ¬ (t.val + 2 < p.val) := by omega
    have h2 : ¬ (t.val + 2 = p.val ∨ t.val + 2 = p.val + 1) := by omega
    simp only [h, ↓reduceIte, h1, ↓reduceDIte, h2, Nat.add_sub_cancel]

theorem extendAdj_comp_skipAdj {β : Type*} {m : ℕ} (p : Fin (m + 1)) (j : Fin m → β) (r : β) :
    extendAdj p j r ∘ skipAdj p = j := by
  funext t
  exact extendAdj_skipAdj p j r t

theorem extendAdj_eq_self {β : Type*} {m : ℕ} (p : Fin (m + 1)) {i : Fin (m + 2) → β}
    (h : i p.castSucc = i p.succ) :
    extendAdj p (i ∘ skipAdj p) (i p.castSucc) = i := by
  funext x
  by_cases hx1 : x = p.castSucc
  · subst hx1; simp
  · by_cases hx2 : x = p.succ
    · subst hx2; simp [h]
    · have hxu := skipAdj_unskipAdj p x hx1 hx2
      rw [← hxu, extendAdj_skipAdj]
      rfl

/-- Adjacent cup operator inserting a contracted Bell pair at positions `p.castSucc, p.succ`. -/
noncomputable def cupAdjCLM (N : ℕ) {m : ℕ} (p : Fin (m + 1)) :
    EuclideanSpace ℂ (Fin m → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin (m + 2) → Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ WithLp.toLp 2 (fun i : Fin (m + 2) → Fin N ↦
        if i p.castSucc = i p.succ then ξ (i ∘ skipAdj p) else 0)
      map_add' := fun ξ η ↦ by
        ext i
        change (if i p.castSucc = i p.succ then (ξ + η) (i ∘ skipAdj p) else 0) =
          (if i p.castSucc = i p.succ then ξ (i ∘ skipAdj p) else 0) +
            (if i p.castSucc = i p.succ then η (i ∘ skipAdj p) else 0)
        split_ifs <;> simp
      map_smul' := fun c ξ ↦ by
        ext i
        change (if i p.castSucc = i p.succ then (c • ξ) (i ∘ skipAdj p) else 0) =
          c * (if i p.castSucc = i p.succ then ξ (i ∘ skipAdj p) else 0)
        split_ifs <;> simp }

@[simp]
theorem cupAdjCLM_apply (N : ℕ) {m : ℕ} (p : Fin (m + 1))
    (ξ : EuclideanSpace ℂ (Fin m → Fin N)) (i : Fin (m + 2) → Fin N) :
    cupAdjCLM N p ξ i = if i p.castSucc = i p.succ then ξ (i ∘ skipAdj p) else 0 := by
  rw [cupAdjCLM, LinearMap.coe_toContinuousLinearMap']
  rfl

/-- Adjacent cap operator contracting positions `p.castSucc` and `p.succ` by summing over
`r : Fin N`. -/
noncomputable def capAdjCLM (N : ℕ) {m : ℕ} (p : Fin (m + 1)) :
    EuclideanSpace ℂ (Fin (m + 2) → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin m → Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ WithLp.toLp 2 (fun j : Fin m → Fin N ↦
        ∑ r : Fin N, ξ (extendAdj p j r))
      map_add' := fun ξ η ↦ by
        ext j
        change (∑ r : Fin N, (ξ + η) (extendAdj p j r)) =
          (∑ r : Fin N, ξ (extendAdj p j r)) + (∑ r : Fin N, η (extendAdj p j r))
        simp [Finset.sum_add_distrib]
      map_smul' := fun c ξ ↦ by
        ext j
        change (∑ r : Fin N, (c • ξ) (extendAdj p j r)) =
          c * (∑ r : Fin N, ξ (extendAdj p j r))
        simp [Finset.mul_sum] }

@[simp]
theorem capAdjCLM_apply (N : ℕ) {m : ℕ} (p : Fin (m + 1))
    (ξ : EuclideanSpace ℂ (Fin (m + 2) → Fin N)) (j : Fin m → Fin N) :
    capAdjCLM N p ξ j = ∑ r : Fin N, ξ (extendAdj p j r) := by
  rw [capAdjCLM, LinearMap.coe_toContinuousLinearMap']
  rfl

/-- The adjoint of `cupAdjCLM N p` is `capAdjCLM N p`. -/
theorem adjoint_cupAdjCLM (N : ℕ) {m : ℕ} (p : Fin (m + 1)) :
    (cupAdjCLM N p).adjoint = capAdjCLM N p := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro η ξ
  simp only [PiLp.inner_apply, cupAdjCLM_apply, capAdjCLM_apply]
  have hleft :
      (∑ i : Fin (m + 2) → Fin N,
          ⟪if i p.castSucc = i p.succ then ξ (i ∘ skipAdj p) else 0, η i⟫_ℂ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) → Fin N ↦ i p.castSucc = i p.succ),
        ⟪ξ (i ∘ skipAdj p), η i⟫_ℂ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hright :
      (∑ j : Fin m → Fin N, ⟪ξ j, ∑ r : Fin N, η (extendAdj p j r)⟫_ℂ) =
      ∑ jr : (Fin m → Fin N) × Fin N, ⟪ξ jr.1, η (extendAdj p jr.1 jr.2)⟫_ℂ := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
  have hmain : (∑ j : Fin m → Fin N, ⟪ξ j, ∑ r : Fin N, η (extendAdj p j r)⟫_ℂ) =
      ∑ i : Fin (m + 2) → Fin N,
        ⟪if i p.castSucc = i p.succ then ξ (i ∘ skipAdj p) else 0, η i⟫_ℂ := by
    rw [hleft, hright]
    symm
    refine Finset.sum_bij'
      (fun i _ ↦ (i ∘ skipAdj p, i p.castSucc))
      (fun jr _ ↦ extendAdj p jr.1 jr.2) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro jr _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, extendAdj_castSucc, extendAdj_succ]
    · intro i hi
      exact extendAdj_eq_self p (Finset.mem_filter.mp hi).2
    · intro jr _
      ext <;> simp
    · intro i hi
      dsimp only
      rw [extendAdj_eq_self p (Finset.mem_filter.mp hi).2]
  have hconj := congrArg star hmain
  simpa [inner_conj_symm, mul_comm] using hconj

/-- The adjoint of `capAdjCLM N p` is `cupAdjCLM N p`. -/
theorem adjoint_capAdjCLM (N : ℕ) {m : ℕ} (p : Fin (m + 1)) :
    (capAdjCLM N p).adjoint = cupAdjCLM N p := by
  rw [← adjoint_cupAdjCLM, ContinuousLinearMap.adjoint_adjoint]

/-- Inserting an adjacent pair `{p.castSucc, p.succ}` sends every involution-colored noncrossing
pairing vector on `c ∘ skipAdj p` to one on `c`. -/
theorem cupAdjCLM_invPartVec_mem (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m : ℕ} {c : Fin (m + 2) → α} {p : Fin (m + 1)}
    (hc : c p.castSucc = inv (c p.succ))
    {π : Finpartition (Finset.univ : Finset (Fin m))}
    (hπ : π ∈ invPairings inv (c ∘ skipAdj p)) :
    ∃ π' ∈ invPairings inv c, cupAdjCLM N p (invPartVec N π) = invPartVec N π' := by
  rcases (mem_invPairings.mp hπ) with ⟨hnc, hp, hcol⟩
  set f := partner π hp
  have hf_inv : Function.Involutive f := partner_involutive hp
  have hf_ne : ∀ x, f x ≠ x := partner_ne hp
  let f' : Fin (m + 2) → Fin (m + 2) := fun x ↦
    if h1 : x = p.castSucc then p.succ
    else if h2 : x = p.succ then p.castSucc
    else skipAdj p (f (unskipAdj p x h1 h2))
  have hf'_inv : Function.Involutive f' := by
    intro x
    by_cases h1 : x = p.castSucc
    · subst h1
      have hne : p.succ ≠ p.castSucc := by intro h; have := congrArg Fin.val h; simp at this
      simp [f', hne]
    · by_cases h2 : x = p.succ
      · subst h2
        have hne : p.succ ≠ p.castSucc := by intro h; have := congrArg Fin.val h; simp at this
        simp [f', hne]
      · simp only [f', h1, h2, dite_false, skipAdj_ne_castSucc, skipAdj_ne_succ,
          unskipAdj_skipAdj]
        rw [hf_inv, skipAdj_unskipAdj]
  have hf'_ne : ∀ x, f' x ≠ x := by
    intro x
    by_cases h1 : x = p.castSucc
    · subst h1; simp only [f', dite_true]; intro h
      have := congrArg Fin.val h; simp at this
    · by_cases h2 : x = p.succ
      · subst h2
        have hne : p.succ ≠ p.castSucc := by intro h; have := congrArg Fin.val h; simp at this
        simp only [f', hne, dite_false, dite_true]; exact hne.symm
      · simp only [f', h1, h2, dite_false]
        intro h
        have h' : f (unskipAdj p x h1 h2) = unskipAdj p x h1 h2 := by
          apply (strictMono_skipAdj p).injective
          rw [h, skipAdj_unskipAdj]
        exact hf_ne _ h'
  let π' := mkPairingOfInv f' hf'_inv hf'_ne
  refine ⟨π', mem_invPairings.mpr ⟨?_, isPairing_mkPairingOfInv hf'_inv hf'_ne, ?_⟩, ?_⟩
  · rw [isNoncrossing_mkPairingOfInv_iff]
    intro a b hab hbfa
    have ha1 : a ≠ p.castSucc := by
      intro h; subst h
      simp only [f', dite_true] at hbfa
      have := (Fin.lt_def.mp hab)
      have := (Fin.lt_def.mp hbfa)
      simp at *; omega
    have ha2 : a ≠ p.succ := by
      intro h; subst h
      have hne : p.succ ≠ p.castSucc := by intro h; have := congrArg Fin.val h; simp at this
      simp only [f', hne, dite_false, dite_true] at hbfa
      have := (Fin.lt_def.mp hab)
      have := (Fin.lt_def.mp hbfa)
      simp at *; omega
    have hfa_eq : f' a = skipAdj p (f (unskipAdj p a ha1 ha2)) := by simp [f', ha1, ha2]
    by_cases hb1 : b = p.castSucc
    · subst hb1
      simp only [f', dite_true]
      refine ⟨hab.trans (by simp [Fin.lt_def]), ?_⟩
      have hfa_ne : f' a ≠ p.succ := by rw [hfa_eq]; exact skipAdj_ne_succ p _
      have hbfa_val : p.val < (f' a).val := hbfa
      have hne : (f' a).val ≠ p.val + 1 := fun h ↦ hfa_ne (Fin.ext h)
      exact Fin.lt_def.mpr (Nat.lt_of_le_of_ne hbfa_val hne.symm)
    · by_cases hb2 : b = p.succ
      · subst hb2
        have hne : p.succ ≠ p.castSucc := by intro h; have := congrArg Fin.val h; simp at this
        simp only [f', hne, dite_false, dite_true]
        refine ⟨?_, (by simp [Fin.lt_def] : p.castSucc < p.succ).trans hbfa⟩
        have hab_val : a.val < p.val + 1 := hab
        have ha_ne : a.val ≠ p.val := fun h ↦ ha1 (Fin.ext h)
        exact Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega)
      · have hfb_eq : f' b = skipAdj p (f (unskipAdj p b hb1 hb2)) := by simp [f', hb1, hb2]
        rw [hfa_eq, hfb_eq]
        have ha' : skipAdj p (unskipAdj p a ha1 ha2) = a := skipAdj_unskipAdj p a ha1 ha2
        have hb' : skipAdj p (unskipAdj p b hb1 hb2) = b := skipAdj_unskipAdj p b hb1 hb2
        have hab' : unskipAdj p a ha1 ha2 < unskipAdj p b hb1 hb2 :=
          (strictMono_skipAdj p).lt_iff_lt.mp (by rw [ha', hb']; exact hab)
        have hbfa' : unskipAdj p b hb1 hb2 < f (unskipAdj p a ha1 ha2) :=
          (strictMono_skipAdj p).lt_iff_lt.mp (by rw [hb', ← hfa_eq]; exact hbfa)
        have ⟨h1, h2⟩ := (isNoncrossing_iff_partner hp).mp hnc _ _ hab' hbfa'
        exact ⟨by rw [← ha']; exact strictMono_skipAdj p h1, strictMono_skipAdj p h2⟩
  · intro a b hab
    rw [pair_mem_parts_mkPairingOfInv] at hab
    subst hab
    by_cases h1 : a = p.castSucc
    · subst h1; simp [f', hc]
    · by_cases h2 : a = p.succ
      · subst h2
        have hne : p.succ ≠ p.castSucc := by intro h; have := congrArg Fin.val h; simp at this
        simp only [f', hne, dite_false, dite_true, hc]
        exact (hinv (c p.succ)).symm
      · simp only [f', h1, h2, dite_false]
        have hu := hcol (partner_mem_parts hp (unskipAdj p a h1 h2))
        simpa [Function.comp_apply, skipAdj_unskipAdj] using hu
  · ext i
    simp only [cupAdjCLM_apply, invPartVec_apply]
    classical
    rw [Setoid.kroneckerDelta_def, Setoid.kroneckerDelta_def]
    dsimp only [π']
    rw [toSetoid_le_ker_iff_partner hp, toSetoid_le_ker_mkPairingOfInv hf'_inv hf'_ne]
    by_cases heq : i p.castSucc = i p.succ
    · simp only [heq, ↓reduceIte]
      have hiff : (∀ x : Fin m, i (skipAdj p (f x)) = i (skipAdj p x)) ↔
          (∀ x : Fin (m + 2), i (f' x) = i x) := by
        constructor
        · intro h x
          by_cases h1 : x = p.castSucc
          · subst h1; simp [f', heq]
          · by_cases h2 : x = p.succ
            · subst h2
              have hne : p.succ ≠ p.castSucc := by intro h; have := congrArg Fin.val h; simp at this
              simp [f', hne, heq]
            · simp only [f', h1, h2, dite_false]
              have := h (unskipAdj p x h1 h2)
              rwa [skipAdj_unskipAdj] at this
        · intro h t
          have := h (skipAdj p t)
          simpa [f', skipAdj_ne_castSucc, skipAdj_ne_succ, unskipAdj_skipAdj] using this
      by_cases h1 : ∀ x : Fin m, (i ∘ skipAdj p) (partner π hp x) = (i ∘ skipAdj p) x
      · have h2 : ∀ x : Fin (m + 2), i (f' x) = i x := hiff.mp h1
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      · have h2 : ¬ ∀ x : Fin (m + 2), i (f' x) = i x := fun h ↦ h1 (hiff.mpr h)
        simp only [h1, h2, ↓reduceIte]
    · simp only [heq, ↓reduceIte]
      have hnot : ¬ ∀ x : Fin (m + 2), i (f' x) = i x := by
        intro h
        have := h p.castSucc
        simp only [f', dite_true] at this
        exact heq this.symm
      simp only [hnot, ↓reduceIte]

/-- Contracting adjacent positions `p.castSucc` and `p.succ` maps every involution-colored
noncrossing pairing vector on `c` into the span of those on `c ∘ skipAdj p`. -/
theorem capAdjCLM_invPartVec_mem (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m : ℕ} {c : Fin (m + 2) → α} {p : Fin (m + 1)}
    (hc : c p.castSucc = inv (c p.succ))
    {π : Finpartition (Finset.univ : Finset (Fin (m + 2)))}
    (hπ : π ∈ invPairings inv c) :
    capAdjCLM N p (invPartVec N π) ∈ invPartSpan N inv (c ∘ skipAdj p) := by
  rcases (mem_invPairings.mp hπ) with ⟨hnc, hp, hcol⟩
  set f := partner π hp
  have hf_inv : Function.Involutive f := partner_involutive hp
  have hf_ne : ∀ x, f x ≠ x := partner_ne hp
  have hnc_f : ∀ a b, a < b → b < f a → a < f b ∧ f b < f a :=
    (isNoncrossing_iff_partner hp).mp hnc
  by_cases hadj : f p.castSucc = p.succ
  · -- Case 1: `{p.castSucc, p.succ}` is a block of `π`; contracting yields `N • ξ_{π'}`.
    have hf_succ : f p.succ = p.castSucc := by rw [← hadj, hf_inv]
    have hclosed1 : ∀ t : Fin m, f (skipAdj p t) ≠ p.castSucc := by
      intro t h
      have := congrArg f h
      rw [hf_inv, hadj] at this
      exact skipAdj_ne_succ p t this
    have hclosed2 : ∀ t : Fin m, f (skipAdj p t) ≠ p.succ := by
      intro t h
      have := congrArg f h
      rw [hf_inv, hf_succ] at this
      exact skipAdj_ne_castSucc p t this
    let f' : Fin m → Fin m := fun t ↦ unskipAdj p (f (skipAdj p t)) (hclosed1 t) (hclosed2 t)
    have hf'_skip : ∀ t, skipAdj p (f' t) = f (skipAdj p t) := fun t ↦
      skipAdj_unskipAdj p _ _ _
    have hf'_inv : Function.Involutive f' := fun t ↦ by
      apply (strictMono_skipAdj p).injective
      rw [hf'_skip, hf'_skip, hf_inv]
    have hf'_ne : ∀ t, f' t ≠ t := fun t h ↦
      hf_ne (skipAdj p t) (by rw [← hf'_skip, h])
    let π' := mkPairingOfInv f' hf'_inv hf'_ne
    have hπ'_mem : π' ∈ invPairings inv (c ∘ skipAdj p) := by
      rw [mem_invPairings, isInvPairing_iff]
      refine ⟨?_, isPairing_mkPairingOfInv hf'_inv hf'_ne, ?_⟩
      · rw [isNoncrossing_mkPairingOfInv_iff]
        intro a b hab hbfa
        have hab' := strictMono_skipAdj p hab
        have hbfa' : skipAdj p b < f (skipAdj p a) := by
          rw [← hf'_skip]; exact strictMono_skipAdj p hbfa
        have ⟨h1, h2⟩ := hnc_f _ _ hab' hbfa'
        rw [← hf'_skip] at h1
        rw [← hf'_skip, ← hf'_skip] at h2
        exact ⟨(strictMono_skipAdj p).lt_iff_lt.mp h1, (strictMono_skipAdj p).lt_iff_lt.mp h2⟩
      · intro a b hab
        rw [pair_mem_parts_mkPairingOfInv] at hab
        subst hab
        simp only [Function.comp_apply, hf'_skip]
        exact hcol (partner_mem_parts hp (skipAdj p a))
    have hvec : capAdjCLM N p (invPartVec N π) = (N : ℂ) • invPartVec N π' := by
      ext j
      simp only [capAdjCLM_apply, PiLp.smul_apply, smul_eq_mul, invPartVec_apply]
      classical
      simp only [Setoid.kroneckerDelta_def, toSetoid_le_ker_iff_partner hp, π',
        toSetoid_le_ker_mkPairingOfInv hf'_inv hf'_ne]
      have hcond : ∀ r : Fin N,
          (∀ x : Fin (m + 2), extendAdj p j r (f x) = extendAdj p j r x) ↔
          (∀ t : Fin m, j (f' t) = j t) := by
        intro r
        constructor
        · intro h t
          have := h (skipAdj p t)
          rwa [← hf'_skip, extendAdj_skipAdj, extendAdj_skipAdj] at this
        · intro h x
          by_cases hx1 : x = p.castSucc
          · subst hx1; simp [hadj]
          · by_cases hx2 : x = p.succ
            · subst hx2; simp [hf_succ]
            · have hxu := skipAdj_unskipAdj p x hx1 hx2
              rw [← hxu, ← hf'_skip, extendAdj_skipAdj, extendAdj_skipAdj]
              exact h _
      have hsum : (∑ r : Fin N,
          if ∀ x : Fin (m + 2), extendAdj p j r (f x) = extendAdj p j r x then (1 : ℂ) else 0) =
          (N : ℂ) * if ∀ t : Fin m, j (f' t) = j t then 1 else 0 := by
        by_cases h : ∀ t : Fin m, j (f' t) = j t
        · have h1 : ∀ r : Fin N,
              (if ∀ x : Fin (m + 2), extendAdj p j r (f x) = extendAdj p j r x
                then (1 : ℂ) else 0) = 1 := fun r ↦ by
            split_ifs with hr
            · rfl
            · exact (hr ((hcond r).mpr h)).elim
          simp [h1, h]
        · have h0 : ∀ r : Fin N,
              (if ∀ x : Fin (m + 2), extendAdj p j r (f x) = extendAdj p j r x
                then (1 : ℂ) else 0) = 0 := fun r ↦ by
            split_ifs with hr
            · exact (h ((hcond r).mp hr)).elim
            · rfl
          simp [h0, h]
      exact hsum
    rw [hvec]
    exact Submodule.smul_mem _ _ (invPartVec_mem_invPartSpan N hπ'_mem)
  · -- Case 2: `p.castSucc` pairs with `u` and `p.succ` pairs with `v`, `u ≠ v`; merge `{u, v}`.
    have hu1 : f p.castSucc ≠ p.castSucc := hf_ne p.castSucc
    have hu2 : f p.castSucc ≠ p.succ := hadj
    have hv1 : f p.succ ≠ p.castSucc := fun h ↦ hadj (by rw [← h, hf_inv])
    have hv2 : f p.succ ≠ p.succ := hf_ne p.succ
    let u₀ : Fin m := unskipAdj p (f p.castSucc) hu1 hu2
    let v₀ : Fin m := unskipAdj p (f p.succ) hv1 hv2
    have hu₀_eq : skipAdj p u₀ = f p.castSucc := skipAdj_unskipAdj p _ hu1 hu2
    have hv₀_eq : skipAdj p v₀ = f p.succ := skipAdj_unskipAdj p _ hv1 hv2
    have huv_ne : u₀ ≠ v₀ := by
      intro h
      have := congrArg (skipAdj p) h
      rw [hu₀_eq, hv₀_eq] at this
      have hEq := hf_inv.injective this
      have hv := congrArg Fin.val hEq
      simp at hv
    have hother1 : ∀ t : Fin m, t ≠ u₀ → f (skipAdj p t) ≠ p.castSucc := by
      intro t ht h
      apply ht
      apply (strictMono_skipAdj p).injective
      rw [hu₀_eq, ← h, hf_inv]
    have hother2 : ∀ t : Fin m, t ≠ v₀ → f (skipAdj p t) ≠ p.succ := by
      intro t ht h
      apply ht
      apply (strictMono_skipAdj p).injective
      rw [hv₀_eq, ← h, hf_inv]
    let f' : Fin m → Fin m := fun t ↦
      if ht1 : t = u₀ then v₀
      else if ht2 : t = v₀ then u₀
      else unskipAdj p (f (skipAdj p t)) (hother1 t ht1) (hother2 t ht2)
    have hf'_inv : Function.Involutive f' := by
      intro t
      by_cases ht1 : t = u₀
      · subst ht1; simp [f', huv_ne.symm]
      · by_cases ht2 : t = v₀
        · subst ht2; simp [f']
        · have hft1 : unskipAdj p (f (skipAdj p t)) (hother1 t ht1) (hother2 t ht2) ≠ u₀ := by
            intro h
            have h1 := congrArg (skipAdj p) h
            rw [skipAdj_unskipAdj, hu₀_eq] at h1
            exact skipAdj_ne_castSucc p t (hf_inv.injective h1)
          have hft2 : unskipAdj p (f (skipAdj p t)) (hother1 t ht1) (hother2 t ht2) ≠ v₀ := by
            intro h
            have h1 := congrArg (skipAdj p) h
            rw [skipAdj_unskipAdj, hv₀_eq] at h1
            exact skipAdj_ne_succ p t (hf_inv.injective h1)
          simp only [f', ht1, ht2, dite_false, hft1, hft2]
          apply (strictMono_skipAdj p).injective
          rw [skipAdj_unskipAdj, skipAdj_unskipAdj, hf_inv]
    have hf'_ne : ∀ t, f' t ≠ t := by
      intro t
      by_cases ht1 : t = u₀
      · subst ht1; simp [f', huv_ne.symm]
      · by_cases ht2 : t = v₀
        · subst ht2; simp [f', huv_ne, huv_ne.symm]
        · simp only [f', ht1, ht2, dite_false]
          intro h
          have h1 := congrArg (skipAdj p) h
          rw [skipAdj_unskipAdj] at h1
          exact hf_ne (skipAdj p t) h1
    let π' := mkPairingOfInv f' hf'_inv hf'_ne
    -- Key noncrossing helper for `f'`: `p.castSucc` and `p.succ` lie on the same side of any
    -- `skipAdj p x`.
    have hside : ∀ x : Fin m, (p.castSucc < skipAdj p x ↔ p.succ < skipAdj p x) ∧
        (skipAdj p x < p.castSucc ↔ skipAdj p x < p.succ) := by
      intro x
      simp only [Fin.lt_def, val_skipAdj, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    have hπ'_mem : π' ∈ invPairings inv (c ∘ skipAdj p) := by
      rw [mem_invPairings, isInvPairing_iff]
      refine ⟨?_, isPairing_mkPairingOfInv hf'_inv hf'_ne, ?_⟩
      · rw [isNoncrossing_mkPairingOfInv_iff]
        intro a b hab hbfa
        -- Suppose `{a, f' a}` and `{b, f' b}` crossed in `π'`.
        have habS := strictMono_skipAdj p hab
        have hbfaS := strictMono_skipAdj p hbfa
        -- Check whether `a` or `b` is in `{u₀, v₀}`.
        have hlt_aux : ∀ x y : Fin m, x ≠ u₀ → x ≠ v₀ →
            skipAdj p (f' x) = f (skipAdj p x) := by
          intro x _ hx1 hx2; simp [f', hx1, hx2, skipAdj_unskipAdj]
        by_cases ha_uv : a = u₀ ∨ a = v₀
        · -- `{a, f' a} = {u₀, v₀}`, so `b ∉ {u₀, v₀}`.
          have hfa_uv : f' a = u₀ ∨ f' a = v₀ := by
            rcases ha_uv with rfl | rfl
            · exact Or.inr (by simp [f'])
            · exact Or.inl (by simp [f', huv_ne.symm])
          have hb_not : b ≠ u₀ ∧ b ≠ v₀ := by
            rcases ha_uv with rfl | rfl
            · refine ⟨ne_of_gt hab, ne_of_lt ?_⟩
              simpa [f'] using hbfa
            · refine ⟨ne_of_lt ?_, ne_of_gt hab⟩
              simpa [f', huv_ne.symm] using hbfa
          have hfb_eq : skipAdj p (f' b) = f (skipAdj p b) := hlt_aux b b hb_not.1 hb_not.2
          -- Let `pa = f (skipAdj p a) ∈ {p.castSucc, p.succ}` and
          -- `pfa = f (skipAdj p (f' a)) ∈ {p.castSucc, p.succ}`.
          have hpa_mem : f (skipAdj p a) = p.castSucc ∨ f (skipAdj p a) = p.succ := by
            rcases ha_uv with rfl | rfl
            · exact Or.inl (by rw [hu₀_eq, hf_inv])
            · exact Or.inr (by rw [hv₀_eq, hf_inv])
          have hpfa_mem : f (skipAdj p (f' a)) = p.castSucc ∨ f (skipAdj p (f' a)) = p.succ := by
            rcases hfa_uv with h | h <;> rw [h]
            · exact Or.inl (by rw [hu₀_eq, hf_inv])
            · exact Or.inr (by rw [hv₀_eq, hf_inv])
          have hfb_ne_a : f' b ≠ a := fun h ↦ by
            have := congrArg f' h; rw [hf'_inv] at this
            rcases ha_uv with rfl | rfl
            · exact hb_not.2 (by simpa [f'] using this)
            · exact hb_not.1 (by simpa [f', huv_ne.symm] using this)
          have hfb_ne_fa : f' b ≠ f' a := fun h ↦ (ne_of_lt hab) (hf'_inv.injective h.symm)
          -- Compare `p.castSucc` with `skipAdj p a`, `skipAdj p b`, `skipAdj p (f' a)`.
          have hpa_lt_b_iff : f (skipAdj p a) < skipAdj p b ↔
              f (skipAdj p (f' a)) < skipAdj p b := by
            rcases hpa_mem with h1 | h1 <;> rcases hpfa_mem with h2 | h2 <;>
              rw [h1, h2] <;> simp [(hside b).1]
          constructor
          · -- Show `a < f' b`.
            by_contra hle
            push Not at hle
            have hlt : f' b < a := lt_of_le_of_ne hle hfb_ne_a
            have hltS : f (skipAdj p b) < skipAdj p a := by
              rw [← hfb_eq]; exact strictMono_skipAdj p hlt
            -- In `π`, `{f (skipAdj p b), skipAdj p b}` has `skipAdj p a` strictly between them!
            have hpa_in := hnc_f (f (skipAdj p b)) (skipAdj p a) hltS
              (by rw [hf_inv]; exact habS)
            rw [hf_inv] at hpa_in
            -- So `f (skipAdj p a) < skipAdj p b`, hence `f (skipAdj p (f' a)) < skipAdj p b`.
            have hpfa_lt_b : f (skipAdj p (f' a)) < skipAdj p b := hpa_lt_b_iff.mp hpa_in.2
            have hpfa_gt_fb : f (skipAdj p b) < f (skipAdj p (f' a)) := by
              rw [← hfb_eq] at hpa_in ⊢
              rcases hpa_mem with h1 | h1 <;> rcases hpfa_mem with h2 | h2
              · rw [h2, ← h1]; exact hpa_in.1
              · rw [h1] at hpa_in; rw [h2]; exact (hside (f' b)).2.mp hpa_in.1
              · rw [h1] at hpa_in; rw [h2]; exact (hside (f' b)).2.mpr hpa_in.1
              · rw [h2, ← h1]; exact hpa_in.1
            have := hnc_f (f (skipAdj p b)) (f (skipAdj p (f' a))) hpfa_gt_fb
              (by rw [hf_inv]; exact hpfa_lt_b)
            rw [hf_inv, hf_inv] at this
            exact (lt_irrefl _ (hbfaS.trans this.2)).elim
          · -- Show `f' b < f' a`.
            by_contra hle
            push Not at hle
            have hlt : f' a < f' b := lt_of_le_of_ne hle hfb_ne_fa.symm
            have hltS : skipAdj p (f' a) < f (skipAdj p b) := by
              rw [← hfb_eq]; exact strictMono_skipAdj p hlt
            -- In `π`, `{skipAdj p b, f (skipAdj p b)}` has `skipAdj p (f' a)` strictly inside!
            have hpfa_in := hnc_f (skipAdj p b) (skipAdj p (f' a)) hbfaS hltS
            have hpa_gt_b : skipAdj p b < f (skipAdj p a) := by
              rcases hpa_mem with h1 | h1 <;> rcases hpfa_mem with h2 | h2
              · rw [h1, ← h2]; exact hpfa_in.1
              · rw [h2] at hpfa_in; rw [h1]; exact (hside b).2.mpr hpfa_in.1
              · rw [h2] at hpfa_in; rw [h1]; exact (hside b).2.mp hpfa_in.1
              · rw [h1, ← h2]; exact hpfa_in.1
            have hpa_lt_fb : f (skipAdj p a) < f (skipAdj p b) := by
              rw [← hfb_eq] at hpfa_in ⊢
              rcases hpa_mem with h1 | h1 <;> rcases hpfa_mem with h2 | h2
              · rw [h1, ← h2]; exact hpfa_in.2
              · rw [h2] at hpfa_in; rw [h1]; exact (hside (f' b)).1.mpr hpfa_in.2
              · rw [h2] at hpfa_in; rw [h1]; exact (hside (f' b)).1.mp hpfa_in.2
              · rw [h1, ← h2]; exact hpfa_in.2
            have := hnc_f (skipAdj p b) (f (skipAdj p a)) hpa_gt_b hpa_lt_fb
            rw [hf_inv] at this
            exact (lt_irrefl _ (habS.trans this.1)).elim
        · push Not at ha_uv
          have hfa_eq : skipAdj p (f' a) = f (skipAdj p a) := hlt_aux a a ha_uv.1 ha_uv.2
          by_cases hb_uv : b = u₀ ∨ b = v₀
          · -- `{b, f' b} = {u₀, v₀}`, while `{a, f' a}` is an original block of `π`.
            have hfb_uv : f' b = u₀ ∨ f' b = v₀ := by
              rcases hb_uv with rfl | rfl
              · exact Or.inr (by simp [f'])
              · exact Or.inl (by simp [f', huv_ne.symm])
            have hpb_mem : f (skipAdj p b) = p.castSucc ∨ f (skipAdj p b) = p.succ := by
              rcases hb_uv with rfl | rfl
              · exact Or.inl (by rw [hu₀_eq, hf_inv])
              · exact Or.inr (by rw [hv₀_eq, hf_inv])
            have hpfb_mem : f (skipAdj p (f' b)) = p.castSucc ∨ f (skipAdj p (f' b)) = p.succ := by
              rcases hfb_uv with h | h <;> rw [h]
              · exact Or.inl (by rw [hu₀_eq, hf_inv])
              · exact Or.inr (by rw [hv₀_eq, hf_inv])
            have hpb_in := hnc_f (skipAdj p a) (skipAdj p b) habS (by rw [← hfa_eq]; exact hbfaS)
            rw [← hfa_eq] at hpb_in
            -- `f (skipAdj p b)` lies strictly between `skipAdj p a` and `skipAdj p (f' a)`,
            -- hence so does `f (skipAdj p (f' b))`!
            have hpfb_gt_a : skipAdj p a < f (skipAdj p (f' b)) := by
              rcases hpb_mem with h1 | h1 <;> rcases hpfb_mem with h2 | h2
              · rw [h2, ← h1]; exact hpb_in.1
              · rw [h1] at hpb_in; rw [h2]; exact (hside a).2.mp hpb_in.1
              · rw [h1] at hpb_in; rw [h2]; exact (hside a).2.mpr hpb_in.1
              · rw [h2, ← h1]; exact hpb_in.1
            have hpfb_lt_fa : f (skipAdj p (f' b)) < f (skipAdj p a) := by
              rw [← hfa_eq]
              rcases hpb_mem with h1 | h1 <;> rcases hpfb_mem with h2 | h2
              · rw [h2, ← h1]; exact hpb_in.2
              · rw [h1] at hpb_in; rw [h2]; exact (hside (f' a)).1.mp hpb_in.2
              · rw [h1] at hpb_in; rw [h2]; exact (hside (f' a)).1.mpr hpb_in.2
              · rw [h2, ← h1]; exact hpb_in.2
            have hres := hnc_f (skipAdj p a) (f (skipAdj p (f' b))) hpfb_gt_a hpfb_lt_fa
            rw [hf_inv, ← hfa_eq] at hres
            exact ⟨(strictMono_skipAdj p).lt_iff_lt.mp hres.1,
              (strictMono_skipAdj p).lt_iff_lt.mp hres.2⟩
          · -- Neither block is `{u₀, v₀}`: direct from `π.IsNoncrossing`.
            push Not at hb_uv
            have hfb_eq : skipAdj p (f' b) = f (skipAdj p b) := hlt_aux b b hb_uv.1 hb_uv.2
            have hres := hnc_f (skipAdj p a) (skipAdj p b) habS (by rw [← hfa_eq]; exact hbfaS)
            rw [← hfa_eq, ← hfb_eq] at hres
            exact ⟨(strictMono_skipAdj p).lt_iff_lt.mp hres.1,
              (strictMono_skipAdj p).lt_iff_lt.mp hres.2⟩
      · intro a b hab
        rw [pair_mem_parts_mkPairingOfInv] at hab
        subst hab
        simp only [Function.comp_apply]
        have hcu : c (skipAdj p u₀) = inv (c p.castSucc) := by
          rw [hu₀_eq]
          have h := partner_mem_parts hp p.castSucc
          rw [Finset.pair_comm] at h
          exact hcol h
        have hcv : c (skipAdj p v₀) = inv (c p.succ) := by
          rw [hv₀_eq]
          have h := partner_mem_parts hp p.succ
          rw [Finset.pair_comm] at h
          exact hcol h
        by_cases ha1 : a = u₀
        · subst ha1
          simp only [f', dite_true]
          rw [hcu, hcv, hc, hinv]
        · by_cases ha2 : a = v₀
          · subst ha2
            simp only [f', huv_ne.symm, dite_false, dite_true]
            rw [hcu, hcv, hc, hinv]
          · simp only [f', ha1, ha2, dite_false, skipAdj_unskipAdj]
            exact hcol (partner_mem_parts hp (skipAdj p a))
    have hvec : capAdjCLM N p (invPartVec N π) = invPartVec N π' := by
      ext j
      simp only [capAdjCLM_apply, invPartVec_apply]
      classical
      simp only [Setoid.kroneckerDelta_def, toSetoid_le_ker_iff_partner hp, π',
        toSetoid_le_ker_mkPairingOfInv hf'_inv hf'_ne]
      have hiff : ∀ r : Fin N,
          (∀ x : Fin (m + 2), extendAdj p j r (f x) = extendAdj p j r x) ↔
          (r = j u₀ ∧ ∀ t : Fin m, j (f' t) = j t) := by
        intro r
        constructor
        · intro h
          have hru : j u₀ = r := by
            have := h p.castSucc
            rw [← hu₀_eq, extendAdj_skipAdj, extendAdj_castSucc] at this
            exact this
          have hrv : j v₀ = r := by
            have := h p.succ
            rw [← hv₀_eq, extendAdj_skipAdj, extendAdj_succ] at this
            exact this
          refine ⟨hru.symm, fun t ↦ ?_⟩
          by_cases ht1 : t = u₀
          · subst ht1; simp [f', hru, hrv]
          · by_cases ht2 : t = v₀
            · subst ht2; simp [f', huv_ne.symm, hru, hrv]
            · simp only [f', ht1, ht2, dite_false]
              have := h (skipAdj p t)
              rwa [← skipAdj_unskipAdj p (f (skipAdj p t)) (hother1 t ht1) (hother2 t ht2),
                extendAdj_skipAdj, extendAdj_skipAdj] at this
        · rintro ⟨rfl, h⟩ x
          have hj_uv : j v₀ = j u₀ := by simpa [f'] using h u₀
          by_cases hx1 : x = p.castSucc
          · subst hx1; rw [← hu₀_eq, extendAdj_skipAdj, extendAdj_castSucc]
          · by_cases hx2 : x = p.succ
            · subst hx2; rw [← hv₀_eq, extendAdj_skipAdj, extendAdj_succ, hj_uv]
            · set t := unskipAdj p x hx1 hx2
              have hxt : skipAdj p t = x := skipAdj_unskipAdj p x hx1 hx2
              rw [← hxt]
              by_cases ht1 : t = u₀
              · rw [ht1, hu₀_eq, hf_inv, extendAdj_castSucc, ← hu₀_eq, extendAdj_skipAdj]
              · by_cases ht2 : t = v₀
                · rw [ht2, hv₀_eq, hf_inv, extendAdj_succ, ← hv₀_eq, extendAdj_skipAdj, hj_uv]
                · have hft := h t
                  simp only [f', ht1, ht2, dite_false] at hft
                  rw [← skipAdj_unskipAdj p (f (skipAdj p t)) (hother1 t ht1) (hother2 t ht2),
                    extendAdj_skipAdj, extendAdj_skipAdj, hft]
      have hsum_eq : (∑ r : Fin N,
          if ∀ x : Fin (m + 2), extendAdj p j r (f x) = extendAdj p j r x then (1 : ℂ) else 0) =
          if ∀ t : Fin m, j (f' t) = j t then 1 else 0 := by
        simp only [hiff]
        by_cases h : ∀ t : Fin m, j (f' t) = j t
        · simp [h]
        · simp [h]
      exact hsum_eq
    rw [hvec]
    exact invPartVec_mem_invPartSpan N hπ'_mem

/-- `cupAdjCLM N p` maps `invPartSpan N inv (c ∘ skipAdj p)` into `invPartSpan N inv c`. -/
theorem cupAdjCLM_mem_invPartSpan (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m : ℕ} {c : Fin (m + 2) → α} {p : Fin (m + 1)}
    (hc : c p.castSucc = inv (c p.succ))
    {ξ : EuclideanSpace ℂ (Fin m → Fin N)}
    (hξ : ξ ∈ invPartSpan N inv (c ∘ skipAdj p)) :
    cupAdjCLM N p ξ ∈ invPartSpan N inv c := by
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨π, hπ, rfl⟩
    rcases cupAdjCLM_invPartVec_mem N hinv hc hπ with ⟨π', hπ', heq⟩
    rw [heq]
    exact invPartVec_mem_invPartSpan N hπ'
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- `capAdjCLM N p` maps `invPartSpan N inv c` into `invPartSpan N inv (c ∘ skipAdj p)`. -/
theorem capAdjCLM_mem_invPartSpan (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m : ℕ} {c : Fin (m + 2) → α} {p : Fin (m + 1)}
    (hc : c p.castSucc = inv (c p.succ))
    {ξ : EuclideanSpace ℂ (Fin (m + 2) → Fin N)}
    (hξ : ξ ∈ invPartSpan N inv c) :
    capAdjCLM N p ξ ∈ invPartSpan N inv (c ∘ skipAdj p) := by
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨π, hπ, rfl⟩
    exact capAdjCLM_invPartVec_mem N hinv hc hπ
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- Projection intertwining for `cupAdjCLM`: the orthogonal projection onto `invPartSpan`
intertwines adjacent cup insertion whenever the inserted pair has involution-opposite colors. -/
theorem starProjection_comp_cupAdjCLM (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m : ℕ} {c : Fin (m + 2) → α} {p : Fin (m + 1)}
    (hc : c p.castSucc = inv (c p.succ)) :
    (invPartSpan N inv c).starProjection.comp (cupAdjCLM N p) =
      (cupAdjCLM N p).comp (invPartSpan N inv (c ∘ skipAdj p)).starProjection := by
  set V := invPartSpan N inv c
  set V' := invPartSpan N inv (c ∘ skipAdj p)
  set T := cupAdjCLM N p
  ext ξ : 1
  simp only [ContinuousLinearMap.comp_apply]
  have h1 : T (V'.starProjection ξ) ∈ V :=
    cupAdjCLM_mem_invPartSpan N hinv hc (Submodule.starProjection_apply_mem V' ξ)
  have h2 : T (ξ - V'.starProjection ξ) ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_cupAdjCLM]
    have hv' : capAdjCLM N p v ∈ V' := capAdjCLM_mem_invPartSpan N hinv hc hv
    have horth : ξ - V'.starProjection ξ ∈ V'ᗮ := Submodule.sub_starProjection_mem_orthogonal ξ
    exact (Submodule.mem_orthogonal V' _).mp horth _ hv'
  have hdecomp : T ξ = T (V'.starProjection ξ) + T (ξ - V'.starProjection ξ) := by
    rw [← map_add, add_sub_cancel]
  rw [hdecomp, map_add, Submodule.starProjection_eq_self_iff.mpr h1,
    (Submodule.starProjection_apply_eq_zero_iff V).mpr h2, add_zero]

private theorem adjoint_starProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : Submodule ℂ H) [U.HasOrthogonalProjection] :
    U.starProjection.adjoint = U.starProjection := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have hx : x = U.starProjection x + (x - U.starProjection x) := (add_sub_cancel _ _).symm
  have hy : y = U.starProjection y + (y - U.starProjection y) := (add_sub_cancel _ _).symm
  have h1 : ⟪U.starProjection x, y - U.starProjection y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal U _).mp (Submodule.sub_starProjection_mem_orthogonal y) _
      (Submodule.starProjection_apply_mem U x)
  have h2 : ⟪x - U.starProjection x, U.starProjection y⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    have := (Submodule.mem_orthogonal U _).mp (Submodule.sub_starProjection_mem_orthogonal x) _
      (Submodule.starProjection_apply_mem U y)
    simp [this]
  conv_lhs => rw [hy, inner_add_right, h1, add_zero]
  conv_rhs => rw [hx, inner_add_left, h2, add_zero]

/-- Projection intertwining for `capAdjCLM`: adjoint form of
`starProjection_comp_cupAdjCLM`. -/
theorem capAdjCLM_comp_starProjection (N : ℕ) {α : Type*} {inv : α → α}
    (hinv : Function.Involutive inv) {m : ℕ} {c : Fin (m + 2) → α} {p : Fin (m + 1)}
    (hc : c p.castSucc = inv (c p.succ)) :
    (capAdjCLM N p).comp (invPartSpan N inv c).starProjection =
      (invPartSpan N inv (c ∘ skipAdj p)).starProjection.comp (capAdjCLM N p) := by
  have h := congrArg ContinuousLinearMap.adjoint (starProjection_comp_cupAdjCLM N hinv hc)
  simp only [ContinuousLinearMap.adjoint_comp, adjoint_cupAdjCLM, adjoint_starProjection] at h
  exact h

/-! ### Section 3: Bending Isomorphism and Temperley–Lieb Morphism Spaces -/

/-- Reverse and involution-conjugate the left color word `c` and append `c'`. -/
def invRevAppend {α : Type*} (inv : α → α) {k ℓ : ℕ} (c : Fin k → α) (c' : Fin ℓ → α) :
    Fin (k + ℓ) → α :=
  Fin.append (fun t : Fin k ↦ inv (c t.rev)) c'

/-- Reverse the left tuple `i` and append `j`. -/
def revAppend {β : Type*} {k ℓ : ℕ} (i : Fin k → β) (j : Fin ℓ → β) :
    Fin (k + ℓ) → β :=
  Fin.append (fun t : Fin k ↦ i t.rev) j

/-- Recover the reversed left prefix of length `k` from a tuple of length `k + ℓ`. -/
def revLeft {β : Type*} {k ℓ : ℕ} (x : Fin (k + ℓ) → β) : Fin k → β :=
  fun t ↦ x (Fin.castAdd ℓ t.rev)

/-- Recover the right suffix of length `ℓ` from a tuple of length `k + ℓ`. -/
def splitRight {β : Type*} {k ℓ : ℕ} (x : Fin (k + ℓ) → β) : Fin ℓ → β :=
  fun t ↦ x (Fin.natAdd k t)

@[simp]
theorem revAppend_castAdd {β : Type*} {k ℓ : ℕ} (i : Fin k → β) (j : Fin ℓ → β) (t : Fin k) :
    revAppend i j (Fin.castAdd ℓ t) = i t.rev := by
  simp [revAppend, Fin.append_left]

@[simp]
theorem revAppend_natAdd {β : Type*} {k ℓ : ℕ} (i : Fin k → β) (j : Fin ℓ → β) (t : Fin ℓ) :
    revAppend i j (Fin.natAdd k t) = j t := by
  simp [revAppend, Fin.append_right]

@[simp]
theorem invRevAppend_castAdd {α : Type*} (inv : α → α) {k ℓ : ℕ} (c : Fin k → α)
    (c' : Fin ℓ → α) (t : Fin k) :
    invRevAppend inv c c' (Fin.castAdd ℓ t) = inv (c t.rev) := by
  simp [invRevAppend, Fin.append_left]

@[simp]
theorem invRevAppend_natAdd {α : Type*} (inv : α → α) {k ℓ : ℕ} (c : Fin k → α)
    (c' : Fin ℓ → α) (t : Fin ℓ) :
    invRevAppend inv c c' (Fin.natAdd k t) = c' t := by
  simp [invRevAppend, Fin.append_right]

@[simp]
theorem revLeft_revAppend {β : Type*} {k ℓ : ℕ} (i : Fin k → β) (j : Fin ℓ → β) :
    revLeft (revAppend i j) = i := by
  funext t
  simp [revLeft]

@[simp]
theorem splitRight_revAppend {β : Type*} {k ℓ : ℕ} (i : Fin k → β) (j : Fin ℓ → β) :
    splitRight (revAppend i j) = j := by
  funext t
  simp [splitRight]

@[simp]
theorem revAppend_revLeft_splitRight {β : Type*} {k ℓ : ℕ} (x : Fin (k + ℓ) → β) :
    revAppend (revLeft x) (splitRight x) = x := by
  funext t
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) t
  · simp [revLeft]
  · simp [splitRight]

/-- Equivalence between pairs of tuples `(Fin k → β) × (Fin ℓ → β)` and `Fin (k + ℓ) → β`
given by `revAppend`. -/
def revAppendEquiv (β : Type*) (k ℓ : ℕ) :
    ((Fin k → β) × (Fin ℓ → β)) ≃ (Fin (k + ℓ) → β) where
  toFun p := revAppend p.1 p.2
  invFun x := (revLeft x, splitRight x)
  left_inv p := by ext <;> simp
  right_inv x := revAppend_revLeft_splitRight x

/-- Reindex `EuclideanSpace ℂ (Fin a → Fin N)` along an equality `a = b`. -/
noncomputable def reindexFinCLM (N : ℕ) {a b : ℕ} (h : a = b) :
    EuclideanSpace ℂ (Fin a → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin b → Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin b → Fin N ↦ v (i ∘ finCongr h))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem reindexFinCLM_apply (N : ℕ) {a b : ℕ} (h : a = b)
    (v : EuclideanSpace ℂ (Fin a → Fin N)) (i : Fin b → Fin N) :
    reindexFinCLM N h v i = v (i ∘ finCongr h) := by
  rw [reindexFinCLM, LinearMap.coe_toContinuousLinearMap']
  rfl

@[simp]
theorem reindexFinCLM_rfl (N : ℕ) {a : ℕ} :
    reindexFinCLM N (rfl : a = a) = ContinuousLinearMap.id ℂ _ := by
  ext v i
  simp

private theorem inner_single_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (v : EuclideanSpace ℂ ι) :
    ⟪EuclideanSpace.single i (1 : ℂ), v⟫_ℂ = v i := by
  rw [EuclideanSpace.inner_single_left]
  simp

private theorem sum_smul_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) :
    ∑ j : ι, v j • EuclideanSpace.single j (1 : ℂ) = v := by
  ext i
  simp [Pi.single_apply]

/-- The bending linear isomorphism identifying linear operators
`EuclideanSpace ℂ (Fin ℓ → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)` with vectors in
`EuclideanSpace ℂ (Fin (k + ℓ) → Fin N)` via Frobenius reciprocity. -/
noncomputable def bendOp (N : ℕ) {k ℓ : ℕ} :
    (EuclideanSpace ℂ (Fin ℓ → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)) ≃ₗ[ℂ]
      EuclideanSpace ℂ (Fin (k + ℓ) → Fin N) where
  toFun T := WithLp.toLp 2 (fun x : Fin (k + ℓ) → Fin N ↦
    ⟪EuclideanSpace.single (revLeft x) (1 : ℂ),
      T (EuclideanSpace.single (splitRight x) (1 : ℂ))⟫_ℂ)
  map_add' S T := by
    ext x
    change ⟪_, (S + T) _⟫_ℂ = ⟪_, S _⟫_ℂ + ⟪_, T _⟫_ℂ
    simp [inner_add_right]
  map_smul' c T := by
    ext x
    change ⟪_, (c • T) _⟫_ℂ = c * ⟪_, T _⟫_ℂ
    simp [inner_smul_right]
  invFun ξ := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i : Fin k → Fin N ↦
        ∑ j : Fin ℓ → Fin N, ξ (revAppend i j) * v j)
      map_add' := fun v w ↦ by
        ext i
        change (∑ j, ξ (revAppend i j) * (v j + w j)) =
          (∑ j, ξ (revAppend i j) * v j) + (∑ j, ξ (revAppend i j) * w j)
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext i
        change (∑ j, ξ (revAppend i j) * (c * v j)) = c * (∑ j, ξ (revAppend i j) * v j)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  left_inv T := by
    ext v i
    change (∑ j : Fin ℓ → Fin N,
      ⟪EuclideanSpace.single (revLeft (revAppend i j)) (1 : ℂ),
        T (EuclideanSpace.single (splitRight (revAppend i j)) (1 : ℂ))⟫_ℂ * v j) = (T v) i
    simp only [revLeft_revAppend, splitRight_revAppend]
    rw [← inner_single_one i (T v)]
    conv_rhs => rw [← sum_smul_single v, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_right, mul_comm]
  right_inv ξ := by
    ext x
    change ⟪EuclideanSpace.single (revLeft x) (1 : ℂ),
      WithLp.toLp 2 (fun i : Fin k → Fin N ↦
        ∑ j : Fin ℓ → Fin N, ξ (revAppend i j) *
          (EuclideanSpace.single (splitRight x) (1 : ℂ)) j)⟫_ℂ = ξ x
    rw [inner_single_one]
    simp

@[simp]
theorem bendOp_apply_revAppend (N : ℕ) {k ℓ : ℕ}
    (T : EuclideanSpace ℂ (Fin ℓ → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N))
    (i : Fin k → Fin N) (j : Fin ℓ → Fin N) :
    bendOp N T (revAppend i j) =
      ⟪EuclideanSpace.single i (1 : ℂ), T (EuclideanSpace.single j (1 : ℂ))⟫_ℂ := by
  change ⟪EuclideanSpace.single (revLeft (revAppend i j)) (1 : ℂ),
    T (EuclideanSpace.single (splitRight (revAppend i j)) (1 : ℂ))⟫_ℂ = _
  simp

@[simp]
theorem bendOp_symm_apply (N : ℕ) {k ℓ : ℕ}
    (ξ : EuclideanSpace ℂ (Fin (k + ℓ) → Fin N))
    (v : EuclideanSpace ℂ (Fin ℓ → Fin N)) (i : Fin k → Fin N) :
    (bendOp N).symm ξ v i = ∑ j : Fin ℓ → Fin N, ξ (revAppend i j) * v j := by
  rw [bendOp]
  rfl

/-- `bendOp` preserves the Hilbert–Schmidt inner product. -/
theorem inner_bendOp (N : ℕ) {k ℓ : ℕ}
    (S T : EuclideanSpace ℂ (Fin ℓ → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)) :
    ⟪bendOp N S, bendOp N T⟫_ℂ = LinearMap.trace ℂ _ (S.adjoint.comp T).toLinearMap := by
  rw [PiLp.inner_apply]
  rw [← (revAppendEquiv (Fin N) k ℓ).sum_comp]
  rw [Fintype.sum_prod_type_right]
  have hbasis := LinearMap.trace_eq_matrix_trace ℂ
    (EuclideanSpace.basisFun (Fin ℓ → Fin N) ℂ).toBasis (S.adjoint.comp T).toLinearMap
  rw [hbasis, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  rw [← inner_single_one j (S.adjoint (T (EuclideanSpace.single j (1 : ℂ)))),
    ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪bendOp N S (revAppend i j), bendOp N T (revAppend i j)⟫_ℂ = _
  rw [bendOp_apply_revAppend, bendOp_apply_revAppend, inner_single_one, inner_single_one]

/-- The diagram operator `T_π : (ℂ^N)^{⊗ ℓ} → (ℂ^N)^{⊗ k}` associated to a partition `π` of
`Fin (k + ℓ)`. -/
noncomputable def diagramOp (N : ℕ) {k ℓ : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))) :
    EuclideanSpace ℂ (Fin ℓ → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N) :=
  (bendOp N).symm (invPartVec N π)

@[simp]
theorem bendOp_diagramOp (N : ℕ) {k ℓ : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))) :
    bendOp N (diagramOp N π) = invPartVec N π :=
  (bendOp N).apply_symm_apply _

theorem diagramOp_matrix_entry (N : ℕ) {k ℓ : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin (k + ℓ))))
    (i : Fin k → Fin N) (j : Fin ℓ → Fin N) :
    ⟪EuclideanSpace.single i (1 : ℂ), diagramOp N π (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
      Setoid.kroneckerDelta (R := ℂ) π.toSetoid
        (fun a : ↥(Finset.univ : Finset (Fin (k + ℓ))) ↦ revAppend i j a.1) := by
  rw [← bendOp_apply_revAppend, bendOp_diagramOp, invPartVec_apply]

/-- The Temperley–Lieb morphism space `Hom(c', c)` of operators whose bent vector lies in
`invPartSpan N inv (invRevAppend inv c c')`. -/
noncomputable def tlHomSpace (N : ℕ) {α : Type*} (inv : α → α) {k ℓ : ℕ}
    (c : Fin k → α) (c' : Fin ℓ → α) :
    Submodule ℂ (EuclideanSpace ℂ (Fin ℓ → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)) :=
  (invPartSpan N inv (invRevAppend inv c c')).comap (bendOp N).toLinearMap

@[simp]
theorem mem_tlHomSpace_iff (N : ℕ) {α : Type*} {inv : α → α} {k ℓ : ℕ}
    {c : Fin k → α} {c' : Fin ℓ → α}
    {T : EuclideanSpace ℂ (Fin ℓ → Fin N) →L[ℂ] EuclideanSpace ℂ (Fin k → Fin N)} :
    T ∈ tlHomSpace N inv c c' ↔ bendOp N T ∈ invPartSpan N inv (invRevAppend inv c c') :=
  Iff.rfl

theorem diagramOp_mem_tlHomSpace (N : ℕ) {α : Type*} {inv : α → α} {k ℓ : ℕ}
    {c : Fin k → α} {c' : Fin ℓ → α}
    {π : Finpartition (Finset.univ : Finset (Fin (k + ℓ)))}
    (hπ : π ∈ invPairings inv (invRevAppend inv c c')) :
    diagramOp N π ∈ tlHomSpace N inv c c' := by
  rw [mem_tlHomSpace_iff, bendOp_diagramOp]
  exact invPartVec_mem_invPartSpan N hπ

theorem tlHomSpace_eq_span_diagramOp (N : ℕ) {α : Type*} (inv : α → α) {k ℓ : ℕ}
    (c : Fin k → α) (c' : Fin ℓ → α) :
    tlHomSpace N inv c c' =
      Submodule.span ℂ (diagramOp N '' (invPairings inv (invRevAppend inv c c') : Set _)) := by
  ext T
  rw [mem_tlHomSpace_iff, invPartSpan_def]
  let S : Set (Finpartition (Finset.univ : Finset (Fin (k + ℓ)))) :=
    (invPairings inv (invRevAppend inv c c') : Set _)
  have himg : diagramOp N '' S = (bendOp N).symm.toLinearMap '' (invPartVec N '' S) := by
    rw [← Set.image_comp]; rfl
  change bendOp N T ∈ Submodule.span ℂ (invPartVec N '' S) ↔ T ∈ Submodule.span ℂ (diagramOp N '' S)
  rw [himg, ← Submodule.map_span]
  constructor
  · intro h
    exact ⟨bendOp N T, h, (bendOp N).symm_apply_apply T⟩
  · rintro ⟨ξ, hξ, rfl⟩
    simpa using hξ

end PaperLib.CStarAlgebra
