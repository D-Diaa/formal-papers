module

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.GaleBase
public import PaperLib.Combinatorics.Matroid.Positroid.Basic

/-!
# Lattice Path Matroids and Greedy-Pairing Quotients

This module develops lattice path matroids (Bonin, de Mier, and Noy) on `Fin n` and the
greedy-pairing quotient characterization (Benedetti and Knauer):
1. **Interval transversals and lattice path matroids**: `Matroid.lpmIntervals`,
   `Matroid.latticePathMatroid`, Gale-interval base criterion, rank, Gale-extremal bases,
   positroid realizability, Whitney duality, and uniform matroids.
2. **Greedy-pairing quotient criterion**: `Matroid.LpmGreedyPairing` and equivalence with
   `(latticePathMatroid hU'L').IsQuotient (latticePathMatroid hUL)`.
3. **Concrete witnesses**: non-uniform elementary quotient and sharpness witnesses on `Fin 5`
   and `Fin 7`.

## Main declarations
- `Matroid.compl_galeLe_compl_iff`, `Matroid.lpmIntervals`, `Matroid.latticePathMatroid`,
  `Matroid.latticePathMatroid_isBase_coe_iff`, `Matroid.galeMinBase_latticePathMatroid`,
  `Matroid.galeMaxBase_latticePathMatroid`, `Matroid.isPositroid_latticePathMatroid`,
  `Matroid.latticePathMatroid_dual`, `Matroid.IsLatticePathMatroid`,
  `Matroid.isLatticePathMatroid_unif`.
- `Matroid.LpmGreedyPairing`, `Matroid.lpmGreedyPairing_iff_exists_orderEmb`,
  `Matroid.latticePathMatroid_isQuotient_iff`,
  `Matroid.latticePathMatroid_isQuotient_iff_exists_orderEmb`.
- `Matroid.isQuotient_latticePathMatroid_fin5_witness`,
  `Matroid.not_isQuotient_latticePathMatroid_fin7_witness`,
  `Matroid.not_isQuotient_latticePathMatroid_fin5_sharpness`.
-/

@[expose] public section
open Set Function
namespace Matroid

/-! ### 1. Interval Transversals and Lattice Path Matroids -/
section LatticePathBasic
variable {n : ℕ} {U L B : Finset (Fin n)}

private lemma orderEmb_val_add_sub_le {k : ℕ} (f : Fin k ↪o Fin n) {r s : Fin k} (hrs : r ≤ s) :
    (f r).val + (s.val - r.val) ≤ (f s).val := by
  have h : ∀ m (hm : m < k), r.val ≤ m → (f r).val + (m - r.val) ≤ (f ⟨m, hm⟩).val := by
    intro m hm hrm; induction m, hrm using Nat.le_induction with
    | base => simp
    | succ d _ ih =>
      have : (f ⟨d, by omega⟩).val < (f ⟨d + 1, hm⟩).val :=
        f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self d))
      have := ih (by omega); omega
  exact h s.val s.isLt (Fin.le_def.mp hrs)

private lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α} {k₁ k₂ : ℕ}
    (h₁ : s₁.card = k₁) (h₂ : s₂.card = k₂) (hs : s₁ = s₂) {i₁ : Fin k₁} {i₂ : Fin k₂}
    (hi : i₁.val = i₂.val) : s₁.orderEmbOfFin h₁ i₁ = s₂.orderEmbOfFin h₂ i₂ := by
  subst hs; cases h₁.symm.trans h₂; exact congr_arg _ (Fin.ext hi)

private lemma card_filter_add_sdiff {α : Type*} [DecidableEq α] {A C : Finset α} (hAC : A ⊆ C)
    (p : α → Prop) [DecidablePred p] :
    (A.filter p).card + ((C \ A).filter p).card = (C.filter p).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_sdiff_self_right),
    ← Finset.filter_union, Finset.union_sdiff_of_subset hAC]

private lemma card_filter_orderEmb {α : Type*} [LinearOrder α] {s : Finset α} {k : ℕ}
    (hs : s.card = k) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = (Finset.univ.filter fun i : Fin k ↦ p (s.orderEmbOfFin hs i)).card := by
  rw [← Finset.card_image_of_injective _ (s.orderEmbOfFin hs).injective]; congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨ha, hp⟩ ↦ ?_, fun ⟨i, hp, hi⟩ ↦ ⟨hi ▸ Finset.orderEmbOfFin_mem s hs i, hi ▸ hp⟩⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.image_orderEmbOfFin_univ s hs ▸ ha)
  exact ⟨i, hp, rfl⟩

private lemma card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] {s : Finset α} {k : ℕ}
    (hs : s.card = k) (i : Fin k) : (s.filter (· < s.orderEmbOfFin hs i)).card = i.val := by
  rw [card_filter_orderEmb hs, show (Finset.univ.filter fun j : Fin k ↦
      s.orderEmbOfFin hs j < s.orderEmbOfFin hs i) = Finset.univ.filter (·.val < i.val) by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrderEmbedding.lt_iff_lt,
      Fin.lt_def],
    Fin.card_filter_val_lt, Nat.min_eq_right i.isLt.le]

private lemma card_filter_le_orderEmbOfFin {α : Type*} [LinearOrder α] {s : Finset α} {k : ℕ}
    (hs : s.card = k) (i : Fin k) : (s.filter (· ≤ s.orderEmbOfFin hs i)).card = i.val + 1 := by
  rw [card_filter_orderEmb hs, show (Finset.univ.filter fun j : Fin k ↦
      s.orderEmbOfFin hs j ≤ s.orderEmbOfFin hs i) = Finset.univ.filter (·.val < i.val + 1) by
    ext; simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrderEmbedding.le_iff_le,
      Fin.le_def]; omega, Fin.card_filter_val_lt, Nat.min_eq_right i.isLt]

private lemma mem_exists_orderEmbOfFin {α : Type*} [LinearOrder α] {s : Finset α} {k : ℕ}
    (hs : s.card = k) {x : α} (hx : x ∈ s) : ∃ i : Fin k, s.orderEmbOfFin hs i = x := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.image_orderEmbOfFin_univ s hs ▸ hx)
  exact ⟨i, rfl⟩

/-- Complementation in a finite linear order reverses Gale dominance. -/
theorem compl_galeLe_compl_iff {α : Type*} [LinearOrder α] [Fintype α] {A B : Finset α} :
    (Finset.univ \ B).GaleLe (Finset.univ \ A) ↔ A.GaleLe B := by
  rw [Finset.galeLe_iff_card_filter_le, Finset.galeLe_iff_card_filter_le]
  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  refine ⟨fun ⟨hc, hle⟩ ↦ ⟨by omega, fun x ↦ ?_⟩, fun ⟨hc, hle⟩ ↦ ⟨by omega, fun x ↦ ?_⟩⟩ <;>
    { have := card_filter_add_sdiff (Finset.subset_univ A) (· ≤ x)
      have := card_filter_add_sdiff (Finset.subset_univ B) (· ≤ x); have := hle x; omega }

/-- The ordered interval family `[u_r, ℓ_r]` on `Fin n` associated to `hUL : U.GaleLe L`. -/
def lpmIntervals (hUL : U.GaleLe L) (r : Fin U.card) : Set (Fin n) :=
  Set.Icc (U.orderEmbOfFin rfl r) (L.orderEmbOfFin hUL.card_eq.symm r)

/-- Unfolded definition of `Matroid.lpmIntervals`. -/
theorem lpmIntervals_def (hUL : U.GaleLe L) (r : Fin U.card) :
    lpmIntervals hUL r = Set.Icc (U.orderEmbOfFin rfl r) (L.orderEmbOfFin hUL.card_eq.symm r) :=
  rfl

@[simp, grind =] theorem mem_lpmIntervals_iff {hUL : U.GaleLe L} {r : Fin U.card} {x : Fin n} :
    x ∈ lpmIntervals hUL r ↔
      U.orderEmbOfFin rfl r ≤ x ∧ x ≤ L.orderEmbOfFin hUL.card_eq.symm r := Iff.rfl

private lemma isFullTransversal_lpmIntervals_of_galeLe (hUL : U.GaleLe L) (hUB : U.GaleLe B)
    (hBL : B.GaleLe L) : IsFullTransversal (lpmIntervals hUL) (B : Set (Fin n)) :=
  let b := B.orderEmbOfFin hUB.card_eq.symm
  let f : Fin U.card → (B : Set (Fin n)) := fun r ↦ ⟨b r, Finset.orderEmbOfFin_mem B _ r⟩
  ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h ↦ b.injective (Subtype.mk.inj h), by simp [hUB.card_eq]⟩), fun r ↦
    ⟨hUB.orderEmbOfFin_le r,
      (Finset.galeLe_iff_orderEmbOfFin hUB.card_eq.symm hUL.card_eq.symm).mp hBL r⟩⟩

private lemma transversalMatroid_lpmIntervals_rank (hUL : U.GaleLe L) :
    (transversalMatroid (Set.univ : Set (Fin n)) (lpmIntervals hUL)).rank = U.card := by
  let M := transversalMatroid (Set.univ : Set (Fin n)) (lpmIntervals hUL)
  refine le_antisymm (by simpa using transversalMatroid_rank_le Set.univ (lpmIntervals hUL)) ?_
  have hft := isFullTransversal_lpmIntervals_of_galeLe hUL (Finset.GaleLe.refl U) hUL
  have hle := (transversalMatroid_indep_iff.mpr
    ⟨subset_univ _, (isFullTransversal_iff_isPartialTransversal.mp hft).2⟩).encard_le_eRank
  rw [← M.cast_rank_eq, encard_coe_eq_coe_finsetCard] at hle; exact Nat.cast_le.mp hle

/-- Interval-transversal base characterization (Bonin, de Mier, and Noy). -/
theorem transversalMatroid_lpmIntervals_isBase_coe_iff (hUL : U.GaleLe L) :
    (transversalMatroid (Set.univ : Set (Fin n)) (lpmIntervals hUL)).IsBase (B : Set (Fin n)) ↔
      U.GaleLe B ∧ B.GaleLe L := by
  let M := transversalMatroid (Set.univ : Set (Fin n)) (lpmIntervals hUL)
  have hrk : M.rank = U.card := transversalMatroid_lpmIntervals_rank hUL
  refine ⟨fun hB ↦ ?_, fun ⟨hUB, hBL⟩ ↦ ?_⟩
  · have hBc : B.card = U.card := by have h := hB.ncard_eq_rank; rwa [ncard_coe_finset, hrk] at h
    obtain ⟨_, g, hg_inj, hg_mem⟩ := transversalMatroid_indep_iff.mp hB.indep
    refine ⟨(Finset.galeLe_iff_card_filter_le U B).mpr ⟨hBc.symm, fun t ↦ ?_⟩,
      (Finset.galeLe_iff_card_filter_ge B L).mpr ⟨hBc.trans hUL.card_eq, fun t ↦ ?_⟩⟩
    · simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
        (fun x : ↥(B.filter (· ≤ t)) ↦
          let xb : ↑(B : Set (Fin n)) := ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
          (⟨U.orderEmbOfFin rfl (g xb), Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem U rfl _,
            (hg_mem xb).1.trans (Finset.mem_filter.mp x.2).2⟩⟩ : ↥(U.filter (· ≤ t))))
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (hg_inj ((U.orderEmbOfFin rfl).injective
          (Subtype.mk.inj h))))
    · simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
        (fun x : ↥(B.filter (t ≤ ·)) ↦
          let xb : ↑(B : Set (Fin n)) := ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
          (⟨L.orderEmbOfFin hUL.card_eq.symm (g xb), Finset.mem_filter.mpr
            ⟨Finset.orderEmbOfFin_mem L _ _, (Finset.mem_filter.mp x.2).2.trans (hg_mem xb).2⟩⟩ :
              ↥(L.filter (t ≤ ·))))
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (hg_inj
          ((L.orderEmbOfFin hUL.card_eq.symm).injective (Subtype.mk.inj h))))
  · obtain ⟨_, hpt⟩ := isFullTransversal_iff_isPartialTransversal.mp
      (isFullTransversal_lpmIntervals_of_galeLe hUL hUB hBL)
    have hind : M.Indep (B : Set (Fin n)) := transversalMatroid_indep_iff.mpr ⟨subset_univ _, hpt⟩
    exact hind.isBase_of_eRk_ge B.finite_toSet (by
      rw [hind.eRk_eq_encard, ← M.cast_rank_eq, encard_coe_eq_coe_finsetCard, hrk, hUB.card_eq])

/-- The *lattice path matroid* `M[U, L]` on `Fin n` associated to `hUL : U.GaleLe L`. -/
def latticePathMatroid (hUL : U.GaleLe L) : Matroid (Fin n) :=
  transversalMatroid Set.univ (lpmIntervals hUL)

/-- Unfolded definition of `Matroid.latticePathMatroid`. -/
theorem latticePathMatroid_def (hUL : U.GaleLe L) :
    latticePathMatroid hUL = transversalMatroid Set.univ (lpmIntervals hUL) := rfl

/-- Every lattice path matroid on `Fin n` is a finite matroid. -/
instance instFiniteLatticePathMatroid (hUL : U.GaleLe L) : (latticePathMatroid hUL).Finite :=
  inferInstance

@[simp, grind =] theorem latticePathMatroid_ground (hUL : U.GaleLe L) :
    (latticePathMatroid hUL).E = Set.univ := rfl

@[simp, grind =] theorem latticePathMatroid_isBase_coe_iff (hUL : U.GaleLe L) :
    (latticePathMatroid hUL).IsBase (B : Set (Fin n)) ↔ U.GaleLe B ∧ B.GaleLe L :=
  transversalMatroid_lpmIntervals_isBase_coe_iff hUL

/-- Set-level base characterization of `latticePathMatroid hUL`. -/
theorem latticePathMatroid_isBase_iff (hUL : U.GaleLe L) {S : Set (Fin n)} :
    (latticePathMatroid hUL).IsBase S ↔
      ∃ B' : Finset (Fin n), S = B' ∧ U.GaleLe B' ∧ B'.GaleLe L :=
  ⟨fun hS ↦ ⟨S.toFinite.toFinset, S.toFinite.coe_toFinset.symm,
      (latticePathMatroid_isBase_coe_iff hUL).mp (S.toFinite.coe_toFinset.symm ▸ hS)⟩,
    fun ⟨_, hSB', hUB', hB'L⟩ ↦ hSB' ▸ (latticePathMatroid_isBase_coe_iff hUL).mpr ⟨hUB', hB'L⟩⟩

/-- The lower bounding finset `U` is a base of `latticePathMatroid hUL`. -/
theorem latticePathMatroid_isBase_left (hUL : U.GaleLe L) :
    (latticePathMatroid hUL).IsBase (U : Set (Fin n)) :=
  (latticePathMatroid_isBase_coe_iff hUL).mpr ⟨Finset.GaleLe.refl U, hUL⟩

/-- The upper bounding finset `L` is a base of `latticePathMatroid hUL`. -/
theorem latticePathMatroid_isBase_right (hUL : U.GaleLe L) :
    (latticePathMatroid hUL).IsBase (L : Set (Fin n)) :=
  (latticePathMatroid_isBase_coe_iff hUL).mpr ⟨hUL, Finset.GaleLe.refl L⟩

@[simp] theorem latticePathMatroid_rank (hUL : U.GaleLe L) :
    (latticePathMatroid hUL).rank = U.card := transversalMatroid_lpmIntervals_rank hUL

@[simp] theorem latticePathMatroid_eRank (hUL : U.GaleLe L) :
    (latticePathMatroid hUL).eRank = U.card := by
  rw [← (latticePathMatroid hUL).cast_rank_eq, latticePathMatroid_rank]

@[simp] theorem galeMinBase_latticePathMatroid (hUL : U.GaleLe L) :
    (latticePathMatroid hUL).galeMinBase = U :=
  ((latticePathMatroid hUL).eq_galeMinBase_of_isBase_of_forall_galeLe
    (latticePathMatroid_isBase_left hUL)
    fun _ hB' ↦ ((latticePathMatroid_isBase_coe_iff hUL).mp hB').1).symm

@[simp] theorem galeMaxBase_latticePathMatroid (hUL : U.GaleLe L) :
    (latticePathMatroid hUL).galeMaxBase = L :=
  ((latticePathMatroid hUL).eq_galeMaxBase_of_isBase_of_forall_galeLe
    (latticePathMatroid_isBase_right hUL)
    fun _ hB' ↦ ((latticePathMatroid_isBase_coe_iff hUL).mp hB').2).symm

/-- Two lattice path matroids on `Fin n` coincide iff their bounding pairs coincide. -/
theorem latticePathMatroid_eq_iff {U₁ L₁ U₂ L₂ : Finset (Fin n)}
    (h₁ : U₁.GaleLe L₁) (h₂ : U₂.GaleLe L₂) :
    latticePathMatroid h₁ = latticePathMatroid h₂ ↔ U₁ = U₂ ∧ L₁ = L₂ :=
  ⟨fun h ↦ ⟨by simpa only [galeMinBase_latticePathMatroid] using congr_arg galeMinBase h,
      by simpa only [galeMaxBase_latticePathMatroid] using congr_arg galeMaxBase h⟩,
    fun ⟨hU, hL⟩ ↦ by subst hU hL; rfl⟩

/-- Every lattice path matroid is a positroid over every linearly ordered field `K`. -/
theorem isPositroid_latticePathMatroid (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (hUL : U.GaleLe L) :
    PaperLib.Matroid.IsPositroid K (latticePathMatroid hUL) := by
  let A : Fin U.card → Finset (Fin n) :=
    fun r ↦ Finset.Icc (U.orderEmbOfFin rfl r) (L.orderEmbOfFin hUL.card_eq.symm r)
  have hA : (fun r ↦ (A r : Set (Fin n))) = lpmIntervals hUL := by funext r; simp [A, lpmIntervals]
  rw [latticePathMatroid_def, ← hA]
  exact PaperLib.Matroid.isPositroid_transversalMatroid_of_ordConnected K A
    (fun r ↦ by simpa [A] using Set.ordConnected_Icc)
    ⟨U, hA.symm ▸ isFullTransversal_lpmIntervals_of_galeLe hUL (Finset.GaleLe.refl U) hUL⟩

/-- Whitney dual of a lattice path matroid: `(M[U, L])✶ = M[univ \ L, univ \ U]`. -/
theorem latticePathMatroid_dual (hUL : U.GaleLe L) :
    (latticePathMatroid hUL)✶ = latticePathMatroid (compl_galeLe_compl_iff.mpr hUL) := by
  refine ext_isBase (by simp) fun S _ ↦ ?_
  let Bf : Finset (Fin n) := S.toFinite.toFinset
  rw [← S.toFinite.coe_toFinset, dual_isBase_iff (by simp), latticePathMatroid_ground,
    latticePathMatroid_isBase_coe_iff,
    show (Set.univ : Set (Fin n)) \ (Bf : Set (Fin n)) = ↑(Finset.univ \ Bf) by simp,
    latticePathMatroid_isBase_coe_iff, ← compl_galeLe_compl_iff (A := U),
    ← compl_galeLe_compl_iff (B := L), sdiff_sdiff_eq_self (Finset.subset_univ Bf), and_comm]

/-- Predicate asserting that `M` is realized as `latticePathMatroid hUL` for some `U, L`. -/
def IsLatticePathMatroid (M : Matroid (Fin n)) : Prop :=
  ∃ (U L : Finset (Fin n)) (hUL : U.GaleLe L), M = latticePathMatroid hUL

/-- Unfolded definition of `Matroid.IsLatticePathMatroid`. -/
theorem isLatticePathMatroid_def (M : Matroid (Fin n)) :
    M.IsLatticePathMatroid =
      (∃ (U L : Finset (Fin n)) (hUL : U.GaleLe L), M = latticePathMatroid hUL) := by rfl

@[simp, grind =] theorem isLatticePathMatroid_iff {M : Matroid (Fin n)} :
    M.IsLatticePathMatroid ↔
      ∃ (U L : Finset (Fin n)) (hUL : U.GaleLe L), M = latticePathMatroid hUL := by
  rw [isLatticePathMatroid_def]

/-- Every lattice path matroid has ground set `Set.univ`. -/
theorem IsLatticePathMatroid.ground_eq {M : Matroid (Fin n)} (hM : M.IsLatticePathMatroid) :
    M.E = Set.univ := by obtain ⟨_, _, _, rfl⟩ := hM; simp

/-- Every lattice path matroid is a positroid over any linearly ordered field `K`. -/
theorem IsLatticePathMatroid.isPositroid {M : Matroid (Fin n)} (hM : M.IsLatticePathMatroid)
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    PaperLib.Matroid.IsPositroid K M := by
  obtain ⟨_, _, hUL, rfl⟩ := hM; exact isPositroid_latticePathMatroid K hUL

/-- The class of lattice path matroids on `Fin n` is closed under duality. -/
theorem IsLatticePathMatroid.dual {M : Matroid (Fin n)} (hM : M.IsLatticePathMatroid) :
    M✶.IsLatticePathMatroid := by
  obtain ⟨_, _, hUL, rfl⟩ := hM; exact ⟨_, _, _, latticePathMatroid_dual hUL⟩

/-- `latticePathMatroid hUL` satisfies `IsLatticePathMatroid`. -/
theorem isLatticePathMatroid_latticePathMatroid (hUL : U.GaleLe L) :
    (latticePathMatroid hUL).IsLatticePathMatroid := ⟨U, L, hUL, rfl⟩

/-- Every uniform matroid `Matroid.unif k n` with `k ≤ n` is a lattice path matroid. -/
theorem isLatticePathMatroid_unif {k : ℕ} (hk : k ≤ n) :
    (Matroid.unif k n).IsLatticePathMatroid := by
  let uEmb : Fin k ↪o Fin n := Fin.castLEOrderEmb hk
  let lEmb : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun r : Fin k ↦ ⟨n - k + r.val, by omega⟩)
    (fun _ _ hab ↦ Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega))
  let U₀ : Finset (Fin n) := Finset.univ.map uEmb.toEmbedding
  let L₀ : Finset (Fin n) := Finset.univ.map lEmb.toEmbedding
  have hU : U₀.card = k := by simp [U₀]
  have hL : L₀.card = k := by simp [L₀]
  have hu : ∀ r, U₀.orderEmbOfFin hU r = uEmb r :=
    congr_fun (Finset.orderEmbOfFin_unique hU (fun r ↦ by simp [U₀]) uEmb.strictMono).symm
  have hl : ∀ r, L₀.orderEmbOfFin hL r = lEmb r :=
    congr_fun (Finset.orderEmbOfFin_unique hL (fun r ↦ by simp [L₀]) lEmb.strictMono).symm
  have hUL : U₀.GaleLe L₀ := (Finset.galeLe_iff_orderEmbOfFin hU hL).mpr fun r ↦ by
    rw [hu r, hl r, Fin.le_def]; change r.val ≤ n - k + r.val; omega
  refine ⟨U₀, L₀, hUL, ext_isBase (by simp) fun S _ ↦ ?_⟩
  let Bf : Finset (Fin n) := S.toFinite.toFinset
  rw [show S = Bf from S.toFinite.coe_toFinset.symm, unif_isBase_iff hk,
    encard_coe_eq_coe_finsetCard, Nat.cast_inj, latticePathMatroid_isBase_coe_iff]
  refine ⟨fun hBf ↦ ⟨(Finset.galeLe_iff_orderEmbOfFin hU hBf).mpr fun r ↦ ?_,
      (Finset.galeLe_iff_orderEmbOfFin hBf hL).mpr fun r ↦ ?_⟩,
    fun ⟨hUB, _⟩ ↦ hUB.card_eq.symm.trans hU⟩
  · rw [hu r, Fin.le_def]
    have h0 := orderEmb_val_add_sub_le (Bf.orderEmbOfFin hBf) (r := ⟨0, r.pos⟩) (s := r)
      (Fin.le_def.mpr (Nat.zero_le _))
    change r.val ≤ (Bf.orderEmbOfFin hBf r).val
    rw [show (⟨0, r.pos⟩ : Fin k).val = 0 from rfl] at h0; omega
  · rw [hl r, Fin.le_def]
    have hlast : k - 1 < k := Nat.sub_lt r.pos Nat.zero_lt_one
    have h1 := orderEmb_val_add_sub_le (Bf.orderEmbOfFin hBf) (r := r) (s := ⟨k - 1, hlast⟩)
      (Fin.le_def.mpr (Nat.le_sub_one_of_lt r.isLt))
    have := (Bf.orderEmbOfFin hBf ⟨k - 1, hlast⟩).isLt; have := r.isLt
    change (Bf.orderEmbOfFin hBf r).val ≤ n - k + r.val
    rw [show (⟨k - 1, hlast⟩ : Fin k).val = k - 1 from rfl] at h1; omega

/-- Non-tautology witness: the rank-2 transversal matroid on `Fin 4` with alternating blocks
`{0, 2}` and `{1, 3}` is not a lattice path matroid. -/
theorem not_isLatticePathMatroid_alternatingParallel_fin4 :
    ¬ (transversalMatroid (Set.univ : Set (Fin 4))
        (fun i : Fin 2 ↦ if i = 0 then ({0, 2} : Set (Fin 4)) else {1, 3})).IsLatticePathMatroid :=
  fun h ↦ PaperLib.Matroid.not_isPositroid_alternatingParallel_fin4 ℚ (h.isPositroid ℚ)
end LatticePathBasic

/-! ### 2. Benedetti–Knauer Greedy-Pairing Quotient Characterization -/
section GreedyPairing
variable {n : ℕ} {U' L' U L : Finset (Fin n)}

/-- The *greedy-pairing condition* of Benedetti and Knauer for `(U', L')` inside `(U, L)`. -/
def LpmGreedyPairing (U' L' U L : Finset (Fin n)) : Prop :=
  U' ⊆ U ∧ L' ⊆ L ∧ ∃ hz : (U \ U').card = (L \ L').card, ∀ s : Fin (U \ U').card,
    (L.filter (· < (L \ L').orderEmbOfFin hz.symm s)).card ≤
      (U.filter (· < (U \ U').orderEmbOfFin rfl s)).card ∧
    (((U \ U').orderEmbOfFin rfl s).val : ℤ) - (((L \ L').orderEmbOfFin hz.symm s).val : ℤ) ≤
      ((U.filter (· < (U \ U').orderEmbOfFin rfl s)).card : ℤ) -
        ((L.filter (· < (L \ L').orderEmbOfFin hz.symm s)).card : ℤ)

/-- Unfolded definition of `Matroid.LpmGreedyPairing`. -/
theorem lpmGreedyPairing_def (U' L' U L : Finset (Fin n)) :
    LpmGreedyPairing U' L' U L = (U' ⊆ U ∧ L' ⊆ L ∧ ∃ hz : (U \ U').card = (L \ L').card,
      ∀ s : Fin (U \ U').card,
        (L.filter (· < (L \ L').orderEmbOfFin hz.symm s)).card ≤
          (U.filter (· < (U \ U').orderEmbOfFin rfl s)).card ∧
        (((U \ U').orderEmbOfFin rfl s).val : ℤ) - (((L \ L').orderEmbOfFin hz.symm s).val : ℤ) ≤
          ((U.filter (· < (U \ U').orderEmbOfFin rfl s)).card : ℤ) -
            ((L.filter (· < (L \ L').orderEmbOfFin hz.symm s)).card : ℤ)) := by rfl

@[grind =] theorem lpmGreedyPairing_iff :
    LpmGreedyPairing U' L' U L ↔ U' ⊆ U ∧ L' ⊆ L ∧ ∃ hz : (U \ U').card = (L \ L').card,
      ∀ s : Fin (U \ U').card,
        (L.filter (· < (L \ L').orderEmbOfFin hz.symm s)).card ≤
          (U.filter (· < (U \ U').orderEmbOfFin rfl s)).card ∧
        (((U \ U').orderEmbOfFin rfl s).val : ℤ) - (((L \ L').orderEmbOfFin hz.symm s).val : ℤ) ≤
          ((U.filter (· < (U \ U').orderEmbOfFin rfl s)).card : ℤ) -
            ((L.filter (· < (L \ L').orderEmbOfFin hz.symm s)).card : ℤ) := by
  rw [lpmGreedyPairing_def]

/-- Decidability of `Matroid.LpmGreedyPairing`. -/
instance instDecidableLpmGreedyPairing (U' L' U L : Finset (Fin n)) :
    Decidable (LpmGreedyPairing U' L' U L) := decidable_of_iff _ lpmGreedyPairing_iff.symm

/-- Left inclusion `U' ⊆ U` from `LpmGreedyPairing U' L' U L`. -/
theorem LpmGreedyPairing.subset_left (h : LpmGreedyPairing U' L' U L) : U' ⊆ U := h.1

/-- Right inclusion `L' ⊆ L` from `LpmGreedyPairing U' L' U L`. -/
theorem LpmGreedyPairing.subset_right (h : LpmGreedyPairing U' L' U L) : L' ⊆ L := h.2.1

/-- Reflexivity of `LpmGreedyPairing` when `(U', L') = (U, L)`. -/
theorem LpmGreedyPairing.refl (U L : Finset (Fin n)) : LpmGreedyPairing U L U L :=
  ⟨Finset.Subset.refl U, Finset.Subset.refl L, by simp, fun s ↦ by simp at s; exact s.elim0⟩

private lemma exists_sdiff_index_orderEmb {S S' : Finset (Fin n)} {k z : ℕ}
    (hS : S.card = k) (hz : (S \ S').card = z) :
    ∃ emb : Fin z ↪o Fin k, Finset.univ.image (S.orderEmbOfFin hS ∘ emb) = S \ S' ∧
      ⇑((S \ S').orderEmbOfFin hz) = S.orderEmbOfFin hS ∘ emb := by
  let u := S.orderEmbOfFin hS; let D : Finset (Fin k) := Finset.univ.filter fun r ↦ u r ∉ S'
  have hD : D.image u = S \ S' := by
    ext x; simp only [D, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    exact ⟨fun ⟨r, hr, hrx⟩ ↦ ⟨hrx ▸ Finset.orderEmbOfFin_mem S hS r, hrx ▸ hr⟩,
      fun ⟨hxS, hxS'⟩ ↦ let ⟨r, hr⟩ := mem_exists_orderEmbOfFin hS hxS; ⟨r, hr.symm ▸ hxS', hr⟩⟩
  have hDc : D.card = z := by rw [← hz, ← hD, Finset.card_image_of_injective _ u.injective]
  have himg : Finset.univ.image (u ∘ D.orderEmbOfFin hDc) = S \ S' := by
    rw [← Finset.image_image, Finset.image_orderEmbOfFin_univ, hD]
  exact ⟨D.orderEmbOfFin hDc, himg, (Finset.orderEmbOfFin_unique hz
    (fun s ↦ himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
    (u.strictMono.comp (D.orderEmbOfFin hDc).strictMono)).symm⟩

/-- Equivalence of `Matroid.LpmGreedyPairing` with strictly increasing index embeddings. -/
theorem lpmGreedyPairing_iff_exists_orderEmb (hUL : U.GaleLe L) :
    LpmGreedyPairing U' L' U L ↔ U' ⊆ U ∧ L' ⊆ L ∧
      ∃ (z : ℕ) (iEmb jEmb : Fin z ↪o Fin U.card),
        Finset.univ.image (U.orderEmbOfFin rfl ∘ iEmb) = U \ U' ∧
        Finset.univ.image (L.orderEmbOfFin hUL.card_eq.symm ∘ jEmb) = L \ L' ∧
        ∀ s : Fin z, jEmb s ≤ iEmb s ∧
          (((U.orderEmbOfFin rfl (iEmb s)).val : ℤ) -
            ((L.orderEmbOfFin hUL.card_eq.symm (jEmb s)).val : ℤ) ≤
              ((iEmb s).val : ℤ) - ((jEmb s).val : ℤ)) := by
  let u := U.orderEmbOfFin rfl; let l := L.orderEmbOfFin hUL.card_eq.symm
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hz, hpair⟩
    obtain ⟨iEmb, hi_img, hi_eq⟩ := exists_sdiff_index_orderEmb (S' := U') rfl rfl
    obtain ⟨jEmb, hj_img, hj_eq⟩ := exists_sdiff_index_orderEmb (S' := L') hUL.card_eq.symm hz.symm
    refine ⟨(U \ U').card, iEmb, jEmb, hi_img, hj_img, fun s ↦ ?_⟩
    have hs := hpair s; rw [hi_eq, hj_eq] at hs; simp only [Function.comp_apply] at hs
    rw [card_filter_lt_orderEmbOfFin rfl (iEmb s),
      card_filter_lt_orderEmbOfFin hUL.card_eq.symm (jEmb s)] at hs
    exact ⟨Fin.le_def.mpr hs.1, hs.2⟩
  · rintro ⟨z, iEmb, jEmb, hi_img, hj_img, hpair⟩
    have hUz : (U \ U').card = z := by
      rw [← hi_img, Finset.card_image_of_injective _ (u.injective.comp iEmb.injective)]; simp
    have hLz : (L \ L').card = z := by
      rw [← hj_img, Finset.card_image_of_injective _ (l.injective.comp jEmb.injective)]; simp
    have hz : (U \ U').card = (L \ L').card := hUz.trans hLz.symm
    have hi_eq := (Finset.orderEmbOfFin_unique hUz
      (fun s ↦ hi_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
      (u.strictMono.comp iEmb.strictMono)).symm
    have hj_eq := (Finset.orderEmbOfFin_unique hLz
      (fun s ↦ hj_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
      (l.strictMono.comp jEmb.strictMono)).symm
    refine ⟨hz, fun s ↦ ?_⟩; let s' : Fin z := s.cast hUz
    rw [(orderEmbOfFin_congr rfl hUz rfl rfl).trans (congr_fun hi_eq s'),
      (orderEmbOfFin_congr hz.symm hLz rfl rfl).trans (congr_fun hj_eq s')]
    dsimp only [u, l, Function.comp_apply]
    rw [card_filter_lt_orderEmbOfFin rfl (iEmb s'),
      card_filter_lt_orderEmbOfFin hUL.card_eq.symm (jEmb s')]
    exact ⟨Fin.le_def.mp (hpair s').1, (hpair s').2⟩

private lemma card_erase_orderEmbOfFin {α : Type*} [LinearOrder α] {S : Finset α} {m : ℕ}
    (hS : S.card = m + 1) (a : Fin (m + 1)) : (S.erase (S.orderEmbOfFin hS a)).card = m := by
  rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S hS a), hS]; rfl

private lemma orderEmbOfFin_erase_apply {α : Type*} [LinearOrder α] {S : Finset α} {m : ℕ}
    (hS : S.card = m + 1) (a : Fin (m + 1)) (r : Fin m) :
    (S.erase (S.orderEmbOfFin hS a)).orderEmbOfFin (card_erase_orderEmbOfFin hS a) r =
      S.orderEmbOfFin hS (a.succAbove r) :=
  congr_fun (Finset.orderEmbOfFin_unique (card_erase_orderEmbOfFin hS a)
    (fun r ↦ Finset.mem_erase.mpr ⟨(S.orderEmbOfFin hS).injective.ne (Fin.succAbove_ne a r),
      Finset.orderEmbOfFin_mem S hS _⟩)
    ((S.orderEmbOfFin hS).strictMono.comp (Fin.succAboveOrderEmb a).strictMono)).symm r

private lemma succAbove_le_succAbove_of_le {m : ℕ} {j₀ i₀ : Fin (m + 1)} (hji : j₀ ≤ i₀)
    (r : Fin m) : i₀.succAbove r ≤ j₀.succAbove r := by
  rw [Fin.le_def]; simp only [Fin.succAbove]; split_ifs with h1 h2 h2 <;>
    [exact le_rfl; exact Nat.le_succ _; exact (h1 (lt_of_lt_of_le h2 hji)).elim; exact le_rfl]

private lemma erase_galeLe_erase_of_le {m : ℕ} (hUL : U.GaleLe L) (hU : U.card = m + 1)
    (hL : L.card = m + 1) {j₀ i₀ : Fin (m + 1)} (hji : j₀ ≤ i₀) :
    (U.erase (U.orderEmbOfFin hU i₀)).GaleLe (L.erase (L.orderEmbOfFin hL j₀)) := by
  refine (Finset.galeLe_iff_orderEmbOfFin (card_erase_orderEmbOfFin hU i₀)
    (card_erase_orderEmbOfFin hL j₀)).mpr fun r ↦ ?_
  rw [orderEmbOfFin_erase_apply hU i₀ r, orderEmbOfFin_erase_apply hL j₀ r]
  exact ((U.orderEmbOfFin hU).monotone (succAbove_le_succAbove_of_le hji r)).trans
    ((Finset.galeLe_iff_orderEmbOfFin hU hL).mp hUL (j₀.succAbove r))

private noncomputable def isoToOptionSomeOfIndep {Q : Matroid (Fin n)}
    {P : Matroid (Option (Fin n))} (hQE : Q.E = Set.univ) (hPE : P.E = Set.univ \ {none})
    (hindep : ∀ J : Set (Fin n), Q.Indep J ↔ P.Indep (Option.some '' J)) : Q.Iso P :=
  let f : Q.E ≃ P.E :=
    { toFun := fun x ↦ ⟨some x.1, by rw [hPE]; simp⟩
      invFun := fun ⟨y, hy⟩ ↦
        ⟨y.get (Option.isSome_iff_ne_none.mpr (by rw [hPE] at hy; exact hy.2)),
          by rw [hQE]; exact mem_univ _⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Option.some_get _) }
  Iso.ofForallIndep f fun I ↦ by
    have himg : ((↑) '' (f '' I) : Set (Option (Fin n))) = Option.some '' ((↑) '' I) := by
      ext; constructor <;> rintro ⟨_, ⟨w, hwI, rfl⟩, rfl⟩
      · exact ⟨w.1, ⟨w, hwI, rfl⟩, rfl⟩
      · exact ⟨f w, ⟨w, hwI, rfl⟩, rfl⟩
    rw [himg]; exact hindep _

private lemma latticePathMatroid_isQuotient_erase {m : ℕ} (hUL : U.GaleLe L)
    (hU : U.card = m + 1) (hL : L.card = m + 1) {j₀ i₀ : Fin (m + 1)} (hji : j₀ ≤ i₀)
    (hdiff : ((U.orderEmbOfFin hU i₀).val : ℤ) - ((L.orderEmbOfFin hL j₀).val : ℤ) ≤
      (i₀.val : ℤ) - (j₀.val : ℤ)) :
    (latticePathMatroid (erase_galeLe_erase_of_le hUL hU hL hji)).IsQuotient
      (latticePathMatroid hUL) := by
  let u := U.orderEmbOfFin hU; let l := L.orderEmbOfFin hL
  let hU₁L₁ := erase_galeLe_erase_of_le hUL hU hL hji
  let Atilde : Fin (m + 1) → Set (Option (Fin n)) := fun r ↦
    (Option.some '' Set.Icc (u r) (l r)) ∪ (if j₀ ≤ r ∧ r ≤ i₀ then {none} else ∅)
  let M' : Matroid (Option (Fin n)) := transversalMatroid Set.univ Atilde
  have hsome_mem : ∀ (r : Fin (m + 1)) (x : Fin n),
      some x ∈ Atilde r ↔ x ∈ lpmIntervals hUL (r.cast hU.symm) := fun r x ↦ by
    have hnot : some x ∉ (if j₀ ≤ r ∧ r ≤ i₀ then ({none} : Set (Option (Fin n))) else ∅) := by
      split_ifs <;> simp
    simp only [Atilde, lpmIntervals, mem_union, or_iff_left hnot, mem_image, Option.some.injEq,
      exists_eq_right, mem_Icc]
    rw [orderEmbOfFin_congr hU rfl rfl (i₂ := r.cast hU.symm) rfl,
      orderEmbOfFin_congr hL hUL.card_eq.symm rfl (i₂ := r.cast hU.symm) rfl]
  have hsome_pt : ∀ I : Set (Fin n), IsPartialTransversal Atilde (Option.some '' I) ↔
      IsPartialTransversal (lpmIntervals hUL) I := fun I ↦ by
    let eI : I ≃ ↑(Option.some '' I) := Equiv.Set.image Option.some I (Option.some_injective _)
    refine ⟨fun ⟨g, hg_inj, hg_mem⟩ ↦ ⟨fun x ↦ (g (eI x)).cast hU.symm,
      fun x y hxy ↦ eI.injective (hg_inj (Fin.cast_injective hU.symm hxy)),
      fun x ↦ (hsome_mem _ x.1).mp (hg_mem (eI x))⟩,
      fun ⟨g, hg_inj, hg_mem⟩ ↦ ⟨fun y ↦ (g (eI.symm y)).cast hU,
        fun y₁ y₂ hy ↦ eI.symm.injective (hg_inj (Fin.cast_injective hU hy)), ?_⟩⟩
    rintro ⟨_ | x, hy⟩
    · simp at hy
    · have hx : x ∈ I := by simpa using hy
      have heq : (⟨Option.some x, hy⟩ : ↑(Option.some '' I)) = eI ⟨x, hx⟩ := Subtype.ext rfl
      rw [heq]; dsimp only; rw [eI.symm_apply_apply]
      exact (hsome_mem _ x).mpr (by simpa using hg_mem ⟨x, hx⟩)
  have hM'_rank : M'.rank = m + 1 := by
    refine le_antisymm (by simpa [M'] using transversalMatroid_rank_le Set.univ Atilde) ?_
    have hUi := (latticePathMatroid_isBase_left hUL).indep
    rw [latticePathMatroid_def, transversalMatroid_indep_iff] at hUi
    have hle := (transversalMatroid_indep_iff.mpr
      ⟨subset_univ _, (hsome_pt _).mpr hUi.2⟩ : M'.Indep _).encard_le_eRank
    rw [← M'.cast_rank_eq, (Option.some_injective _).encard_image, encard_coe_eq_coe_finsetCard,
      hU] at hle; exact Nat.cast_le.mp hle
  have hdel_indep : ∀ I : Set (Fin n),
      (latticePathMatroid hUL).Indep I ↔ (M' ＼ {none}).Indep (Option.some '' I) := fun I ↦ by
    rw [delete_indep_iff, latticePathMatroid_def, transversalMatroid_indep_iff,
      transversalMatroid_indep_iff, hsome_pt]
    exact ⟨fun h ↦ ⟨⟨subset_univ _, h.2⟩, disjoint_singleton_right.mpr (by simp)⟩,
      fun h ↦ ⟨subset_univ _, h.1.2⟩⟩
  have hnone_indep : M'.Indep {none} := transversalMatroid_indep_iff.mpr
    ⟨subset_univ _, isPartialTransversal_singleton_iff.mpr ⟨i₀, Or.inr (by simp [hji])⟩⟩
  have hcon_base : ∀ B : Finset (Fin n),
      (M' ／ {none}).IsBase (Option.some '' (B : Set (Fin n))) ↔
        (latticePathMatroid hU₁L₁).IsBase (B : Set (Fin n)) := fun B ↦ by
    rw [hnone_indep.contract_isBase_iff, union_singleton,
      and_iff_left (disjoint_singleton_right.mpr (by simp)), latticePathMatroid_isBase_coe_iff]
    have henc : (insert none (Option.some '' (B : Set (Fin n)))).encard = (B.card + 1 : ℕ) := by
      rw [encard_insert_of_notMem (by simp), (Option.some_injective _).encard_image,
        encard_coe_eq_coe_finsetCard]; rfl
    have hM'base : M'.IsBase (insert none (Option.some '' (B : Set (Fin n)))) ↔
        B.card = m ∧ IsPartialTransversal Atilde (insert none (Option.some '' (B : Set (Fin n)))) :=
      ⟨fun hB ↦ by
        have hnc := hB.encard_eq_eRank
        rw [henc, ← M'.cast_rank_eq, hM'_rank, Nat.cast_inj] at hnc
        exact ⟨by omega, (transversalMatroid_indep_iff.mp hB.indep).2⟩,
       fun ⟨hBc, hpt⟩ ↦ (transversalMatroid_indep_iff.mpr ⟨subset_univ _, hpt⟩).isBase_of_eRk_ge
        (Set.toFinite _) (by
          rw [(transversalMatroid_indep_iff.mpr ⟨subset_univ _, hpt⟩).eRk_eq_encard,
            henc, hBc, ← M'.cast_rank_eq, hM'_rank])⟩
    have hex_iff : (B.card = m ∧
        IsPartialTransversal Atilde (insert none (Option.some '' (B : Set (Fin n))))) ↔
        ∃ rstar : Fin (m + 1), j₀ ≤ rstar ∧ rstar ≤ i₀ ∧
          (U.erase (u rstar)).GaleLe B ∧ B.GaleLe (L.erase (l rstar)) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨hBcard, g, hg_inj, hg_mem⟩
        let ynone : ↑(insert none (Option.some '' (B : Set (Fin n)))) := ⟨none, mem_insert _ _⟩
        let rstar := g ynone; have hrstar_mem := hg_mem ynone
        have hrstar_bds : j₀ ≤ rstar ∧ rstar ≤ i₀ := by
          by_contra hc; simp [Atilde, ynone, rstar, hc] at hrstar_mem
        let ysome : ↑(B : Set (Fin n)) → ↑(insert none (Option.some '' (B : Set (Fin n)))) :=
          fun x ↦ ⟨some x.1, mem_insert_of_mem _ (mem_image_of_mem _ x.2)⟩
        have hhr := erase_galeLe_erase_of_le hUL hU hL (le_refl rstar)
        have hUr_c := card_erase_orderEmbOfFin hU rstar
        have hex : ∀ x : ↑(B : Set (Fin n)), ∃ idx : Fin m, rstar.succAbove idx = g (ysome x) :=
          fun x ↦ Fin.exists_succAbove_eq
            fun h ↦ Option.some_ne_none x.1 (Subtype.mk.inj (hg_inj h))
        have hind : (latticePathMatroid hhr).Indep (B : Set (Fin n)) := by
          refine transversalMatroid_indep_iff.mpr ⟨subset_univ _, fun x ↦ (hex x).choose.cast
            hUr_c.symm, fun x₁ x₂ h12 ↦ Subtype.ext (Option.some.inj (Subtype.mk.inj (hg_inj (by
              rw [← (hex x₁).choose_spec, ← (hex x₂).choose_spec,
                Fin.cast_injective hUr_c.symm h12])))), fun x ↦ ?_⟩
          rw [mem_lpmIntervals_iff, orderEmbOfFin_congr rfl hUr_c rfl (i₂ := (hex x).choose) rfl,
            orderEmbOfFin_congr hhr.card_eq.symm (card_erase_orderEmbOfFin hL rstar) rfl
              (i₂ := (hex x).choose) rfl,
            orderEmbOfFin_erase_apply hU rstar, orderEmbOfFin_erase_apply hL rstar,
            (hex x).choose_spec]
          have hn : some x.1 ∉ (if j₀ ≤ g (ysome x) ∧ g (ysome x) ≤ i₀
              then ({none} : Set (Option (Fin n))) else ∅) := by split_ifs <;> simp
          simpa [Atilde, ysome, or_iff_left hn] using hg_mem (ysome x)
        exact ⟨rstar, hrstar_bds.1, hrstar_bds.2, (latticePathMatroid_isBase_coe_iff hhr).mp
          (hind.isBase_of_eRk_ge B.finite_toSet (by rw [hind.eRk_eq_encard,
            latticePathMatroid_eRank, encard_coe_eq_coe_finsetCard, hBcard, hUr_c]))⟩
      · rintro ⟨rstar, hjr, hri, hUrB, hBLr⟩
        have hBcard : B.card = m := hUrB.card_eq.symm.trans (card_erase_orderEmbOfFin hU rstar)
        let eB : Fin m ≃o ↥B := B.orderIsoOfFin hBcard
        let g : ↑(insert none (Option.some '' (B : Set (Fin n)))) → Fin (m + 1) :=
          fun ⟨z, hz⟩ ↦ match z, hz with
          | none, _ => rstar
          | some x, hz => rstar.succAbove (eB.symm ⟨x, by simpa using hz⟩)
        refine ⟨hBcard, g, ?_, ?_⟩
        · rintro ⟨_ | x₁, h₁⟩ ⟨_ | x₂, h₂⟩ hy <;> [rfl;
            exact (Fin.succAbove_ne rstar _ hy.symm).elim;
            exact (Fin.succAbove_ne rstar _ hy).elim;
            exact Subtype.ext (congr_arg Option.some
              (Subtype.mk.inj (eB.symm.injective ((Fin.succAboveOrderEmb rstar).injective hy))))]
        · rintro ⟨_ | x, hy⟩
          · exact Or.inr (by simp [g, hjr, hri])
          · have hxB : x ∈ B := by simpa using hy
            let idx := eB.symm ⟨x, hxB⟩
            have hx : B.orderEmbOfFin hBcard idx = x :=
              congr_arg Subtype.val (eB.apply_symm_apply ⟨x, hxB⟩)
            have hgval : g ⟨Option.some x, hy⟩ = rstar.succAbove idx := rfl
            refine Or.inl ⟨x, ⟨?_, ?_⟩, rfl⟩ <;> rw [hgval, ← hx]
            · have hu := (Finset.galeLe_iff_orderEmbOfFin (card_erase_orderEmbOfFin hU rstar)
                hBcard).mp hUrB idx
              rwa [orderEmbOfFin_erase_apply hU rstar idx] at hu
            · have hl := (Finset.galeLe_iff_orderEmbOfFin hBcard
                (card_erase_orderEmbOfFin hL rstar)).mp hBLr idx
              rwa [orderEmbOfFin_erase_apply hL rstar idx] at hl
    rw [hM'base, hex_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨rstar, hjr, hri, hUrB, hBLr⟩
      refine ⟨((Finset.galeLe_iff_orderEmbOfFin (card_erase_orderEmbOfFin hU i₀)
        (card_erase_orderEmbOfFin hU rstar)).mpr fun r ↦ ?_).trans hUrB,
        hBLr.trans ((Finset.galeLe_iff_orderEmbOfFin (card_erase_orderEmbOfFin hL rstar)
          (card_erase_orderEmbOfFin hL j₀)).mpr fun r ↦ ?_)⟩
      · rw [orderEmbOfFin_erase_apply hU i₀ r, orderEmbOfFin_erase_apply hU rstar r]
        exact u.monotone (succAbove_le_succAbove_of_le hri r)
      · rw [orderEmbOfFin_erase_apply hL rstar r, orderEmbOfFin_erase_apply hL j₀ r]
        exact l.monotone (succAbove_le_succAbove_of_le hjr r)
    · rintro ⟨hUiB, hBLj⟩
      have hBcard : B.card = m := hUiB.card_eq.symm.trans (card_erase_orderEmbOfFin hU i₀)
      let b := B.orderEmbOfFin hBcard
      have hu_b : ∀ r : Fin m, u (i₀.succAbove r) ≤ b r := fun r ↦ by
        have h := (Finset.galeLe_iff_orderEmbOfFin (card_erase_orderEmbOfFin hU i₀)
          hBcard).mp hUiB r
        rwa [orderEmbOfFin_erase_apply hU i₀ r] at h
      have hb_l : ∀ r : Fin m, b r ≤ l (j₀.succAbove r) := fun r ↦ by
        have h := (Finset.galeLe_iff_orderEmbOfFin hBcard
          (card_erase_orderEmbOfFin hL j₀)).mp hBLj r
        rwa [orderEmbOfFin_erase_apply hL j₀ r] at h
      let Shigh := Finset.univ.filter fun r : Fin m ↦
        j₀.val ≤ r.val ∧ r.val < i₀.val ∧ l r.castSucc < b r
      have hBL_of : ∀ rs : Fin (m + 1), j₀ ≤ rs → rs ≤ i₀ →
          (∀ r : Fin m, r.val < rs.val → r ∉ Shigh) → B.GaleLe (L.erase (l rs)) :=
        fun rs hjrs hrsi hnotS ↦ (Finset.galeLe_iff_orderEmbOfFin hBcard
          (card_erase_orderEmbOfFin hL rs)).mpr fun r ↦ by
          rw [orderEmbOfFin_erase_apply hL rs r]; by_cases hrrs : r.val < rs.val
          · rw [Fin.succAbove_of_castSucc_lt rs r (Fin.lt_def.mpr hrrs)]
            by_cases hrj₀ : r.val < j₀.val
            · simpa [Fin.succAbove_of_castSucc_lt j₀ r (Fin.lt_def.mpr hrj₀)] using hb_l r
            · by_contra hgt; push Not at hgt; exact hnotS r hrrs (Finset.mem_filter.mpr
                ⟨Finset.mem_univ r, Nat.not_lt.mp hrj₀, lt_of_lt_of_le hrrs hrsi, hgt⟩)
          · rw [Fin.succAbove_of_le_castSucc rs r (Fin.le_def.mpr (Nat.not_lt.mp hrrs))]
            simpa [Fin.succAbove_of_le_castSucc j₀ r
              (hjrs.trans (Fin.le_def.mpr (Nat.not_lt.mp hrrs)))] using hb_l r
      by_cases hS : Shigh.Nonempty
      · set r₀ : Fin m := Shigh.min' hS; set rstar : Fin (m + 1) := r₀.castSucc
        have hr₀ := (Finset.mem_filter.mp (Shigh.min'_mem hS)).2
        refine ⟨rstar, Fin.le_def.mpr hr₀.1, Fin.le_def.mpr hr₀.2.1.le,
          (Finset.galeLe_iff_orderEmbOfFin (card_erase_orderEmbOfFin hU rstar) hBcard).mpr
            fun r ↦ ?_,
          hBL_of rstar (Fin.le_def.mpr hr₀.1) (Fin.le_def.mpr hr₀.2.1.le) fun r hr hm ↦
            not_lt_of_ge (Fin.le_def.mp (Shigh.min'_le r hm)) hr⟩
        rw [orderEmbOfFin_erase_apply hU rstar r]; by_cases hrr₀ : r.val < r₀.val
        · rw [Fin.succAbove_of_castSucc_lt rstar r (Fin.lt_def.mpr hrr₀)]
          simpa [Fin.succAbove_of_castSucc_lt i₀ r (Fin.lt_def.mpr (hrr₀.trans hr₀.2.1))] using
            hu_b r
        · rw [Fin.succAbove_of_le_castSucc rstar r (Fin.le_def.mpr (Nat.not_lt.mp hrr₀))]
          by_cases hri₀ : i₀.val ≤ r.val
          · simpa [Fin.succAbove_of_le_castSucc i₀ r (Fin.le_def.mpr hri₀)] using hu_b r
          · have hb_s := orderEmb_val_add_sub_le b (Fin.le_def.mpr (Nat.not_lt.mp hrr₀))
            have hu_s := orderEmb_val_add_sub_le u (r := r.succ) (s := i₀)
              (Fin.le_def.mpr (Nat.succ_le_of_lt (Nat.not_le.mp hri₀)))
            have hl_s := orderEmb_val_add_sub_le l (r := j₀) (s := rstar) (Fin.le_def.mpr hr₀.1)
            have hlt : (l rstar).val < (b r₀).val := Fin.lt_def.mp hr₀.2.2
            rw [show (r.succ).val = r.val + 1 from rfl] at hu_s
            rw [show rstar.val = r₀.val from rfl] at hl_s
            dsimp only [u, l, b] at hb_s hu_s hl_s hlt hdiff ⊢; exact Fin.le_def.mpr (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        exact ⟨i₀, hji, le_rfl, hUiB, hBL_of i₀ hji le_rfl fun r _ hm ↦ by simp [hS] at hm⟩
  have hcon_indep : ∀ J : Set (Fin n),
      (latticePathMatroid hU₁L₁).Indep J ↔ (M' ／ {none}).Indep (Option.some '' J) := fun J ↦ by
    refine ⟨fun hJ ↦ ?_, fun hPJ ↦ ?_⟩
    · obtain ⟨B, hB, hJB⟩ := hJ.exists_isBase_superset; rw [← B.toFinite.coe_toFinset] at hB hJB
      exact ((hcon_base _).mpr hB).indep.subset (image_mono hJB)
    · obtain ⟨B', hB', hJB'⟩ := hPJ.exists_isBase_superset
      let Bf : Finset (Fin n) := (Option.some ⁻¹' B').toFinite.toFinset
      have hnone : none ∉ B' := fun h ↦ (hB'.subset_ground h).2 rfl
      have hB'eq : B' = Option.some '' (Bf : Set (Fin n)) := by
        ext (_ | x) <;> [simp [Bf, hnone]; simp [Bf]]
      rw [hB'eq] at hB' hJB'; exact ((hcon_base Bf).mp hB').indep.subset
        ((image_subset_image_iff (Option.some_injective _)).mp hJB')
  exact (Iso.isQuotient_iff
    ((latticePathMatroid_ground hU₁L₁).trans (latticePathMatroid_ground hUL).symm)
    (isoToOptionSomeOfIndep (latticePathMatroid_ground hU₁L₁) (M'.contract_ground {none})
      hcon_indep)
    (isoToOptionSomeOfIndep (latticePathMatroid_ground hUL) (M'.delete_ground {none}) hdel_indep)
    (fun _ _ _ ↦ rfl)).mpr (M'.contract_isQuotient_delete {none})

private lemma orderEmbOfFin_erase_last {S T : Finset (Fin n)} {m k₁ k₂ : ℕ}
    (hT : T.card = m + 1) (hT1 : T.card = k₁) (hS : S.card = k₂)
    (hST : S = T.erase (T.orderEmbOfFin hT1 ⟨m, by omega⟩))
    {s : Fin k₂} {s' : Fin k₁} (hs_lt : s.val < m) (hval : s.val = s'.val) :
    S.orderEmbOfFin hS s = T.orderEmbOfFin hT1 s' := by
  let lastT : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hlast_eq : T.orderEmbOfFin hT1 ⟨m, by omega⟩ = T.orderEmbOfFin hT lastT :=
    orderEmbOfFin_congr hT1 hT rfl rfl
  rw [orderEmbOfFin_congr hS (card_erase_orderEmbOfFin hT lastT) (hST.trans (by rw [hlast_eq]))
    (i₂ := ⟨s.val, hs_lt⟩) rfl, orderEmbOfFin_erase_apply hT lastT ⟨s.val, hs_lt⟩,
    Fin.succAbove_of_castSucc_lt lastT ⟨s.val, hs_lt⟩ (Fin.mk_lt_mk.mpr hs_lt)]
  exact orderEmbOfFin_congr hT hT1 rfl hval

private lemma isQuotient_of_lpmGreedyPairing :
    ∀ (z : ℕ) {U' L' U L : Finset (Fin n)} (hU'L' : U'.GaleLe L') (hUL : U.GaleLe L),
      (U \ U').card = z → LpmGreedyPairing U' L' U L →
        (latticePathMatroid hU'L').IsQuotient (latticePathMatroid hUL)
  | 0, U', L', U, L, hU'L', hUL, hz0, ⟨hU'U, hL'L, hz, _⟩ => by
    have hUU' := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hz0)) hU'U
    have hLL' := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (hz.symm.trans hz0))) hL'L
    subst hUU' hLL'; rw [(latticePathMatroid_eq_iff hU'L' hUL).mpr ⟨rfl, rfl⟩]
    exact IsQuotient.refl _
  | m + 1, U', L', U, L, hU'L', hUL, hzm, ⟨hU'U, hL'L, hz, hpair⟩ => by
    let last : Fin (U \ U').card := ⟨m, by omega⟩
    let um := (U \ U').orderEmbOfFin rfl last; let lm := (L \ L').orderEmbOfFin hz.symm last
    have hum_mem := Finset.orderEmbOfFin_mem (U \ U') rfl last
    have hlm_mem := Finset.orderEmbOfFin_mem (L \ L') hz.symm last
    have hU_card : U.card = (U.card - 1) + 1 :=
      (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨um, (Finset.mem_sdiff.mp hum_mem).1⟩)).symm
    have hL_card : L.card = (U.card - 1) + 1 := hUL.card_eq.symm.trans hU_card
    obtain ⟨i₀, hi₀_eq⟩ := mem_exists_orderEmbOfFin hU_card (Finset.mem_sdiff.mp hum_mem).1
    obtain ⟨j₀, hj₀_eq⟩ := mem_exists_orderEmbOfFin hL_card (Finset.mem_sdiff.mp hlm_mem).1
    have hlast := hpair last
    have hum_eq : (U \ U').orderEmbOfFin rfl last = U.orderEmbOfFin hU_card i₀ := hi₀_eq.symm
    have hlm_eq : (L \ L').orderEmbOfFin hz.symm last = L.orderEmbOfFin hL_card j₀ := hj₀_eq.symm
    rw [hum_eq, card_filter_lt_orderEmbOfFin hU_card i₀,
      hlm_eq, card_filter_lt_orderEmbOfFin hL_card j₀] at hlast
    have hji : j₀ ≤ i₀ := Fin.le_def.mpr hlast.1
    have hQ_step := latticePathMatroid_isQuotient_erase hUL hU_card hL_card hji hlast.2
    let U₁ := U.erase (U.orderEmbOfFin hU_card i₀); let L₁ := L.erase (L.orderEmbOfFin hL_card j₀)
    have hU₁_sdiff : U₁ \ U' = (U \ U').erase um := by
      dsimp [U₁]; rw [hi₀_eq]; ext; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hL₁_sdiff : L₁ \ L' = (L \ L').erase lm := by
      dsimp [L₁]; rw [hj₀_eq]; ext; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hU₁_card : (U₁ \ U').card = m := by
      rw [hU₁_sdiff, Finset.card_erase_of_mem hum_mem, hzm]; rfl
    have hz₁ : (U₁ \ U').card = (L₁ \ L').card := hU₁_card.trans
      (by rw [hL₁_sdiff, Finset.card_erase_of_mem hlm_mem, ← hz, hzm]; rfl)
    have hfilt_erase : ∀ (S : Finset (Fin n)) (a b : Fin n), a < b →
        (S.erase b).filter (· < a) = S.filter (· < a) := fun S a b hab ↦ by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨(h.2.trans hab).ne, h.1⟩, h.2⟩⟩
    have hgp₁ : LpmGreedyPairing U' L' U₁ L₁ := by
      refine ⟨Finset.subset_erase.mpr ⟨hU'U, hi₀_eq ▸ (Finset.mem_sdiff.mp hum_mem).2⟩,
        Finset.subset_erase.mpr ⟨hL'L, hj₀_eq ▸ (Finset.mem_sdiff.mp hlm_mem).2⟩, hz₁, fun s ↦ ?_⟩
      have hs_lt : s.val < m := hU₁_card ▸ s.isLt
      let s' : Fin (U \ U').card := ⟨s.val, lt_trans hs_lt (by omega)⟩
      have hs'_lt : s' < last := Fin.mk_lt_mk.mpr hs_lt
      rw [orderEmbOfFin_erase_last hzm rfl rfl hU₁_sdiff hs_lt (s' := s') rfl,
        orderEmbOfFin_erase_last (hz.symm.trans hzm) hz.symm hz₁.symm hL₁_sdiff hs_lt
          (s' := s') rfl,
        show U₁ = U.erase um by dsimp [U₁]; rw [hi₀_eq],
        show L₁ = L.erase lm by dsimp [L₁]; rw [hj₀_eq],
        hfilt_erase U _ um (((U \ U').orderEmbOfFin rfl).strictMono hs'_lt),
        hfilt_erase L _ lm (((L \ L').orderEmbOfFin hz.symm).strictMono hs'_lt)]
      exact hpair s'
    exact (isQuotient_of_lpmGreedyPairing m hU'L' _ hU₁_card hgp₁).trans hQ_step

private lemma jIdx_le_iIdx_of_isQuotient (hU'L' : U'.GaleLe L') (hUL : U.GaleLe L)
    (hQ : (latticePathMatroid hU'L').IsQuotient (latticePathMatroid hUL))
    (hU'U : U' ⊆ U) (hL'L : L' ⊆ L) (hz : (U \ U').card = (L \ L').card)
    (s : Fin (U \ U').card) :
    (L.filter (· < (L \ L').orderEmbOfFin hz.symm s)).card ≤
      (U.filter (· < (U \ U').orderEmbOfFin rfl s)).card := by
  let iIdx : Fin (U \ U').card → ℕ := fun t ↦ (U.filter (· < (U \ U').orderEmbOfFin rfl t)).card
  let jIdx : Fin (U \ U').card → ℕ := fun t ↦ (L.filter (· < (L \ L').orderEmbOfFin hz.symm t)).card
  have hjIdx_mono : Monotone jIdx := fun _ _ hab ↦ Finset.card_le_card fun _ hy ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
      (Finset.mem_filter.mp hy).2.trans_le (((L \ L').orderEmbOfFin hz.symm).monotone hab)⟩
  change jIdx s ≤ iIdx s; by_contra hnot
  let Bad : Finset (Fin (U \ U').card) := Finset.univ.filter fun t ↦ iIdx t < jIdx t
  have hBad : Bad.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, Nat.not_le.mp hnot⟩⟩
  let s₀ := Bad.min' hBad
  have hs₀_lt : iIdx s₀ < jIdx s₀ := (Finset.mem_filter.mp (Bad.min'_mem hBad)).2
  let us₀ := (U \ U').orderEmbOfFin rfl s₀
  obtain ⟨r₀, hr₀_eq⟩ := mem_exists_orderEmbOfFin rfl
    (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (U \ U') rfl s₀)).1
  have hr₀_val : r₀.val = iIdx s₀ := by
    dsimp [iIdx, us₀]; rw [← hr₀_eq, card_filter_lt_orderEmbOfFin rfl r₀]
  let w : Fin n := U.orderEmbOfFin rfl r₀; let x : Fin n := L.orderEmbOfFin hUL.card_eq.symm r₀
  have hxL' : x ∈ L' := by
    by_contra hxnot
    obtain ⟨t, ht_eq⟩ := mem_exists_orderEmbOfFin hz.symm
      (Finset.mem_sdiff.mpr ⟨Finset.orderEmbOfFin_mem L hUL.card_eq.symm r₀, hxnot⟩)
    have hjt : jIdx t = iIdx s₀ := by
      dsimp [jIdx]; rw [ht_eq, card_filter_lt_orderEmbOfFin hUL.card_eq.symm r₀, hr₀_val]
    have ht_lt : t < s₀ := by by_contra hge; have := hjIdx_mono (Nat.not_lt.mp hge); omega
    have hmin_t : jIdx t ≤ iIdx t := by
      by_contra hlt; exact not_lt_of_ge (Bad.min'_le t (Finset.mem_filter.mpr
        ⟨Finset.mem_univ t, Nat.not_le.mp hlt⟩)) ht_lt
    obtain ⟨rt, hrt⟩ := mem_exists_orderEmbOfFin rfl
      (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (U \ U') rfl t)).1
    have hrt_val : rt.val = iIdx t := by
      dsimp [iIdx]; rw [← hrt, card_filter_lt_orderEmbOfFin rfl rt]
    have hlt_u : U.orderEmbOfFin rfl rt < U.orderEmbOfFin rfl r₀ := by
      rw [hrt, hr₀_eq]; exact ((U \ U').orderEmbOfFin rfl).strictMono ht_lt
    have := Fin.lt_def.mp ((U.orderEmbOfFin rfl).lt_iff_lt.mp hlt_u); omega
  have hs₀_le_i : s₀.val ≤ iIdx s₀ := by
    have hc := Finset.card_le_card
      (Finset.filter_subset_filter (· < us₀) (Finset.sdiff_subset : U \ U' ⊆ U))
    rwa [card_filter_lt_orderEmbOfFin rfl s₀] at hc
  have hU'_le_w : (U'.filter (· ≤ w)).card = iIdx s₀ - s₀.val := by
    have hsp := card_filter_add_sdiff hU'U (· ≤ w)
    have hdw : ((U \ U').filter (· ≤ w)).card = s₀.val + 1 := by
      rw [show w = us₀ from hr₀_eq, card_filter_le_orderEmbOfFin rfl s₀]
    rw [hdw, card_filter_le_orderEmbOfFin rfl r₀, hr₀_val] at hsp; omega
  have hL'_le_x : iIdx s₀ - s₀.val + 1 ≤ (L'.filter (· ≤ x)).card := by
    have hsp := card_filter_add_sdiff hL'L (· ≤ x)
    rw [card_filter_le_orderEmbOfFin hUL.card_eq.symm r₀, hr₀_val] at hsp
    have hdiff_x : ((L \ L').filter (· ≤ x)).card ≤ s₀.val := by
      rw [card_filter_orderEmb hz.symm]
      refine (Finset.card_le_card (t := Finset.univ.filter
        fun t : Fin (U \ U').card ↦ t.val < s₀.val) fun t ht ↦ ?_).trans_eq
        (by rw [Fin.card_filter_val_lt, Nat.min_eq_right s₀.isLt.le])
      have htx := (Finset.mem_filter.mp ht).2
      have hne : (L \ L').orderEmbOfFin hz.symm t ≠ x := fun heq ↦
        (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (L \ L') hz.symm t)).2 (heq ▸ hxL')
      have hc : jIdx t ≤ (L.filter (· < x)).card := Finset.card_le_card fun _ hy ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
          (Finset.mem_filter.mp hy).2.trans (lt_of_le_of_ne htx hne)⟩
      rw [card_filter_lt_orderEmbOfFin hUL.card_eq.symm r₀, hr₀_val] at hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
      by_contra hge; have := hjIdx_mono (Fin.le_def.mpr (Nat.not_lt.mp hge)); omega
    omega
  have hr'_lt : iIdx s₀ - s₀.val < U'.card := by
    have := Finset.card_filter_le L' (· ≤ x); have := hU'L'.card_eq; omega
  let r' : Fin U'.card := ⟨iIdx s₀ - s₀.val, hr'_lt⟩
  have hw_lt_u' : w < U'.orderEmbOfFin rfl r' := by
    by_contra hge; push Not at hge
    have hc : (U'.filter (· ≤ U'.orderEmbOfFin rfl r')).card ≤ (U'.filter (· ≤ w)).card :=
      Finset.card_le_card fun _ hy ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hge⟩
    rw [card_filter_le_orderEmbOfFin rfl r', hU'_le_w] at hc
    have : r'.val = iIdx s₀ - s₀.val := rfl; omega
  have hl'_le_x : L'.orderEmbOfFin hU'L'.card_eq.symm r' ≤ x := by
    by_contra hgt; push Not at hgt
    have hc : (L'.filter (· ≤ x)).card ≤
        (L'.filter (· < L'.orderEmbOfFin hU'L'.card_eq.symm r')).card :=
      Finset.card_le_card fun _ hy ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans_lt hgt⟩
    rw [card_filter_lt_orderEmbOfFin hU'L'.card_eq.symm r'] at hc
    have : r'.val = iIdx s₀ - s₀.val := rfl; omega
  have hw_lt_x : w < x := hw_lt_u'.trans_le ((hU'L'.orderEmbOfFin_le r').trans hl'_le_x)
  let X : Set (Fin n) := {y : Fin n | y ≤ w ∨ x < y}
  have hM_rk_X : (latticePathMatroid hUL).rk X = U.card := by
    refine le_antisymm
      (((latticePathMatroid hUL).rk_le_rank X).trans_eq (latticePathMatroid_rank hUL)) ?_
    let f : Fin U.card → Fin n := fun r ↦
      if r ≤ r₀ then U.orderEmbOfFin rfl r else L.orderEmbOfFin hUL.card_eq.symm r
    have hf_strict : StrictMono f := fun a b hab ↦ by
      dsimp only [f]; split_ifs with ha hb hb
      · exact (U.orderEmbOfFin rfl).strictMono hab
      · exact lt_of_le_of_lt ((U.orderEmbOfFin rfl).monotone ha)
          (hw_lt_x.trans ((L.orderEmbOfFin hUL.card_eq.symm).strictMono (not_le.mp hb)))
      · exact (ha (hab.le.trans hb)).elim
      · exact (L.orderEmbOfFin hUL.card_eq.symm).strictMono hab
    let BX : Finset (Fin n) := Finset.univ.image f
    have hBX_sub : (BX : Set (Fin n)) ⊆ X := fun y hy ↦ by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      dsimp only [f, X]; split_ifs with hr
      · exact Or.inl ((U.orderEmbOfFin rfl).monotone hr)
      · exact Or.inr ((L.orderEmbOfFin hUL.card_eq.symm).strictMono (not_le.mp hr))
    have hBX_indep : (latticePathMatroid hUL).Indep (BX : Set (Fin n)) := by
      rw [latticePathMatroid_def, transversalMatroid_indep_iff]
      have hpre : ∀ z : ↑(BX : Set (Fin n)), ∃ r : Fin U.card, f r = z.1 := fun z ↦ by
        obtain ⟨r, -, hr⟩ := Finset.mem_image.mp (Finset.mem_coe.mp z.2); exact ⟨r, hr⟩
      refine ⟨subset_univ _, fun z ↦ (hpre z).choose, fun z₁ z₂ h12 ↦ Subtype.ext (by
        dsimp only at h12; rw [← (hpre z₁).choose_spec, ← (hpre z₂).choose_spec, h12]), fun z ↦ ?_⟩
      rw [← (hpre z).choose_spec]; dsimp only [f, lpmIntervals, mem_Icc]
      split_ifs <;> [exact ⟨le_rfl, hUL.orderEmbOfFin_le _⟩;
        exact ⟨hUL.orderEmbOfFin_le _, le_rfl⟩]
    calc U.card = BX.card := by
          rw [Finset.card_image_of_injective _ hf_strict.injective, Finset.card_univ,
            Fintype.card_fin]
      _ = (latticePathMatroid hUL).rk (BX : Set (Fin n)) := by
          rw [hBX_indep.rk_eq_ncard, ncard_coe_finset]
      _ ≤ (latticePathMatroid hUL).rk X := (latticePathMatroid hUL).rk_mono hBX_sub
  have hM'_rk_X : (latticePathMatroid hU'L').rk X ≤ U'.card - 1 := by
    rw [latticePathMatroid_def]
    have hbnd := transversalMatroid_rk_le_ncard (Set.univ : Set (Fin n))
      (lpmIntervals hU'L') (Set.toFinite (X ∩ Set.univ)) ({r'} : Finset (Fin U'.card))
    have hemp : (⋃ i ∈ ({r'} : Finset (Fin U'.card)),
        lpmIntervals hU'L' i ∩ (X ∩ Set.univ)) = ∅ := by
      ext y; simp only [Finset.mem_singleton, iUnion_iUnion_eq_left, mem_inter_iff, mem_univ,
        and_true, mem_lpmIntervals_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hy1, hy2⟩ (hyw | hxy)
      · exact not_lt_of_ge (hy1.trans hyw) hw_lt_u'
      · exact not_lt_of_ge (hy2.trans hl'_le_x) hxy
    rwa [hemp, ncard_empty, zero_add, Fintype.card_fin, Finset.card_singleton] at hbnd
  have hadd := hQ.rk_add_le (subset_univ X)
  have hM'_u : (latticePathMatroid hU'L').rk Set.univ = U'.card := by
    rw [← latticePathMatroid_ground hU'L', rk_ground, latticePathMatroid_rank]
  have hM_u : (latticePathMatroid hUL).rk Set.univ = U.card := by
    rw [← latticePathMatroid_ground hUL, rk_ground, latticePathMatroid_rank]
  have : 0 < U'.card := Nat.zero_lt_of_lt hr'_lt; omega

private lemma lpmGreedyPairing_of_isQuotient (hU'L' : U'.GaleLe L') (hUL : U.GaleLe L)
    (hQ : (latticePathMatroid hU'L').IsQuotient (latticePathMatroid hUL)) :
    LpmGreedyPairing U' L' U L := by
  have hU'U : U' ⊆ U := by simpa only [galeMinBase_latticePathMatroid] using hQ.galeMinBase_subset
  have hL'L : L' ⊆ L := by simpa only [galeMaxBase_latticePathMatroid] using hQ.galeMaxBase_subset
  have hz : (U \ U').card = (L \ L').card := by
    have := Finset.card_sdiff_add_card_eq_card hU'U
    have := Finset.card_sdiff_add_card_eq_card hL'L
    have := hUL.card_eq; have := hU'L'.card_eq; omega
  refine ⟨hU'U, hL'L, hz, fun s ↦ ⟨jIdx_le_iIdx_of_isQuotient hU'L' hUL hQ hU'U hL'L hz s, ?_⟩⟩
  have hQ_dual : (latticePathMatroid (compl_galeLe_compl_iff.mpr hUL)).IsQuotient
      (latticePathMatroid (compl_galeLe_compl_iff.mpr hU'L')) := by
    rw [← latticePathMatroid_dual hUL, ← latticePathMatroid_dual hU'L']; exact hQ.dual
  have hsdiff_L : (Finset.univ \ L') \ (Finset.univ \ L) = L \ L' := by
    ext; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hsdiff_U : (Finset.univ \ U') \ (Finset.univ \ U) = U \ U' := by
    ext; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hztilde : ((Finset.univ \ L') \ (Finset.univ \ L)).card =
      ((Finset.univ \ U') \ (Finset.univ \ U)).card := by rw [hsdiff_L, hsdiff_U, hz]
  let stilde : Fin ((Finset.univ \ L') \ (Finset.univ \ L)).card :=
    s.cast (hz.trans (congr_arg Finset.card hsdiff_L.symm))
  have hdual_ineq := jIdx_le_iIdx_of_isQuotient
    (compl_galeLe_compl_iff.mpr hUL) (compl_galeLe_compl_iff.mpr hU'L') hQ_dual
    (Finset.sdiff_subset_sdiff Subset.rfl hL'L) (Finset.sdiff_subset_sdiff Subset.rfl hU'U)
    hztilde stilde
  rw [orderEmbOfFin_congr rfl hz.symm hsdiff_L rfl,
    orderEmbOfFin_congr hztilde.symm rfl hsdiff_U rfl] at hdual_ineq
  let us := (U \ U').orderEmbOfFin rfl s; let ls := (L \ L').orderEmbOfFin hz.symm s
  have hU_sp := card_filter_add_sdiff hU'U (· < us)
  have hL_sp := card_filter_add_sdiff hL'L (· < ls)
  rw [card_filter_lt_orderEmbOfFin rfl s] at hU_sp
  rw [card_filter_lt_orderEmbOfFin hz.symm s] at hL_sp
  have huniv_lt : ∀ a : Fin n, ((Finset.univ : Finset (Fin n)).filter (· < a)).card = a.val :=
    fun a ↦ by
      rw [show ((Finset.univ : Finset (Fin n)).filter (· < a)) =
          Finset.univ.filter (fun j : Fin n ↦ j.val < a.val) by
        ext; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def],
        Fin.card_filter_val_lt, Nat.min_eq_right a.isLt.le]
  have hU_c := (card_filter_add_sdiff (Finset.subset_univ U') (· < us)).trans (huniv_lt us)
  have hL_c := (card_filter_add_sdiff (Finset.subset_univ L') (· < ls)).trans (huniv_lt ls)
  change ((Finset.univ \ U').filter (· < us)).card ≤
    ((Finset.univ \ L').filter (· < ls)).card at hdual_ineq
  change (us.val : ℤ) - (ls.val : ℤ) ≤
    ((U.filter (· < us)).card : ℤ) - ((L.filter (· < ls)).card : ℤ); omega

/-- **Benedetti–Knauer Greedy-Pairing Quotient Theorem**: `latticePathMatroid hU'L'` is a matroid
quotient of `latticePathMatroid hUL` if and only if `LpmGreedyPairing U' L' U L` holds. -/
theorem latticePathMatroid_isQuotient_iff (hU'L' : U'.GaleLe L') (hUL : U.GaleLe L) :
    (latticePathMatroid hU'L').IsQuotient (latticePathMatroid hUL) ↔
      LpmGreedyPairing U' L' U L :=
  ⟨lpmGreedyPairing_of_isQuotient hU'L' hUL,
    fun h ↦ isQuotient_of_lpmGreedyPairing (U \ U').card hU'L' hUL rfl h⟩

/-- Index-embedding reformulation of `Matroid.latticePathMatroid_isQuotient_iff`. -/
theorem latticePathMatroid_isQuotient_iff_exists_orderEmb
    (hU'L' : U'.GaleLe L') (hUL : U.GaleLe L) :
    (latticePathMatroid hU'L').IsQuotient (latticePathMatroid hUL) ↔ U' ⊆ U ∧ L' ⊆ L ∧
      ∃ (z : ℕ) (iEmb jEmb : Fin z ↪o Fin U.card),
        Finset.univ.image (U.orderEmbOfFin rfl ∘ iEmb) = U \ U' ∧
        Finset.univ.image (L.orderEmbOfFin hUL.card_eq.symm ∘ jEmb) = L \ L' ∧
        ∀ s : Fin z, jEmb s ≤ iEmb s ∧
          (((U.orderEmbOfFin rfl (iEmb s)).val : ℤ) -
            ((L.orderEmbOfFin hUL.card_eq.symm (jEmb s)).val : ℤ) ≤
              ((iEmb s).val : ℤ) - ((jEmb s).val : ℤ)) :=
  (latticePathMatroid_isQuotient_iff hU'L' hUL).trans (lpmGreedyPairing_iff_exists_orderEmb hUL)

end GreedyPairing

/-! ### 3. Concrete Quotient and Sharpness Witnesses -/

section Witnesses

private lemma lpmGreedyPairing_of_sdiff_singleton {n : ℕ} {U' L' U L : Finset (Fin n)}
    {a b : Fin n} (hU : U \ U' = {a}) (hL : L \ L' = {b}) :
    LpmGreedyPairing U' L' U L ↔ U' ⊆ U ∧ L' ⊆ L ∧
      (L.filter (· < b)).card ≤ (U.filter (· < a)).card ∧
      (a.val : ℤ) - (b.val : ℤ) ≤
        ((U.filter (· < a)).card : ℤ) - ((L.filter (· < b)).card : ℤ) := by
  have hz : (U \ U').card = (L \ L').card := by rw [hU, hL]; rfl
  have hc1 : (U \ U').card = 1 := by rw [hU]; rfl
  have ha : ∀ s : Fin (U \ U').card, (U \ U').orderEmbOfFin rfl s = a := fun s ↦
    Finset.mem_singleton.mp (hU ▸ Finset.orderEmbOfFin_mem (U \ U') rfl s)
  have hb : ∀ s : Fin (U \ U').card, (L \ L').orderEmbOfFin hz.symm s = b := fun s ↦
    Finset.mem_singleton.mp (hL ▸ Finset.orderEmbOfFin_mem (L \ L') hz.symm s)
  rw [lpmGreedyPairing_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hz, fun s ↦ by rw [ha s, hb s]; exact h⟩⟩
  let s₀ : Fin (U \ U').card := ⟨0, hc1 ▸ Nat.zero_lt_one⟩
  have hs₀ := h s₀; rwa [ha s₀, hb s₀] at hs₀

/-- Positive non-uniform quotient witness on `Fin 5`. -/
theorem isQuotient_latticePathMatroid_fin5_witness :
    ∃ (hU'L' : ({0} : Finset (Fin 5)).GaleLe {3})
      (hUL : ({0, 2} : Finset (Fin 5)).GaleLe {2, 3}),
      latticePathMatroid hU'L' ≠ Matroid.unif 1 5 ∧
      latticePathMatroid hUL ≠ Matroid.unif 2 5 ∧
      (latticePathMatroid hU'L').IsElementaryQuotient (latticePathMatroid hUL) := by
  have hU'L' : ({0} : Finset (Fin 5)).GaleLe {3} := by
    rw [Finset.galeLe_iff_card_filter_le]; decide
  have hUL : ({0, 2} : Finset (Fin 5)).GaleLe {2, 3} := by
    rw [Finset.galeLe_iff_card_filter_le]; decide
  refine ⟨hU'L', hUL, fun h1 ↦ ?_, fun h2 ↦ ?_, ?_⟩
  · have hb : (Matroid.unif 1 5).IsBase (({4} : Finset (Fin 5)) : Set (Fin 5)) := by
      rw [unif_isBase_iff (by decide)]; simp
    rw [← h1, latticePathMatroid_isBase_coe_iff, Finset.galeLe_iff_card_filter_le,
      Finset.galeLe_iff_card_filter_le] at hb; revert hb; decide
  · have hb : (Matroid.unif 2 5).IsBase (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by
      rw [unif_isBase_iff (by decide), encard_coe_eq_coe_finsetCard]; decide
    rw [← h2, latticePathMatroid_isBase_coe_iff, Finset.galeLe_iff_card_filter_le] at hb
    exact absurd hb.1 (by decide)
  · rw [isElementaryQuotient_iff_rank, latticePathMatroid_isQuotient_iff,
      lpmGreedyPairing_of_sdiff_singleton (a := 2) (b := 2) (by decide) (by decide),
      latticePathMatroid_rank, latticePathMatroid_rank]
    exact ⟨by decide, by decide⟩

/-- Negative witness on `Fin 7`: `M[{0, 3}, {4, 6}]` is not a quotient of `M[{0, 3, 4}, {3, 5, 6}]`.
-/
theorem not_isQuotient_latticePathMatroid_fin7_witness :
    ∃ (hU'L' : ({0, 3} : Finset (Fin 7)).GaleLe {4, 6})
      (hUL : ({0, 3, 4} : Finset (Fin 7)).GaleLe {3, 5, 6}),
      ¬ (latticePathMatroid hU'L').IsQuotient (latticePathMatroid hUL) := by
  have hU'L' : ({0, 3} : Finset (Fin 7)).GaleLe {4, 6} := by
    rw [Finset.galeLe_iff_card_filter_le]; decide
  have hUL : ({0, 3, 4} : Finset (Fin 7)).GaleLe {3, 5, 6} := by
    rw [Finset.galeLe_iff_card_filter_le]; decide
  exact ⟨hU'L', hUL, fun hq ↦ absurd
    (((latticePathMatroid_isQuotient_iff hU'L' hUL).mp hq).subset_right) (by decide)⟩

/-- Sharpness of `u_{i_s} - ℓ_{j_s} ≤ i_s - j_s` on `Fin 5` for `U' = {0} ⊆ {0, 3}` and
`L' = {4} ⊆ {1, 4}`. -/
theorem not_isQuotient_latticePathMatroid_fin5_sharpness :
    ∃ (hU'L' : ({0} : Finset (Fin 5)).GaleLe {4})
      (hUL : ({0, 3} : Finset (Fin 5)).GaleLe {1, 4}),
      ({0} : Finset (Fin 5)) ⊆ {0, 3} ∧ ({4} : Finset (Fin 5)) ⊆ {1, 4} ∧
      ¬ (latticePathMatroid hU'L').IsQuotient (latticePathMatroid hUL) := by
  have hU'L' : ({0} : Finset (Fin 5)).GaleLe {4} := by
    rw [Finset.galeLe_iff_card_filter_le]; decide
  have hUL : ({0, 3} : Finset (Fin 5)).GaleLe {1, 4} := by
    rw [Finset.galeLe_iff_card_filter_le]; decide
  refine ⟨hU'L', hUL, by decide, by decide, ?_⟩
  rw [latticePathMatroid_isQuotient_iff,
    lpmGreedyPairing_of_sdiff_singleton (a := 3) (b := 1) (by decide) (by decide)]; decide

end Witnesses

end Matroid
