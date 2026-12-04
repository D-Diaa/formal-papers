module

public import PaperLib.KnotTheory.Homfly.HeckeFiltration
public import PaperLib.KnotTheory.Braid.CassonInvariant

/-!
# Sub-Braid Extraction, Van Buskirk Linking Bounds, and Positive Braid Splitting

Right-to-left strand-subset tracking, order-preserving sub-braid extraction, mixed-crossing
potential balance, Matsumoto unshuffle braid conjugation, exact linking-number formulas and Van
Buskirk upper bounds for positive two-component links, and the crossing-change unshuffle splitting
theorem for positive braid knots ending in a generator square.

## Main declarations

- **Subset tracking & extraction**: `trackSubset`, `extractSub`, `mixedUpCount`, `mixedDownCount`,
  `flipUnder`, `isPositive_extractSub`, `permHom_extractSub`, `isKnot_extractSub`,
  `length_extractSub_add_mixed`, `mixedUpCount_eq_mixedDownCount`, `isPositive_connectedSum`.
- **Unshuffle conjugation**: `unshufflePerm`, `unshuffleBraid`, `unshuffleBraid_mul_flipUnder`,
  `exists_conj_unshuffleBraid_mul_sigma`.
- **Linking bounds & unshuffle splitting**: `IsPositive.totalLinkingNumber_eq_mixedDownCount`,
  `IsPositive.one_le_totalLinkingNumber_mul_sigma`,
  `IsPositive.totalLinkingNumber_mul_sigma_le_braidSeifertGenus`, `sum_range_div_two`,
  `four_mul_sum_range_div_two_le`, `IsPositive.exists_unshuffle_splitting`.
-/

public noncomputable section

open scoped Finset Polynomial

namespace TauCeti
namespace BraidWord
open BraidGroup Equiv Equiv.Perm

/-! ### Section 1: Strand-Subset Tracking, Sub-Braid Extraction, and Mixed Crossing Counts -/

section SubsetTracking
variable {n : ℕ}

private theorem transposition_zpow (j : Fin (n - 1)) (ε : ℤˣ) :
    transposition j ^ (ε : ℤ) = transposition j := by
  rcases Int.units_eq_one_or ε with h | h <;>
    simp [h, inv_eq_of_mul_eq_one_right (transposition_mul_self j)]
private theorem val_transposition (j : Fin (n - 1)) (x : Fin n) :
    (transposition j x : ℕ) =
      if (x : ℕ) = j.1 then j.1 + 1 else if (x : ℕ) = j.1 + 1 then j.1 else x.1 := by
  rw [transposition_eq_swap, Equiv.swap_apply_def]
  simp only [Fin.ext_iff, val_strand, val_strandSucc]
  split_ifs <;> simp [val_strand, val_strandSucc]
private theorem card_compl_add_card_fin (S : Finset (Fin n)) : #Sᶜ + #S = n := by
  rw [Finset.card_compl_add_card, Fintype.card_fin]
private theorem map_transposition_invol (A : Finset (Fin n)) (j : Fin (n - 1)) :
    (A.map (transposition j).toEmbedding).map (transposition j).toEmbedding = A := by
  rw [Finset.map_map]; convert Finset.map_refl; ext x
  simp [← Perm.mul_apply, transposition_mul_self]
private theorem map_transposition_eq_self_of_iff {A : Finset (Fin n)} {j : Fin (n - 1)}
    (h : strand j ∈ A ↔ strandSucc j ∈ A) : A.map (transposition j).toEmbedding = A := by
  ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  have hm (a : Fin n) : transposition j a ∈ A ↔ a ∈ A := by
    rw [transposition_eq_swap, Equiv.swap_apply_def]; split_ifs with h1 h2
    exacts [h1 ▸ h.symm, h2 ▸ h, Iff.rfl]
  exact ⟨fun ⟨a, ha, hy⟩ ↦ hy ▸ (hm a).mpr ha, fun hy ↦ ⟨transposition j y, (hm y).mpr hy,
    by rw [← Perm.mul_apply, transposition_mul_self, Perm.one_apply]⟩⟩
private theorem orderEmbOfFin_eq_of_eq {k : ℕ} {A B : Finset (Fin n)} (hAB : A = B)
    (hA : #A = k) (hB : #B = k) : A.orderEmbOfFin hA = B.orderEmbOfFin hB := by subst hAB; rfl
private theorem orderEmbOfFin_symm_apply {k : ℕ} {A : Finset (Fin n)} (hA : #A = k)
    {x : Fin n} (hx : x ∈ A) : A.orderEmbOfFin hA ((A.orderIsoOfFin hA).symm ⟨x, hx⟩) = x := by
  rw [← Finset.coe_orderIsoOfFin_apply]; simp
private theorem orderIsoOfFin_symm_val_eq_of_eq {k : ℕ} {A B : Finset (Fin n)} (hAB : A = B)
    (hA : #A = k) (hB : #B = k) {x : Fin n} (hxA : x ∈ A) (hxB : x ∈ B) :
    ((A.orderIsoOfFin hA).symm ⟨x, hxA⟩ : ℕ) = ((B.orderIsoOfFin hB).symm ⟨x, hxB⟩ : ℕ) := by
  subst hAB; rfl

/-- Order rank bound for the lower strand of an internal crossing in a `k`-element subset. -/
theorem orderIsoOfFin_symm_strand_lt {k : ℕ} {A : Finset (Fin n)} (hA : #A = k)
    {j : Fin (n - 1)} (h1 : strand j ∈ A) (h2 : strandSucc j ∈ A) :
    ((A.orderIsoOfFin hA).symm ⟨strand j, h1⟩ : ℕ) < k - 1 := by
  have hlt : ((A.orderIsoOfFin hA).symm ⟨strand j, h1⟩ : ℕ) <
      ((A.orderIsoOfFin hA).symm ⟨strandSucc j, h2⟩ : ℕ) :=
    Fin.lt_def.mp ((OrderIso.lt_iff_lt _).mpr (Subtype.mk_lt_mk.mpr
      (by rw [Fin.lt_def, val_strand, val_strandSucc]; exact Nat.lt_succ_self _)))
  have := ((A.orderIsoOfFin hA).symm ⟨strandSucc j, h2⟩).isLt; omega

/-- Strand positions at the left end of `w` reached from `S` at the right end under `permHom`. -/
def trackSubset (w : BraidWord n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.map (permHom n w.toBraid).toEmbedding

/-- Defining equation for `BraidWord.trackSubset`. -/
theorem trackSubset_def (w : BraidWord n) (S : Finset (Fin n)) :
    trackSubset w S = S.map (permHom n w.toBraid).toEmbedding := (rfl)

@[simp, grind =] theorem trackSubset_nil (S : Finset (Fin n)) :
    trackSubset ([] : BraidWord n) S = S := by
  rw [trackSubset_def, toBraid_nil, map_one]; exact Finset.map_refl

@[simp, grind =] theorem trackSubset_cons (x : Fin (n - 1) × ℤˣ) (t : BraidWord n)
    (S : Finset (Fin n)) :
    trackSubset (x :: t) S = (trackSubset t S).map (transposition x.1).toEmbedding := by
  rw [trackSubset_def, trackSubset_def, toBraid_cons, map_mul, map_zpow, permHom_sigma,
    transposition_zpow, Finset.map_map]; rfl

@[simp, grind =] theorem trackSubset_append (u v : BraidWord n) (S : Finset (Fin n)) :
    trackSubset (u ++ v) S = trackSubset u (trackSubset v S) := by
  rw [trackSubset_def, trackSubset_def, trackSubset_def, toBraid_append, map_mul, Finset.map_map]
  rfl

@[simp, grind =] theorem card_trackSubset (w : BraidWord n) (S : Finset (Fin n)) :
    #(trackSubset w S) = #S := by rw [trackSubset_def, Finset.card_map]

@[simp, grind =] theorem mem_trackSubset_iff (w : BraidWord n) (S : Finset (Fin n)) (x : Fin n) :
    x ∈ trackSubset w S ↔ (permHom n w.toBraid)⁻¹ x ∈ S := by
  simp only [trackSubset_def, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨a, ha, h⟩ ↦ by rw [← h]; simpa using ha,
    fun h ↦ ⟨(permHom n w.toBraid)⁻¹ x, h, by simp⟩⟩

@[grind =] theorem permHom_mem_trackSubset_iff (w : BraidWord n) (S : Finset (Fin n))
    (x : Fin n) : permHom n w.toBraid x ∈ trackSubset w S ↔ x ∈ S := by
  rw [mem_trackSubset_iff]; simp

@[simp, grind =] theorem trackSubset_compl (w : BraidWord n) (S : Finset (Fin n)) :
    trackSubset w Sᶜ = (trackSubset w S)ᶜ := by ext x; simp

/-- A strand subset `S` is preserved by `trackSubset w` iff `permHom n w.toBraid` preserves `S`. -/
theorem trackSubset_eq_self_iff (w : BraidWord n) (S : Finset (Fin n)) :
    trackSubset w S = S ↔ ∀ x : Fin n, permHom n w.toBraid x ∈ S ↔ x ∈ S :=
  ⟨fun h x ↦ by rw [← permHom_mem_trackSubset_iff w S x, h],
    fun h ↦ by ext x; rw [mem_trackSubset_iff, ← h ((permHom n w.toBraid)⁻¹ x)]; simp⟩

/-- Any cycle of `permHom n w.toBraid` is preserved by `trackSubset w`. -/
theorem trackSubset_filter_sameCycle (w : BraidWord n) (p : Fin n) :
    trackSubset w (Finset.univ.filter fun x ↦ (permHom n w.toBraid).SameCycle p x) =
      Finset.univ.filter fun x ↦ (permHom n w.toBraid).SameCycle p x := by
  rw [trackSubset_eq_self_iff]; intro x; simp [sameCycle_apply_right]

/-- The connected sum of two positive braid words is positive. -/
theorem isPositive_connectedSum {n₁ n₂ : ℕ} {w₁ : BraidWord (n₁ + 1)} {w₂ : BraidWord (n₂ + 1)}
    (h₁ : w₁.IsPositive) (h₂ : w₂.IsPositive) : (w₁.connectedSum w₂).IsPositive := by
  rw [connectedSum_def, isPositive_iff]; intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; exact isPositive_iff.mp h₁ y hy
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; exact isPositive_iff.mp h₂ y hy

private theorem orderIsoOfFin_symm_strandSucc_val {k : ℕ} {A : Finset (Fin n)} (hA : #A = k)
    {j : Fin (n - 1)} (hj₁ : strand j ∈ A) (hj₂ : strandSucc j ∈ A) :
    ((A.orderIsoOfFin hA).symm ⟨strandSucc j, hj₂⟩ : ℕ) =
      ((A.orderIsoOfFin hA).symm ⟨strand j, hj₁⟩ : ℕ) + 1 := by
  set r₁ := (A.orderIsoOfFin hA).symm ⟨strand j, hj₁⟩
  set r₂ := (A.orderIsoOfFin hA).symm ⟨strandSucc j, hj₂⟩
  have hlt : r₁.1 < r₂.1 := Fin.lt_def.mp ((OrderIso.lt_iff_lt _).mpr (Subtype.mk_lt_mk.mpr
    (by rw [Fin.lt_def, val_strand, val_strandSucc]; exact Nat.lt_succ_self _)))
  by_contra hne; let q : Fin k := ⟨r₁.1 + 1, by have := r₂.isLt; omega⟩
  have h1 : (strand j : ℕ) < (A.orderEmbOfFin hA q : ℕ) := orderEmbOfFin_symm_apply hA hj₁ ▸
    (A.orderEmbOfFin hA).strictMono (Fin.lt_def.mpr (by dsimp [q]; omega))
  have h2 : (A.orderEmbOfFin hA q : ℕ) < (strandSucc j : ℕ) := orderEmbOfFin_symm_apply hA hj₂ ▸
    (A.orderEmbOfFin hA).strictMono (Fin.lt_def.mpr (by dsimp [q]; omega))
  rw [val_strand] at h1; rw [val_strandSucc] at h2; omega

/-- Order-preserving **sub-braid extraction**: `extractSub w S hS : BraidWord k` keeps precisely
the crossings of `w` internal to `trackSubset t S`, re-indexed by order rank in `Fin k`. -/
def extractSub {k : ℕ} : BraidWord n → (S : Finset (Fin n)) → (#S = k) → BraidWord k
  | [], _, _ => []
  | (j, ε) :: t, S, hS =>
      let A := trackSubset t S
      if h : strand j ∈ A ∧ strandSucc j ∈ A then
        (⟨(((A.orderIsoOfFin ((card_trackSubset t S).trans hS)).symm ⟨strand j, h.1⟩) : ℕ),
          orderIsoOfFin_symm_strand_lt _ h.1 h.2⟩, ε) :: extractSub t S hS
      else extractSub t S hS

/-- Defining equation for `BraidWord.extractSub`. -/
theorem extractSub_def {k : ℕ} (w : BraidWord n) (S : Finset (Fin n)) (hS : #S = k) :
    extractSub w S hS = match w with
      | [] => []
      | (j, ε) :: t =>
          let A := trackSubset t S
          if h : strand j ∈ A ∧ strandSucc j ∈ A then
            (⟨(((A.orderIsoOfFin ((card_trackSubset t S).trans hS)).symm ⟨strand j, h.1⟩) : ℕ),
              orderIsoOfFin_symm_strand_lt _ h.1 h.2⟩, ε) :: extractSub t S hS
          else extractSub t S hS := by cases w <;> rfl

@[simp, grind =] theorem extractSub_nil {k : ℕ} (S : Finset (Fin n)) (hS : #S = k) :
    extractSub ([] : BraidWord n) S hS = [] := (rfl)

private theorem extractSub_cons_of_not {k : ℕ} {j : Fin (n - 1)} {ε : ℤˣ} {t : BraidWord n}
    {S : Finset (Fin n)} (hS : #S = k)
    (h : ¬ (strand j ∈ trackSubset t S ∧ strandSucc j ∈ trackSubset t S)) :
    extractSub ((j, ε) :: t) S hS = extractSub t S hS := by
  rw [extractSub_def]; exact dite_eq_right h

/-- Extracting a sub-braid from a positive braid word yields a positive braid word. -/
theorem isPositive_extractSub {k : ℕ} {w : BraidWord n} (hw : w.IsPositive)
    (S : Finset (Fin n)) (hS : #S = k) : (extractSub w S hS).IsPositive := by
  induction w with
  | nil => simp [isPositive_iff]
  | cons x t ih =>
    rcases x with ⟨j, ε⟩
    have hε : ε = 1 := isPositive_iff.mp hw (j, ε) List.mem_cons_self
    have ht : BraidWord.IsPositive t :=
      isPositive_iff.mpr fun y hy ↦ isPositive_iff.mp hw y (List.mem_cons_of_mem _ hy)
    rw [extractSub_def]; dsimp only; split_ifs
    · rw [isPositive_iff]; rintro y hy
      rcases List.mem_cons.mp hy with rfl | hy'; exacts [hε, isPositive_iff.mp (ih ht) y hy']
    · exact ih ht

private theorem transposition_strictMono_of_mixed {A : Finset (Fin n)} {j : Fin (n - 1)}
    (hmix : (strand j ∈ A ∧ strandSucc j ∉ A) ∨ (strand j ∉ A ∧ strandSucc j ∈ A))
    {a b : Fin n} (ha : a ∈ A) (hb : b ∈ A) (hab : a < b) :
    transposition j a < transposition j b := by
  rw [Fin.lt_def, val_transposition, val_transposition]; rw [Fin.lt_def] at hab
  rcases hmix with ⟨_, h2⟩ | ⟨h1, _⟩
  · have : a.1 ≠ j.1 + 1 := fun h ↦ h2 ((Fin.ext (h.trans (val_strandSucc j).symm)) ▸ ha)
    have : b.1 ≠ j.1 + 1 := fun h ↦ h2 ((Fin.ext (h.trans (val_strandSucc j).symm)) ▸ hb)
    split_ifs <;> omega
  · have : a.1 ≠ j.1 := fun h ↦ h1 ((Fin.ext (h.trans (val_strand j).symm)) ▸ ha)
    have : b.1 ≠ j.1 := fun h ↦ h1 ((Fin.ext (h.trans (val_strand j).symm)) ▸ hb)
    split_ifs <;> omega

private theorem orderEmbOfFin_map_transposition_of_mixed {k : ℕ} {A : Finset (Fin n)}
    (hA : #A = k) {j : Fin (n - 1)}
    (hmix : (strand j ∈ A ∧ strandSucc j ∉ A) ∨ (strand j ∉ A ∧ strandSucc j ∈ A)) (q : Fin k) :
    (A.map (transposition j).toEmbedding).orderEmbOfFin ((Finset.card_map _).trans hA) q =
      transposition j (A.orderEmbOfFin hA q) :=
  (congrFun (congrArg DFunLike.coe (Finset.orderEmbOfFin_unique' (f := OrderEmbedding.ofStrictMono
    (fun p : Fin k ↦ transposition j (A.orderEmbOfFin hA p)) (fun _ _ hab ↦
      transposition_strictMono_of_mixed hmix (A.orderEmbOfFin_mem hA _) (A.orderEmbOfFin_mem hA _)
        ((A.orderEmbOfFin hA).strictMono hab))) ((Finset.card_map _).trans hA) fun p ↦
    Finset.mem_map.mpr ⟨A.orderEmbOfFin hA p, A.orderEmbOfFin_mem hA p, rfl⟩)) q).symm

/-- **Permutation intertwining of sub-braid extraction**: `extractSub w S hS` induces the
restriction of `permHom n w.toBraid` to `S` under `Finset.orderEmbOfFin`. -/
theorem permHom_extractSub {k : ℕ} (w : BraidWord n) (S : Finset (Fin n)) (hS : #S = k)
    (q : Fin k) :
    (trackSubset w S).orderEmbOfFin ((card_trackSubset w S).trans hS)
        (permHom k (extractSub w S hS).toBraid q) =
      permHom n w.toBraid (S.orderEmbOfFin hS q) := by
  induction w generalizing q with
  | nil => simp [extractSub_nil]
  | cons x t ih =>
    rcases x with ⟨j, ε⟩; set A := trackSubset t S
    have hA : #A = k := (card_trackSubset t S).trans hS
    rw [toBraid_cons, map_mul, map_zpow, permHom_sigma, transposition_zpow, Perm.mul_apply, ← ih]
    set p := permHom k (extractSub t S hS).toBraid q; have hA' := trackSubset_cons (j, ε) t S
    rw [extractSub_def]; dsimp only; split_ifs with h
    · set r : Fin (k - 1) :=
        ⟨((A.orderIsoOfFin hA).symm ⟨strand j, h.1⟩ : ℕ), orderIsoOfFin_symm_strand_lt hA h.1 h.2⟩
      rw [orderEmbOfFin_eq_of_eq (hA'.trans (map_transposition_eq_self_of_iff
          ⟨fun _ ↦ h.2, fun _ ↦ h.1⟩)) _ hA, toBraid_cons, map_mul, map_zpow, permHom_sigma,
        transposition_zpow, Perm.mul_apply]
      change A.orderEmbOfFin hA (transposition r p) = transposition j (A.orderEmbOfFin hA p)
      rw [transposition_eq_swap, transposition_eq_swap,
        show strand j = A.orderEmbOfFin hA (strand r) from by
          rw [show strand r = (A.orderIsoOfFin hA).symm ⟨strand j, h.1⟩ from
            Fin.ext (by rw [val_strand]), orderEmbOfFin_symm_apply],
        show strandSucc j = A.orderEmbOfFin hA (strandSucc r) from by
          rw [show strandSucc r = (A.orderIsoOfFin hA).symm ⟨strandSucc j, h.2⟩ from
            Fin.ext (by rw [val_strandSucc, orderIsoOfFin_symm_strandSucc_val hA h.1 h.2]),
            orderEmbOfFin_symm_apply]]
      exact (A.orderEmbOfFin hA).injective.map_swap (strand r) (strandSucc r) p
    · by_cases hj1 : strand j ∈ A
      · rw [orderEmbOfFin_eq_of_eq hA' _ ((Finset.card_map _).trans hA)]
        exact orderEmbOfFin_map_transposition_of_mixed hA (Or.inl ⟨hj1, fun h2 ↦ h ⟨hj1, h2⟩⟩) p
      · by_cases hj2 : strandSucc j ∈ A
        · rw [orderEmbOfFin_eq_of_eq hA' _ ((Finset.card_map _).trans hA)]
          exact orderEmbOfFin_map_transposition_of_mixed hA (Or.inr ⟨hj1, hj2⟩) p
        · rw [orderEmbOfFin_eq_of_eq (hA'.trans (map_transposition_eq_self_of_iff
              ⟨fun h ↦ absurd h hj1, fun h ↦ absurd h hj2⟩)) _ hA, transposition_eq_swap,
            Equiv.swap_apply_of_ne_of_ne
              (fun heq ↦ hj1 (by rw [← heq]; exact A.orderEmbOfFin_mem hA p))
              (fun heq ↦ hj2 (by rw [← heq]; exact A.orderEmbOfFin_mem hA p))]

/-- If `S` is a single cycle of `permHom n w.toBraid` of cardinality `k + 1`, then the extracted
sub-braid `extractSub w S hS` closes to a knot. -/
theorem isKnot_extractSub {k : ℕ} {w : BraidWord n} {S : Finset (Fin n)} (hS : #S = k + 1)
    (hinv : trackSubset w S = S)
    (hcyc : ∀ x ∈ S, ∀ y ∈ S, (permHom n w.toBraid).SameCycle x y) :
    (⟨k, (extractSub w S hS).toBraid⟩ : MarkovBraid).IsKnot := by
  rw [MarkovBraid.isKnot_iff, MarkovBraid.componentCount_eq_orbitCount]
  refine orbitCount_eq_one_of_forall_sameCycle fun a b ↦ ?_
  have hsemi (q : Fin (k + 1)) : S.orderEmbOfFin hS (permHom (k + 1) (extractSub w S hS).toBraid q)
      = permHom n w.toBraid (S.orderEmbOfFin hS q) := by
    have h := permHom_extractSub w S hS q
    rwa [orderEmbOfFin_eq_of_eq hinv ((card_trackSubset w S).trans hS) hS] at h
  have hnat : ∀ (m : ℕ) (q : Fin (k + 1)),
      S.orderEmbOfFin hS ((permHom (k + 1) (extractSub w S hS).toBraid ^ m) q) =
        (permHom n w.toBraid ^ m) (S.orderEmbOfFin hS q) := fun m ↦ by
    induction m with
    | zero => intro q; simp
    | succ m ih => intro q; rw [pow_succ', Perm.mul_apply, hsemi, ih, pow_succ', Perm.mul_apply]
  obtain ⟨m, hm⟩ := hcyc _ (S.orderEmbOfFin_mem hS a) _ (S.orderEmbOfFin_mem hS b)
  refine ⟨m, (S.orderEmbOfFin hS).injective ?_⟩
  rcases m with m | m
  · exact (hnat m a).trans hm
  · apply (permHom n w.toBraid ^ (m + 1)).injective; rw [← hnat (m + 1), ← hm]
    have h1 : ∀ {α : Type} (σ : Perm α) (z : α), (σ ^ (m + 1)) ((σ ^ Int.negSucc m) z) = z :=
      fun σ z ↦ by rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add]; simp [Int.negSucc_eq]
    rw [h1, h1]

/-- Number of mixed crossings of `w` where the tracked subset `S` moves upward. -/
def mixedUpCount : BraidWord n → Finset (Fin n) → ℕ
  | [], _ => 0
  | (j, _) :: t, S =>
      (if strand j ∈ trackSubset t S ∧ strandSucc j ∉ trackSubset t S then 1 else 0) +
        mixedUpCount t S

/-- Defining equation for `BraidWord.mixedUpCount`. -/
theorem mixedUpCount_def (w : BraidWord n) (S : Finset (Fin n)) :
    mixedUpCount w S = match w with
      | [] => 0
      | (j, _) :: t =>
          (if strand j ∈ trackSubset t S ∧ strandSucc j ∉ trackSubset t S then 1 else 0) +
            mixedUpCount t S := by cases w <;> rfl

@[simp, grind =] theorem mixedUpCount_nil (S : Finset (Fin n)) :
    mixedUpCount ([] : BraidWord n) S = 0 := (rfl)
@[simp, grind =] theorem mixedUpCount_cons (x : Fin (n - 1) × ℤˣ) (t : BraidWord n)
    (S : Finset (Fin n)) : mixedUpCount (x :: t) S =
      (if strand x.1 ∈ trackSubset t S ∧ strandSucc x.1 ∉ trackSubset t S then 1 else 0) +
        mixedUpCount t S := (rfl)
@[simp, grind =] theorem mixedUpCount_append (u v : BraidWord n) (S : Finset (Fin n)) :
    mixedUpCount (u ++ v) S = mixedUpCount u (trackSubset v S) + mixedUpCount v S := by
  induction u with | nil => simp | cons _ _ ih => simp [ih, add_assoc]

/-- Number of mixed crossings of `w` where the tracked subset `S` moves downward. -/
def mixedDownCount (w : BraidWord n) (S : Finset (Fin n)) : ℕ := mixedUpCount w Sᶜ

/-- Defining equation for `BraidWord.mixedDownCount`. -/
theorem mixedDownCount_def (w : BraidWord n) (S : Finset (Fin n)) :
    mixedDownCount w S = mixedUpCount w Sᶜ := (rfl)

@[simp, grind =] theorem mixedDownCount_nil (S : Finset (Fin n)) :
    mixedDownCount ([] : BraidWord n) S = 0 := (rfl)
@[simp, grind =] theorem mixedDownCount_cons (x : Fin (n - 1) × ℤˣ) (t : BraidWord n)
    (S : Finset (Fin n)) : mixedDownCount (x :: t) S =
      (if strand x.1 ∉ trackSubset t S ∧ strandSucc x.1 ∈ trackSubset t S then 1 else 0) +
        mixedDownCount t S := by
  rw [mixedDownCount_def, mixedUpCount_cons, trackSubset_compl]; simp [mixedDownCount_def]
@[simp, grind =] theorem mixedDownCount_append (u v : BraidWord n) (S : Finset (Fin n)) :
    mixedDownCount (u ++ v) S = mixedDownCount u (trackSubset v S) + mixedDownCount v S := by
  rw [mixedDownCount_def, mixedUpCount_append, trackSubset_compl]; rfl

/-- Exact crossing-count partition into internal crossings of `S`, internal crossings of `Sᶜ`,
upward mixed crossings, and downward mixed crossings. -/
theorem length_extractSub_add_mixed {k₁ k₂ : ℕ} (w : BraidWord n) (S : Finset (Fin n))
    (hS₁ : #S = k₁) (hS₂ : #Sᶜ = k₂) :
    (extractSub w S hS₁).length + (extractSub w Sᶜ hS₂).length +
      mixedUpCount w S + mixedDownCount w S = w.length := by
  induction w with
  | nil => simp
  | cons x t ih =>
    rcases x with ⟨j, ε⟩
    rw [extractSub_def, extractSub_def, mixedUpCount_cons, mixedDownCount_cons, List.length_cons]
    dsimp only
    have hc1 : strand j ∈ trackSubset t Sᶜ ↔ strand j ∉ trackSubset t S := by simp
    have hc2 : strandSucc j ∈ trackSubset t Sᶜ ↔ strandSucc j ∉ trackSubset t S := by simp
    by_cases h1 : strand j ∈ trackSubset t S <;> by_cases h2 : strandSucc j ∈ trackSubset t S
    · rw [dite_eq_left ⟨h1, h2⟩, dite_eq_right (fun h ↦ hc1.mp h.1 h1),
        ite_eq_right (fun h ↦ h.2 h2), ite_eq_right (fun h ↦ h.1 h1), List.length_cons]; omega
    · rw [dite_eq_right (fun h ↦ h2 h.2), dite_eq_right (fun h ↦ hc1.mp h.1 h1),
        ite_eq_left ⟨h1, h2⟩, ite_eq_right (fun h ↦ h.1 h1)]; omega
    · rw [dite_eq_right (fun h ↦ h1 h.1), dite_eq_right (fun h ↦ hc2.mp h.2 h2),
        ite_eq_right (fun h ↦ h1 h.1), ite_eq_left ⟨h1, h2⟩]; omega
    · rw [dite_eq_right (fun h ↦ h1 h.1), dite_eq_left ⟨hc1.mpr h1, hc2.mpr h2⟩,
        ite_eq_right (fun h ↦ h1 h.1), ite_eq_right (fun h ↦ h2 h.2), List.length_cons]; omega

private theorem sum_val_map_transposition_of_up {A : Finset (Fin n)} {j : Fin (n - 1)}
    (hj1 : strand j ∈ A) (hj2 : strandSucc j ∉ A) :
    ∑ x ∈ A.map (transposition j).toEmbedding, (x : ℕ) = (∑ x ∈ A, (x : ℕ)) + 1 := by
  rw [Finset.sum_map, show ∑ x ∈ A, ((transposition j).toEmbedding x : ℕ) =
      ∑ x ∈ A, ((x : ℕ) + if x = strand j then 1 else 0) from Finset.sum_congr rfl fun x hx ↦ by
    simp only [Equiv.coe_toEmbedding, val_transposition]
    have hx2 : x.1 ≠ j.1 + 1 := fun h ↦ hj2 (Fin.ext (h.trans (val_strandSucc j).symm) ▸ hx)
    by_cases hx1 : x = strand j
    · subst hx1; simp [val_strand]
    · have : x.1 ≠ j.1 := fun h ↦ hx1 (Fin.ext (h.trans (val_strand j).symm))
      simp [hx1, this, hx2],
    Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hj1]

private theorem sum_val_map_transposition (A : Finset (Fin n)) (j : Fin (n - 1)) :
    (∑ x ∈ A.map (transposition j).toEmbedding, (x : ℕ)) +
        (if strand j ∉ A ∧ strandSucc j ∈ A then 1 else 0) =
      (∑ x ∈ A, (x : ℕ)) + (if strand j ∈ A ∧ strandSucc j ∉ A then 1 else 0) := by
  by_cases hj1 : strand j ∈ A <;> by_cases hj2 : strandSucc j ∈ A
  · rw [map_transposition_eq_self_of_iff (by simp [hj1, hj2])]; simp [hj1, hj2]
  · rw [sum_val_map_transposition_of_up hj1 hj2]; simp [hj1, hj2]
  · have h1 : strand j ∈ A.map (transposition j).toEmbedding :=
      Finset.mem_map.mpr ⟨strandSucc j, hj2, transposition_apply_strandSucc j⟩
    have h2 : strandSucc j ∉ A.map (transposition j).toEmbedding := fun h ↦ by
      obtain ⟨a, ha, hak⟩ := Finset.mem_map.mp h
      exact hj1 ((transposition j).injective (hak.trans (transposition_apply_strand j).symm) ▸ ha)
    have hup := sum_val_map_transposition_of_up h1 h2
    rw [map_transposition_invol] at hup; simp [hj1, hj2, hup]
  · rw [map_transposition_eq_self_of_iff (by simp [hj1, hj2])]; simp [hj1, hj2]

/-- Potential balance tracking the sum of strand heights in `trackSubset w S`. -/
theorem sum_val_trackSubset_add_mixedDownCount (w : BraidWord n) (S : Finset (Fin n)) :
    (∑ x ∈ trackSubset w S, (x : ℕ)) + mixedDownCount w S =
      (∑ x ∈ S, (x : ℕ)) + mixedUpCount w S := by
  induction w with
  | nil => simp
  | cons x t ih =>
    rcases x with ⟨j, _⟩; rw [trackSubset_cons, mixedDownCount_cons, mixedUpCount_cons]; dsimp only
    have := sum_val_map_transposition (trackSubset t S) j; omega

/-- For any invariant strand subset `S`, upward and downward mixed crossings balance exactly:
`mixedUpCount w S = mixedDownCount w S`. -/
theorem mixedUpCount_eq_mixedDownCount {w : BraidWord n} {S : Finset (Fin n)}
    (hinv : trackSubset w S = S) : mixedUpCount w S = mixedDownCount w S := by
  have h := sum_val_trackSubset_add_mixedDownCount w S; rw [hinv] at h; omega

/-- Rewriting a braid word `w` so that all mixed crossings with respect to `S` place the strands
of `S` uniformly above `Sᶜ`. -/
def flipUnder : BraidWord n → Finset (Fin n) → BraidWord n
  | [], _ => []
  | (j, ε) :: t, S =>
      let A := trackSubset t S
      (j, if strand j ∈ A ∧ strandSucc j ∉ A then 1
          else if strand j ∉ A ∧ strandSucc j ∈ A then -1 else ε) :: flipUnder t S

/-- Defining equation for `BraidWord.flipUnder`. -/
theorem flipUnder_def (w : BraidWord n) (S : Finset (Fin n)) :
    flipUnder w S = match w with
      | [] => []
      | (j, ε) :: t =>
          let A := trackSubset t S
          (j, if strand j ∈ A ∧ strandSucc j ∉ A then 1
              else if strand j ∉ A ∧ strandSucc j ∈ A then -1 else ε) :: flipUnder t S := by
  cases w <;> rfl

@[simp, grind =] theorem flipUnder_nil (S : Finset (Fin n)) :
    flipUnder ([] : BraidWord n) S = [] := (rfl)
@[simp, grind =] theorem flipUnder_cons (x : Fin (n - 1) × ℤˣ) (t : BraidWord n)
    (S : Finset (Fin n)) : flipUnder (x :: t) S =
      (x.1, if strand x.1 ∈ trackSubset t S ∧ strandSucc x.1 ∉ trackSubset t S then 1
        else if strand x.1 ∉ trackSubset t S ∧ strandSucc x.1 ∈ trackSubset t S then -1
        else x.2) :: flipUnder t S := (rfl)
@[simp, grind =] theorem flipUnder_append (u v : BraidWord n) (S : Finset (Fin n)) :
    flipUnder (u ++ v) S = flipUnder u (trackSubset v S) ++ flipUnder v S := by
  induction u with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem length_flipUnder (w : BraidWord n) (S : Finset (Fin n)) :
    (flipUnder w S).length = w.length := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]
@[simp, grind =] theorem permHom_flipUnder (w : BraidWord n) (S : Finset (Fin n)) :
    permHom n (flipUnder w S).toBraid = permHom n w.toBraid := by
  induction w with
  | nil => simp
  | cons x t ih =>
    rcases x with ⟨j, ε⟩
    rw [flipUnder_cons, toBraid_cons, toBraid_cons, map_mul, map_mul, map_zpow, map_zpow,
      permHom_sigma]; dsimp only; rw [transposition_zpow, transposition_zpow, ih]

end SubsetTracking

/-! ### Section 2: Order-Preserving Unshuffle Permutation and Braid Conjugation -/

section Unshuffle
variable {n : ℕ}

/-- The order-preserving **unshuffle permutation** of `Fin n` associated to `S`: it maps `Sᶜ`
order-preservingly onto `{0, …, #Sᶜ - 1}` and `S` order-preservingly onto `{#Sᶜ, …, n - 1}`. -/
def unshufflePerm (S : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun x : Fin n ↦
      if hx : x ∈ S then ⟨#Sᶜ + ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩ : ℕ), by
        have := ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩).isLt; have := card_compl_add_card_fin S; omega⟩
      else ⟨((Sᶜ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_compl.mpr hx⟩ : ℕ), by
        have := ((Sᶜ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_compl.mpr hx⟩).isLt
        have := card_compl_add_card_fin S; omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ by
      have hv := congrArg Fin.val hxy; by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
        simp only [hx, hy, ↓reduceDIte] at hv
      · exact congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective (Fin.ext (by omega) :
          (S.orderIsoOfFin rfl).symm ⟨x, hx⟩ = (S.orderIsoOfFin rfl).symm ⟨y, hy⟩))
      · have := ((Sᶜ.orderIsoOfFin rfl).symm ⟨y, Finset.mem_compl.mpr hy⟩).isLt; omega
      · have := ((Sᶜ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_compl.mpr hx⟩).isLt; omega
      · exact congrArg Subtype.val ((Sᶜ.orderIsoOfFin rfl).symm.injective (Fin.ext hv :
          (Sᶜ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_compl.mpr hx⟩ =
            (Sᶜ.orderIsoOfFin rfl).symm ⟨y, Finset.mem_compl.mpr hy⟩)), rfl⟩)

/-- Defining equation for `BraidWord.unshufflePerm` evaluated at `x`. -/
theorem unshufflePerm_def (S : Finset (Fin n)) (x : Fin n) :
    unshufflePerm S x =
      if hx : x ∈ S then ⟨#Sᶜ + ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩ : ℕ), by
        have := ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩).isLt; have := card_compl_add_card_fin S; omega⟩
      else ⟨((Sᶜ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_compl.mpr hx⟩ : ℕ), by
        have := ((Sᶜ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_compl.mpr hx⟩).isLt
        have := card_compl_add_card_fin S; omega⟩ := (rfl)

theorem unshufflePerm_lt_card_compl_iff (S : Finset (Fin n)) (x : Fin n) :
    (unshufflePerm S x : ℕ) < #Sᶜ ↔ x ∉ S := by
  rw [unshufflePerm_def]; split_ifs with hx
  · simp only [hx, not_true_eq_false, iff_false]; omega
  · simp only [hx, not_false_eq_true, iff_true]
    exact ((Sᶜ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_compl.mpr hx⟩).isLt

theorem card_compl_le_unshufflePerm_iff (S : Finset (Fin n)) (x : Fin n) :
    #Sᶜ ≤ (unshufflePerm S x : ℕ) ↔ x ∈ S := by
  rw [← not_lt, unshufflePerm_lt_card_compl_iff, not_not]

theorem unshufflePerm_orderEmbOfFin_compl {k : ℕ} (S : Finset (Fin n)) (hS : #Sᶜ = k)
    (j : Fin k) : (unshufflePerm S (Sᶜ.orderEmbOfFin hS j) : ℕ) = j.1 := by
  subst hS; have hnot : Sᶜ.orderEmbOfFin rfl j ∉ S := Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem _ _)
  rw [unshufflePerm_def, dite_eq_right hnot]
  simpa only [OrderIso.symm_apply_apply] using congrArg
    (fun a ↦ ((Sᶜ.orderIsoOfFin rfl).symm a : ℕ))
    (Subtype.ext (Finset.coe_orderIsoOfFin_apply Sᶜ rfl j).symm :
      (⟨Sᶜ.orderEmbOfFin rfl j, Finset.mem_compl.mpr hnot⟩ : ↥(Sᶜ)) = Sᶜ.orderIsoOfFin rfl j)

theorem unshufflePerm_orderEmbOfFin {k : ℕ} (S : Finset (Fin n)) (hS : #S = k)
    (j : Fin k) : (unshufflePerm S (S.orderEmbOfFin hS j) : ℕ) = #Sᶜ + j.1 := by
  subst hS; have hmem : S.orderEmbOfFin rfl j ∈ S := S.orderEmbOfFin_mem rfl j
  rw [unshufflePerm_def, dite_eq_left hmem]
  have hv := congrArg (fun a ↦ ((S.orderIsoOfFin rfl).symm a : ℕ))
    (Subtype.ext (Finset.coe_orderIsoOfFin_apply S rfl j).symm :
      (⟨S.orderEmbOfFin rfl j, hmem⟩ : ↥S) = S.orderIsoOfFin rfl j)
  simp only [OrderIso.symm_apply_apply] at hv; dsimp only; rw [hv]

private theorem unshufflePerm_lt_of_notMem_of_mem {S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∉ S) (hy : y ∈ S) : unshufflePerm S x < unshufflePerm S y := by
  have := (unshufflePerm_lt_card_compl_iff S x).mpr hx
  have := (card_compl_le_unshufflePerm_iff S y).mpr hy; rw [Fin.lt_def]; omega

private theorem unshufflePerm_lt_iff_of_notMem {S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∉ S) (hy : y ∉ S) : unshufflePerm S x < unshufflePerm S y ↔ x < y := by
  rw [unshufflePerm_def, unshufflePerm_def, dite_eq_right hx, dite_eq_right hy, Fin.lt_def]
  simp only [← Fin.lt_def, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]

private theorem unshufflePerm_lt_iff_of_mem {S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ S) : unshufflePerm S x < unshufflePerm S y ↔ x < y := by
  rw [unshufflePerm_def, unshufflePerm_def, dite_eq_left hx, dite_eq_left hy, Fin.lt_def]
  simp only [Nat.add_lt_add_iff_left, ← Fin.lt_def, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]

private theorem fin_strictMono_eq_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) : f = id :=
  (Finset.orderEmbOfFin_unique (by simp) (fun _ ↦ Finset.mem_univ _) hf).trans
    (Finset.orderEmbOfFin_unique (by simp) (fun _ ↦ Finset.mem_univ _) strictMono_id).symm

private theorem eq_unshufflePerm_of_orderPreserving {S : Finset (Fin n)} {π : Perm (Fin n)}
    (hpart : ∀ x : Fin n, (π x : ℕ) < #Sᶜ ↔ x ∉ S)
    (hmonoC : ∀ x y : Fin n, x ∉ S → y ∉ S → x < y → π x < π y)
    (hmonoS : ∀ x y : Fin n, x ∈ S → y ∈ S → x < y → π x < π y) : π = unshufflePerm S := by
  have hcard := card_compl_add_card_fin S
  have hC : ∀ j : Fin #Sᶜ, (π (Sᶜ.orderEmbOfFin rfl j) : ℕ) = j.1 := fun j ↦ congrArg Fin.val <|
    congrFun (fin_strictMono_eq_id (f := fun j : Fin #Sᶜ ↦ ⟨(π (Sᶜ.orderEmbOfFin rfl j) : ℕ),
      (hpart _).mpr (Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem rfl j))⟩) fun a b hab ↦
      hmonoC _ _ (Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem rfl a))
        (Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem rfl b))
        ((Sᶜ.orderEmbOfFin rfl).strictMono hab)) j
  have hS : ∀ j : Fin #S, (π (S.orderEmbOfFin rfl j) : ℕ) = #Sᶜ + j.1 := fun j ↦ by
    have hge (q : Fin #S) : #Sᶜ ≤ (π (S.orderEmbOfFin rfl q) : ℕ) := by
      have := (hpart (S.orderEmbOfFin rfl q)).not.mpr (not_not.mpr (S.orderEmbOfFin_mem rfl q))
      omega
    have hv := congrArg Fin.val <| congrFun (fin_strictMono_eq_id
      (f := fun q : Fin #S ↦ ⟨(π (S.orderEmbOfFin rfl q) : ℕ) - #Sᶜ,
        by have := (π (S.orderEmbOfFin rfl q)).isLt; have := hge q; omega⟩) fun a b hab ↦ by
        have := hge a
        have : (π (S.orderEmbOfFin rfl a) : ℕ) < (π (S.orderEmbOfFin rfl b) : ℕ) := hmonoS _ _
          (S.orderEmbOfFin_mem rfl a) (S.orderEmbOfFin_mem rfl b)
          ((S.orderEmbOfFin rfl).strictMono hab)
        rw [Fin.lt_def]; dsimp only; omega) j
    have := hge j; dsimp only [id_eq] at hv; omega
  ext x; by_cases hx : x ∈ S
  · rw [← orderEmbOfFin_symm_apply rfl hx, hS, unshufflePerm_orderEmbOfFin S rfl]
  · rw [← orderEmbOfFin_symm_apply rfl (Finset.mem_compl.mpr hx), hC,
      unshufflePerm_orderEmbOfFin_compl S rfl]

/-- The **Matsumoto unshuffle braid** associated to a strand subset `S : Finset (Fin n)`. -/
def unshuffleBraid (S : Finset (Fin n)) : BraidGroup n := BraidGroup.ofPerm (unshufflePerm S)

/-- Defining equation for `BraidWord.unshuffleBraid`. -/
theorem unshuffleBraid_def (S : Finset (Fin n)) :
    unshuffleBraid S = BraidGroup.ofPerm (unshufflePerm S) := (rfl)

@[simp, grind =] theorem permHom_unshuffleBraid (S : Finset (Fin n)) :
    permHom n (unshuffleBraid S) = unshufflePerm S := BraidGroup.permHom_ofPerm (unshufflePerm S)

private theorem sigma_mul_ofPerm_of_not_isLeftDescent {w : Perm (Fin n)} {i : Fin (n - 1)}
    (h : ¬ (permCoxeterSystem n).IsLeftDescent w i) :
    sigma i * BraidGroup.ofPerm w = BraidGroup.ofPerm (transposition i * w) := by
  rw [← BraidGroup.ofPerm_transposition, BraidGroup.ofPerm_mul_of_length_add (by
    rw [← permCoxeterSystem_simple, (permCoxeterSystem n).not_isLeftDescent_iff.mp h,
      CoxeterSystem.length_simple, add_comm])]

private theorem unshufflePerm_map_transposition_mul {S : Finset (Fin n)} {k : Fin (n - 1)}
    (hk1 : strand k ∈ S) (hk2 : strandSucc k ∉ S) :
    unshufflePerm (S.map (transposition k).toEmbedding) * transposition k = unshufflePerm S := by
  set SL := S.map (transposition k).toEmbedding
  have hcardC : #SLᶜ = #Sᶜ := by
    have := card_compl_add_card_fin SL; have := card_compl_add_card_fin S
    have : #SL = #S := Finset.card_map _; omega
  have hmemSL (a : Fin n) : transposition k a ∈ SL ↔ a ∈ S := by
    simp only [SL, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨b, hb, h⟩ ↦ (transposition k).injective h ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  refine eq_unshufflePerm_of_orderPreserving
    (fun x ↦ by rw [Perm.mul_apply, ← hcardC, unshufflePerm_lt_card_compl_iff, hmemSL])
    (fun x y hx hy hxy ↦ by
      rw [Perm.mul_apply, Perm.mul_apply,
        unshufflePerm_lt_iff_of_notMem ((hmemSL x).not.mpr hx) ((hmemSL y).not.mpr hy)]
      exact transposition_strictMono_of_mixed (A := Sᶜ)
        (Or.inr ⟨Finset.mem_compl.not.mpr (not_not.mpr hk1), Finset.mem_compl.mpr hk2⟩)
        (Finset.mem_compl.mpr hx) (Finset.mem_compl.mpr hy) hxy)
    (fun x y hx hy hxy ↦ by
      rw [Perm.mul_apply, Perm.mul_apply,
        unshufflePerm_lt_iff_of_mem ((hmemSL x).mpr hx) ((hmemSL y).mpr hy)]
      exact transposition_strictMono_of_mixed (Or.inl ⟨hk1, hk2⟩) hx hy hxy)

/-- Single-letter unshuffle commutation for an upward mixed crossing. -/
theorem unshuffleBraid_mul_sigma_of_mem_notMem {S : Finset (Fin n)} {k : Fin (n - 1)}
    (hk1 : strand k ∈ S) (hk2 : strandSucc k ∉ S) :
    unshuffleBraid (S.map (transposition k).toEmbedding) * sigma k = unshuffleBraid S := by
  set SL := S.map (transposition k).toEmbedding
  have h1 : strand k ∉ SL := fun h ↦ by
    obtain ⟨a, ha, hak⟩ := Finset.mem_map.mp h
    exact hk2 ((transposition k).injective (hak.trans (transposition_apply_strandSucc k).symm) ▸ ha)
  have h2 : strandSucc k ∈ SL := Finset.mem_map.mpr ⟨strand k, hk1, transposition_apply_strand k⟩
  have hnd : ¬ (permCoxeterSystem n).IsRightDescent (unshufflePerm SL) k := by
    rw [isRightDescent_permCoxeterSystem_iff, not_lt]
    exact (unshufflePerm_lt_of_notMem_of_mem h1 h2).le
  rw [unshuffleBraid_def, unshuffleBraid_def, BraidGroup.ofPerm_mul_sigma_of_not_isRightDescent hnd,
    unshufflePerm_map_transposition_mul hk1 hk2]

/-- Single-letter unshuffle commutation for a downward mixed crossing. -/
theorem unshuffleBraid_mul_sigma_inv_of_notMem_mem {S : Finset (Fin n)} {k : Fin (n - 1)}
    (hk1 : strand k ∉ S) (hk2 : strandSucc k ∈ S) :
    unshuffleBraid (S.map (transposition k).toEmbedding) * (sigma k)⁻¹ = unshuffleBraid S := by
  set SL := S.map (transposition k).toEmbedding
  have h1 : strand k ∈ SL :=
    Finset.mem_map.mpr ⟨strandSucc k, hk2, transposition_apply_strandSucc k⟩
  have h2 : strandSucc k ∉ SL := fun h ↦ by
    obtain ⟨a, ha, hak⟩ := Finset.mem_map.mp h
    exact hk1 ((transposition k).injective (hak.trans (transposition_apply_strand k).symm) ▸ ha)
  have hback : SL.map (transposition k).toEmbedding = S := by
    rw [Finset.map_map]; convert Finset.map_refl; ext x
    simp [← Perm.mul_apply, transposition_mul_self]
  have hup := unshuffleBraid_mul_sigma_of_mem_notMem h1 h2
  rw [hback] at hup; exact (eq_mul_inv_of_mul_eq hup).symm

private theorem unshuffleBraid_mul_sigma_zpow_of_internal {S : Finset (Fin n)} {k r : Fin (n - 1)}
    (hr1 : unshufflePerm S (strand k) = strand r)
    (hr2 : unshufflePerm S (strandSucc k) = strandSucc r) (ε : ℤˣ) :
    unshuffleBraid S * sigma k ^ (ε : ℤ) = sigma r ^ (ε : ℤ) * unshuffleBraid S := by
  have h1 : unshuffleBraid S * sigma k = sigma r * unshuffleBraid S := by
    have hndR : ¬ (permCoxeterSystem n).IsRightDescent (unshufflePerm S) k := by
      rw [isRightDescent_permCoxeterSystem_iff, hr1, hr2, not_lt, Fin.le_def, val_strand,
        val_strandSucc]; omega
    have hi1 : (unshufflePerm S)⁻¹ (strand r) = strand k :=
      (unshufflePerm S).injective (by simp [hr1])
    have hi2 : (unshufflePerm S)⁻¹ (strandSucc r) = strandSucc k :=
      (unshufflePerm S).injective (by simp [hr2])
    have hndL : ¬ (permCoxeterSystem n).IsLeftDescent (unshufflePerm S) r := by
      rw [isLeftDescent_permCoxeterSystem_iff, hi1, hi2, not_lt, Fin.le_def, val_strand,
        val_strandSucc]; omega
    rw [unshuffleBraid_def, BraidGroup.ofPerm_mul_sigma_of_not_isRightDescent hndR,
      sigma_mul_ofPerm_of_not_isLeftDescent hndL, transposition_eq_swap, transposition_eq_swap,
      ← hr1, ← hr2, Equiv.mul_swap_eq_swap_mul]
  rcases Int.units_eq_one_or ε with hε | hε
  · simpa [hε] using h1
  · simp only [hε, Units.val_neg, Units.val_one, zpow_neg_one]
    simpa [mul_assoc] using (congrArg (fun z ↦ (sigma r)⁻¹ * z * (sigma k)⁻¹) h1).symm

/-- **Unshuffle braid factorization**: conjugating `(flipUnder w S).toBraid` by `unshuffleBraid`
separates it into the disjoint union of `extractSub w Sᶜ hS₂` on the bottom `n₂ + 1` strands and
`extractSub w S hS₁` on the top `n₁ + 1` strands. -/
theorem unshuffleBraid_mul_flipUnder {n₁ n₂ : ℕ} (w : BraidWord n) (S : Finset (Fin n))
    (hS₁ : #S = n₁ + 1) (hS₂ : #Sᶜ = n₂ + 1) (hn : (n₂ + 1) + n₁ + 1 = n) :
    unshuffleBraid (trackSubset w S) * (flipUnder w S).toBraid =
      PaperLib.BraidGroup.congr hn
        (BraidGroup.castAdd n₁ (BraidGroup.strandIncl (extractSub w Sᶜ hS₂).toBraid) *
          BraidGroup.natAdd (n₂ + 1) (extractSub w S hS₁).toBraid) *
        unshuffleBraid S := by
  induction w with
  | nil =>
    rw [trackSubset_nil, flipUnder_nil, extractSub_nil, extractSub_nil, toBraid_nil, toBraid_nil,
      toBraid_nil]; simp
  | cons x t ih =>
    rcases x with ⟨j, ε⟩; set A := trackSubset t S
    have hA₁ : #A = n₁ + 1 := (card_trackSubset t S).trans hS₁
    have hA₂ : #Aᶜ = n₂ + 1 := by rw [← trackSubset_compl]; exact (card_trackSubset t Sᶜ).trans hS₂
    have hts := trackSubset_cons (j, ε) t S; rw [flipUnder_cons, toBraid_cons, ← mul_assoc]; dsimp
    by_cases h1 : strand j ∈ A <;> by_cases h2 : strandSucc j ∈ A
    · set r₁ : Fin n₁ := ⟨((A.orderIsoOfFin hA₁).symm ⟨strand j, h1⟩ : ℕ),
        orderIsoOfFin_symm_strand_lt hA₁ h1 h2⟩
      set r : Fin (n - 1) := Fin.cast (congrArg (· - 1) hn) (Fin.natAdd (n₂ + 1) r₁)
      have hr1 : unshufflePerm A (strand j) = strand r := Fin.ext <| by
        conv_lhs => rw [← orderEmbOfFin_symm_apply hA₁ h1]
        rw [unshufflePerm_orderEmbOfFin A hA₁, hA₂, val_strand]; simp [r, r₁]
      have hr2 : unshufflePerm A (strandSucc j) = strandSucc r := Fin.ext <| by
        conv_lhs => rw [← orderEmbOfFin_symm_apply hA₁ h2]
        rw [unshufflePerm_orderEmbOfFin A hA₁, hA₂, val_strandSucc,
          orderIsoOfFin_symm_strandSucc_val hA₁ h1 h2]; simp [r, r₁]; omega
      rw [ite_eq_right (fun h ↦ h.2 h2), ite_eq_right (fun h ↦ h.1 h1), hts,
        map_transposition_eq_self_of_iff ⟨fun _ ↦ h2, fun _ ↦ h1⟩,
        unshuffleBraid_mul_sigma_zpow_of_internal hr1 hr2 ε, mul_assoc, ih, ← mul_assoc,
        show sigma r ^ (ε : ℤ) = PaperLib.BraidGroup.congr hn
          (BraidGroup.natAdd (n₂ + 1) (sigma (n := n₁ + 1) r₁ ^ (ε : ℤ))) by
          rw [map_zpow, map_zpow, BraidGroup.natAdd_sigma, PaperLib.BraidGroup.congr_sigma],
        ← map_mul (PaperLib.BraidGroup.congr hn), ← mul_assoc,
        (BraidGroup.commute_castAdd_strandIncl_natAdd_succ _ _).symm.eq, mul_assoc,
        ← map_mul (BraidGroup.natAdd (n₂ + 1)),
        show extractSub ((j, ε) :: t) S hS₁ = (r₁, ε) :: extractSub t S hS₁ by
          rw [extractSub_def]; simp only [A, h1, h2, and_self, ↓reduceDIte]; rfl,
        extractSub_cons_of_not hS₂ (by rw [trackSubset_compl]; simp [A, h1]), toBraid_cons]
    · rw [ite_eq_left ⟨h1, h2⟩, Units.val_one, zpow_one, hts,
        unshuffleBraid_mul_sigma_of_mem_notMem h1 h2, extractSub_cons_of_not hS₁ (fun h ↦ h2 h.2),
        extractSub_cons_of_not hS₂ (by rw [trackSubset_compl]; simp [A, h1]), ih]
    · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_left ⟨h1, h2⟩, Units.val_neg, Units.val_one,
        zpow_neg_one, hts, unshuffleBraid_mul_sigma_inv_of_notMem_mem h1 h2,
        extractSub_cons_of_not hS₁ (fun h ↦ h1 h.1),
        extractSub_cons_of_not hS₂ (by rw [trackSubset_compl]; simp [A, h2]), ih]
    · have hc1 : strand j ∈ Aᶜ := Finset.mem_compl.mpr h1
      have hc2 : strandSucc j ∈ Aᶜ := Finset.mem_compl.mpr h2
      set r₂ : Fin n₂ := ⟨((Aᶜ.orderIsoOfFin hA₂).symm ⟨strand j, hc1⟩ : ℕ),
        orderIsoOfFin_symm_strand_lt hA₂ hc1 hc2⟩
      set r : Fin (n - 1) := Fin.cast (congrArg (· - 1) hn) (Fin.castAdd n₁ r₂.castSucc)
      have hr1 : unshufflePerm A (strand j) = strand r := Fin.ext <| by
        conv_lhs => rw [← orderEmbOfFin_symm_apply hA₂ hc1]
        rw [unshufflePerm_orderEmbOfFin_compl A hA₂, val_strand]; simp [r, r₂]
      have hr2 : unshufflePerm A (strandSucc j) = strandSucc r := Fin.ext <| by
        conv_lhs => rw [← orderEmbOfFin_symm_apply hA₂ hc2]
        rw [unshufflePerm_orderEmbOfFin_compl A hA₂, val_strandSucc,
          orderIsoOfFin_symm_strandSucc_val hA₂ hc1 hc2]; simp [r, r₂]
      have hext2 : extractSub ((j, ε) :: t) Sᶜ hS₂ = (r₂, ε) :: extractSub t Sᶜ hS₂ := by
        rw [extractSub_def]; dsimp only
        have hc1' : strand j ∈ trackSubset t Sᶜ := by rw [trackSubset_compl]; exact hc1
        have hc2' : strandSucc j ∈ trackSubset t Sᶜ := by rw [trackSubset_compl]; exact hc2
        rw [dite_eq_left ⟨hc1', hc2'⟩]; congr 1
        exact Prod.ext (Fin.ext (orderIsoOfFin_symm_val_eq_of_eq (trackSubset_compl t S)
          ((card_trackSubset t Sᶜ).trans hS₂) hA₂ hc1' hc1)) rfl
      rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right (fun h ↦ h2 h.2), hts,
        map_transposition_eq_self_of_iff ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩,
        unshuffleBraid_mul_sigma_zpow_of_internal hr1 hr2 ε, mul_assoc, ih, ← mul_assoc,
        show sigma r ^ (ε : ℤ) = PaperLib.BraidGroup.congr hn
          (BraidGroup.castAdd n₁ (BraidGroup.strandIncl (sigma (n := n₂ + 1) r₂ ^ (ε : ℤ)))) by
          rw [map_zpow, map_zpow, map_zpow, BraidGroup.strandIncl_sigma, BraidGroup.castAdd_sigma,
            PaperLib.BraidGroup.congr_sigma],
        ← map_mul (PaperLib.BraidGroup.congr hn), ← mul_assoc, ← map_mul (BraidGroup.castAdd n₁),
        ← map_mul BraidGroup.strandIncl, extractSub_cons_of_not hS₁ (fun h ↦ h1 h.1), hext2,
        toBraid_cons]

private theorem bubble_up_bottom {m n₁ n₂ : ℕ} (hn : (n₂ + 1) + n₁ + 1 = m + 1)
    {x₀ : Fin (m + 1)} :
    ∀ (t b : ℕ) (hbt : b + t ≤ n₂) (p : Perm (Fin (m + 1))), p x₀ = ⟨b, by omega⟩ →
      (∀ y : Fin (m + 1), b < (p y : ℕ) → (p y : ℕ) ≤ b + t → x₀ < y) →
      ∃ (c₂ : BraidGroup (n₂ + 1)) (q : Perm (Fin (m + 1))),
        BraidGroup.ofPerm q =
          PaperLib.BraidGroup.congr hn (BraidGroup.castAdd n₁ (BraidGroup.strandIncl c₂)) *
            BraidGroup.ofPerm p ∧
        q x₀ = ⟨b + t, by omega⟩ ∧ (∀ y : Fin (m + 1), n₂ < (p y : ℕ) → q y = p y) := by
  intro t; induction t with
  | zero => intro b _ p hp _; exact ⟨1, p, by simp, by simpa using hp, fun _ _ ↦ rfl⟩
  | succ t ih =>
    intro b hbt p hp hmono; let r₂ : Fin n₂ := ⟨b, by omega⟩; let r : Fin m := ⟨b, by omega⟩
    have hnd : ¬ (permCoxeterSystem (m + 1)).IsLeftDescent p r := by
      rw [isLeftDescent_permCoxeterSystem_iff, not_lt]
      have h1 : p⁻¹ (strand (n := m + 1) r) = x₀ := p.injective
        (by simp only [coe_inv, apply_symm_apply, hp]; exact Fin.ext (val_strand (n := m + 1) r))
      exact (h1 ▸ hmono _ (by simp [r]) (by simp [r])).le
    set p' := transposition (n := m + 1) r * p
    have hp'x : p' x₀ = ⟨b + 1, by omega⟩ := Fin.ext (by
      rw [Perm.mul_apply, val_transposition, hp]; dsimp only [r]; split_ifs <;> omega)
    obtain ⟨c₂, q, hq_of, hqx, hqtop⟩ := ih (b + 1) (by omega) p' hp'x fun y hy1 hy2 ↦ by
      have hpy : p' y = p y := Fin.ext (by
        rw [Perm.mul_apply, val_transposition] at hy1 ⊢; dsimp only [r] at hy1 ⊢
        split_ifs at hy1 ⊢ <;> omega)
      rw [hpy] at hy1 hy2; exact hmono y (by omega) (by omega)
    refine ⟨c₂ * sigma (n := n₂ + 1) r₂, q, ?_,
      by rw [hqx]; exact Fin.ext (by dsimp only; omega), fun y hy ↦ ?_⟩
    · rw [map_mul, map_mul, map_mul, mul_assoc, show PaperLib.BraidGroup.congr hn
        (BraidGroup.castAdd n₁ (BraidGroup.strandIncl (sigma r₂))) = sigma (n := m + 1) r by
          rw [BraidGroup.strandIncl_sigma, BraidGroup.castAdd_sigma,
            PaperLib.BraidGroup.congr_sigma]; congr 1,
        sigma_mul_ofPerm_of_not_isLeftDescent hnd, hq_of]
    · have hpy : p' y = p y := Fin.ext (by
        rw [Perm.mul_apply, val_transposition]; dsimp only [r]; split_ifs <;> omega)
      rw [hqtop y (by rw [hpy]; exact hy), hpy]

private theorem bubble_down_top {m n₁ n₂ : ℕ} (hn : (n₂ + 1) + n₁ + 1 = m + 1)
    {x₁ x₂ : Fin (m + 1)} :
    ∀ (t : ℕ) (ht : n₂ + 1 + t ≤ m) (p : Perm (Fin (m + 1))),
      p x₁ = ⟨n₂ + 1 + t, by omega⟩ → p x₂ = ⟨n₂, by omega⟩ →
      (∀ y : Fin (m + 1), n₂ + 1 ≤ (p y : ℕ) → (p y : ℕ) < n₂ + 1 + t → y < x₁) →
      ∃ (c₁ : BraidGroup (n₁ + 1)) (q : Perm (Fin (m + 1))),
        BraidGroup.ofPerm q =
          PaperLib.BraidGroup.congr hn (BraidGroup.natAdd (n₂ + 1) c₁) * BraidGroup.ofPerm p ∧
        q x₁ = ⟨n₂ + 1, by omega⟩ ∧ q x₂ = ⟨n₂, by omega⟩ := by
  intro t; induction t with
  | zero => intro _ p hp1 hp2 _; exact ⟨1, p, by simp, hp1, hp2⟩
  | succ t ih =>
    intro ht p hp1 hp2 hmono
    let r₁ : Fin n₁ := ⟨t, by omega⟩; let r : Fin m := ⟨n₂ + 1 + t, by omega⟩
    have hnd : ¬ (permCoxeterSystem (m + 1)).IsLeftDescent p r := by
      rw [isLeftDescent_permCoxeterSystem_iff, not_lt]
      have h1 : p⁻¹ (strandSucc (n := m + 1) r) = x₁ := p.injective (by
        simp only [coe_inv, apply_symm_apply, hp1]
        exact Fin.ext (by rw [val_strandSucc (n := m + 1)]; dsimp [r]; omega))
      exact (h1 ▸ hmono _ (by simp [r]) (by simp [r])).le
    set p' := transposition (n := m + 1) r * p
    have hp'1 : p' x₁ = ⟨n₂ + 1 + t, by omega⟩ := Fin.ext (by
      rw [Perm.mul_apply, val_transposition, hp1]; dsimp only [r]; split_ifs <;> omega)
    have hp'2 : p' x₂ = ⟨n₂, by omega⟩ := Fin.ext (by
      rw [Perm.mul_apply, val_transposition, hp2]; dsimp only [r]; split_ifs <;> omega)
    obtain ⟨c₁, q, hq_of, hq1, hq2⟩ := ih (by omega) p' hp'1 hp'2 fun y hy1 hy2 ↦ by
      have hpy : p' y = p y := Fin.ext (by
        rw [Perm.mul_apply, val_transposition] at hy2 ⊢; dsimp only [r] at hy2 ⊢
        split_ifs at hy2 ⊢ <;> omega)
      rw [hpy] at hy1 hy2; exact hmono y hy1 (by omega)
    refine ⟨c₁ * sigma (n := n₁ + 1) r₁, q, ?_, hq1, hq2⟩
    rw [map_mul, map_mul, mul_assoc, show PaperLib.BraidGroup.congr hn (BraidGroup.natAdd (n₂ + 1)
      (sigma r₁)) = sigma (n := m + 1) r by
        rw [BraidGroup.natAdd_sigma, PaperLib.BraidGroup.congr_sigma]; congr 1,
      sigma_mul_ofPerm_of_not_isLeftDescent hnd, hq_of]

private theorem ofPerm_mul_sigma_eq_sigma_mul_ofPerm {m : ℕ} {q : Perm (Fin (m + 1))} {i j₀ : Fin m}
    (hq1 : q (strand (n := m + 1) i) = strandSucc (n := m + 1) j₀)
    (hq2 : q (strandSucc (n := m + 1) i) = strand (n := m + 1) j₀) :
    BraidGroup.ofPerm q * sigma (n := m + 1) i = sigma (n := m + 1) j₀ * BraidGroup.ofPerm q := by
  have hcomm : q * transposition (n := m + 1) i = transposition (n := m + 1) j₀ * q := by
    rw [transposition_eq_swap, transposition_eq_swap, ← hq1, ← hq2,
      Equiv.mul_swap_eq_swap_mul, Equiv.swap_comm]
  let q' := q * transposition (n := m + 1) i
  have hlenR : (permCoxeterSystem (m + 1)).length q =
      (permCoxeterSystem (m + 1)).length q' + 1 := by
    have := (permCoxeterSystem (m + 1)).isRightDescent_iff.mp
      (isRightDescent_permCoxeterSystem_iff.mpr (by
        rw [hq1, hq2, Fin.lt_def, val_strand (n := m + 1), val_strandSucc (n := m + 1)]; omega))
    rw [permCoxeterSystem_simple] at this; dsimp only [q']; omega
  have hq_eq1 : BraidGroup.ofPerm q = BraidGroup.ofPerm q' * sigma (n := m + 1) i := by
    have hmul : q' * transposition (n := m + 1) i = q := by
      dsimp only [q']; rw [mul_assoc, transposition_mul_self, mul_one]
    rw [← BraidGroup.ofPerm_transposition, BraidGroup.ofPerm_mul_of_length_add (by
      rw [hmul, hlenR, ← permCoxeterSystem_simple, CoxeterSystem.length_simple]), hmul]
  have hq_eq2 : BraidGroup.ofPerm q = sigma (n := m + 1) j₀ * BraidGroup.ofPerm q' := by
    have hmul : transposition (n := m + 1) j₀ * q' = q := by
      dsimp only [q']; rw [hcomm, ← mul_assoc, transposition_mul_self, one_mul]
    rw [← BraidGroup.ofPerm_transposition, BraidGroup.ofPerm_mul_of_length_add (by
      rw [hmul, hlenR, ← permCoxeterSystem_simple, CoxeterSystem.length_simple]; omega), hmul]
  rw [hq_eq2, mul_assoc, ← hq_eq1, ← hq_eq2]

/-- **Block-conjugacy of `unshuffleBraid S₀ * sigma i * (unshuffleBraid S₀)⁻¹`**: when
`strand i ∈ S₀` and `strandSucc i ∉ S₀`, there exist block braids `c₁ : BraidGroup (n₁ + 1)` and
`c₂ : BraidGroup (n₂ + 1)` conjugating `unshuffleBraid S₀ * sigma i * (unshuffleBraid S₀)⁻¹` to
the bridge crossing `sigma ⟨n₂, _⟩`. -/
theorem exists_conj_unshuffleBraid_mul_sigma {m n₁ n₂ : ℕ} {S₀ : Finset (Fin (m + 1))}
    (hS₂ : #S₀ᶜ = n₂ + 1) (hn : (n₂ + 1) + n₁ + 1 = m + 1)
    {i : Fin m} (hi1 : strand (n := m + 1) i ∈ S₀) (hi2 : strandSucc (n := m + 1) i ∉ S₀) :
    ∃ (c₁ : BraidGroup (n₁ + 1)) (c₂ : BraidGroup (n₂ + 1)),
      let g : BraidGroup (m + 1) := PaperLib.BraidGroup.congr hn
        (BraidGroup.castAdd n₁ (BraidGroup.strandIncl c₂) * BraidGroup.natAdd (n₂ + 1) c₁)
      g * unshuffleBraid S₀ * sigma (n := m + 1) i =
        sigma (n := m + 1) ⟨n₂, by omega⟩ * (g * unshuffleBraid S₀) := by
  let b := (unshufflePerm S₀ (strandSucc (n := m + 1) i) : ℕ)
  have hb_lt : b < n₂ + 1 := hS₂ ▸ (unshufflePerm_lt_card_compl_iff S₀ _).mpr hi2
  obtain ⟨c₂, p₁, hp₁_of, hp₁_b, hp₁_top⟩ :=
    bubble_up_bottom hn (n₂ - b) b (by omega) (unshufflePerm S₀) rfl fun y hy1 hy2 ↦ by
      have hy_not : y ∉ S₀ := (unshufflePerm_lt_card_compl_iff S₀ y).mp (by rw [hS₂]; omega)
      exact (unshufflePerm_lt_iff_of_notMem hi2 hy_not).mp (Fin.lt_def.mpr hy1)
  have ha_ge : n₂ + 1 ≤ (unshufflePerm S₀ (strand (n := m + 1) i) : ℕ) :=
    hS₂ ▸ (card_compl_le_unshufflePerm_iff S₀ _).mpr hi1
  let a := (unshufflePerm S₀ (strand (n := m + 1) i) : ℕ) - (n₂ + 1)
  have ha_bound : n₂ + 1 + a ≤ m := by
    have := (unshufflePerm S₀ (strand (n := m + 1) i)).isLt; omega
  obtain ⟨c₁, q, hq_of, hq1, hq2⟩ := bubble_down_top hn a ha_bound p₁
    (by rw [hp₁_top (strand (n := m + 1) i) (by omega)]; exact Fin.ext (by dsimp only [a]; omega))
    (by rw [hp₁_b]; exact Fin.ext (by dsimp only [b]; omega)) fun y hy1 hy2 ↦ by
      let z := (unshufflePerm S₀)⁻¹ (p₁ y)
      have hz_mem : z ∈ S₀ := by rw [← card_compl_le_unshufflePerm_iff, hS₂]; simp [z]; omega
      have hyz : y = z := p₁.injective (by rw [hp₁_top z (by simp [z]; omega)]; simp [z])
      rw [hyz]; refine (unshufflePerm_lt_iff_of_mem hz_mem hi1).mp (Fin.lt_def.mpr ?_)
      have : (unshufflePerm S₀ z : ℕ) = (p₁ y : ℕ) := by simp [z]
      dsimp only [a] at hy2; omega
  let j₀ : Fin m := ⟨n₂, by omega⟩
  have hq_comm := ofPerm_mul_sigma_eq_sigma_mul_ofPerm (q := q) (i := i) (j₀ := j₀)
    (by rw [hq1]; exact Fin.ext (val_strandSucc (n := m + 1) j₀).symm)
    (by rw [hq2]; exact Fin.ext (val_strand (n := m + 1) j₀).symm)
  have hq_g : BraidGroup.ofPerm q = PaperLib.BraidGroup.congr hn
      (BraidGroup.castAdd n₁ (BraidGroup.strandIncl c₂) * BraidGroup.natAdd (n₂ + 1) c₁) *
      unshuffleBraid S₀ := by
    rw [hq_of, hp₁_of, ← mul_assoc, ← map_mul,
      (BraidGroup.commute_castAdd_strandIncl_natAdd_succ c₂ c₁).symm.eq, unshuffleBraid_def]
  exact ⟨c₁, c₂, by simpa only [hq_g] using hq_comm⟩

end Unshuffle

/-! ### Section 3: Exact Linking Number Identity and Van Buskirk Upper Bounds -/

section LinkingBounds

private theorem toBraid_append_cons_zpow {m : ℕ} (p t v : BraidWord (m + 1)) (j : Fin (m + 1 - 1))
    (ε : ℤˣ) : (p ++ ((j, ε) :: t) ++ v).toBraid =
      p.toBraid * sigma (n := m + 1) j ^ (ε : ℤ) * BraidWord.toBraid (t ++ v) := by
  rw [List.append_assoc, List.cons_append, toBraid_append, toBraid_cons, mul_assoc]

private theorem permHom_append_neg_head {m : ℕ} (p t v : BraidWord (m + 1)) (j : Fin (m + 1 - 1)) :
    permHom (m + 1) ((p ++ ([(j, -1)] : BraidWord (m + 1))) ++ t ++ v).toBraid =
      permHom (m + 1) (p ++ ((j, 1) :: t) ++ v).toBraid := by
  simp only [List.append_assoc, List.cons_append, List.nil_append, toBraid_append, toBraid_cons,
    map_mul, map_zpow, permHom_sigma, transposition_zpow]

private theorem toBraid_append_sq {m : ℕ} (w : BraidWord (m + 1)) (i : Fin m) :
    (w ++ ([(i, 1), (i, 1)] : BraidWord (m + 1))).toBraid =
      w.toBraid * sigma (n := m + 1) i ^ 2 := by
  rw [toBraid_append, toBraid_cons, toBraid_cons, toBraid_nil]; simp [sq]

private theorem isKnot_mul_sigma_sq {m : ℕ} {b : BraidGroup (m + 1)}
    (hk : (⟨m, b⟩ : MarkovBraid).IsKnot) (i : Fin m) :
    (⟨m, b * sigma (n := m + 1) i ^ 2⟩ : MarkovBraid).IsKnot := by
  rw [MarkovBraid.isKnot_iff, MarkovBraid.componentCount_eq_orbitCount, map_mul, map_pow,
    permHom_sigma, show transposition (n := m + 1) i ^ 2 = 1 by rw [sq, transposition_mul_self],
    mul_one, ← MarkovBraid.componentCount_eq_orbitCount ⟨m, b⟩, (MarkovBraid.isKnot_iff _).mp hk]

private theorem flipUnder_cons_pos_of_down {n : ℕ} {j : Fin (n - 1)} {t : BraidWord n}
    {S : Finset (Fin n)} (h : strand j ∉ trackSubset t S ∧ strandSucc j ∈ trackSubset t S) :
    flipUnder ((j, 1) :: t) S = (j, -1) :: flipUnder t S := by
  rw [flipUnder_cons]; dsimp only; rw [ite_eq_right (fun h' ↦ h.1 h'.1), ite_eq_left h]

private theorem flipUnder_cons_pos_of_not_down {n : ℕ} {j : Fin (n - 1)} {t : BraidWord n}
    {S : Finset (Fin n)} (h : ¬ (strand j ∉ trackSubset t S ∧ strandSucc j ∈ trackSubset t S)) :
    flipUnder ((j, 1) :: t) S = (j, 1) :: flipUnder t S := by
  rw [flipUnder_cons]; dsimp only
  by_cases hup : strand j ∈ trackSubset t S ∧ strandSucc j ∉ trackSubset t S
  · rw [ite_eq_left hup]
  · rw [ite_eq_right hup, ite_eq_right h]

private theorem totalLinkingNumber_skein_merge {m : ℕ} (b c : BraidGroup (m + 1)) (i : Fin m)
    (h2 : (⟨m, b * sigma (n := m + 1) i * c⟩ : MarkovBraid).componentCount = 2)
    (h1 : (⟨m, b * c⟩ : MarkovBraid).componentCount = 1) :
    PaperLib.MarkovBraid.totalLinkingNumber ⟨m, b * sigma (n := m + 1) i * c⟩ -
        PaperLib.MarkovBraid.totalLinkingNumber ⟨m, b * (sigma (n := m + 1) i)⁻¹ * c⟩ = 1 := by
  have h2neg : (⟨m, b * (sigma (n := m + 1) i)⁻¹ * c⟩ : MarkovBraid).componentCount = 2 := by
    rw [MarkovBraid.componentCount_eq_orbitCount] at h2 ⊢
    rwa [show permHom (m + 1) (b * (sigma (n := m + 1) i)⁻¹ * c) =
        permHom (m + 1) (b * sigma (n := m + 1) i * c) by
      simp only [map_mul, map_inv, permHom_sigma,
        inv_eq_of_mul_eq_one_right (transposition_mul_self (n := m + 1) i)]]
  have hsk := congrArg (fun p : ℤ[X] ↦ p.coeff 1) (MarkovBraid.conwayPolynomial_skein b c i)
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, PaperLib.MarkovBraid.coeff_one_conwayPolynomial,
    PaperLib.MarkovBraid.coeff_one_conwayPolynomial,
    PaperLib.MarkovBraid.coeff_zero_conwayPolynomial,
    ite_eq_left h2, ite_eq_left h2neg, ite_eq_left h1] at hsk; exact hsk

private theorem componentCount_smooth_eq_one_of_mixed {m : ℕ} (p v : BraidWord (m + 1))
    (k : Fin m) (ε : ℤˣ) {S : Finset (Fin (m + 1))}
    (h2 : (⟨m, (p ++ (((k, ε) :: v) : BraidWord (m + 1))).toBraid⟩ :
      MarkovBraid).componentCount = 2)
    (hcyc : ∀ x y,
      (permHom (m + 1) (p ++ (((k, ε) :: v) : BraidWord (m + 1))).toBraid).SameCycle x y ↔
        (x ∈ S ↔ y ∈ S))
    (hdown : strand (n := m + 1) k ∉ trackSubset v S ∧
      strandSucc (n := m + 1) k ∈ trackSubset v S) :
    (⟨m, (p ++ v).toBraid⟩ : MarkovBraid).componentCount = 1 := by
  set πp := permHom (m + 1) p.toBraid; set πv := permHom (m + 1) v.toBraid
  set s := transposition (n := m + 1) k; set τ := πv * πp
  set πw := permHom (m + 1) (p ++ (((k, ε) :: v) : BraidWord (m + 1))).toBraid
  have hπw : πw = πp * (s * πv) := by
    dsimp only [πw, πp, πv, s]
    rw [toBraid_append, toBraid_cons, map_mul, map_mul, map_zpow, permHom_sigma, transposition_zpow]
  have hmemA (x : Fin (m + 1)) : x ∈ trackSubset v S ↔ πp (s x) ∈ S := by
    have hinv := (hcyc (πw (πv⁻¹ x)) (πv⁻¹ x)).mp (sameCycle_apply_left.mpr (SameCycle.refl _ _))
    rw [mem_trackSubset_iff, ← hinv, hπw, Perm.mul_apply, Perm.mul_apply]; simp
  have hk1 : πp (strandSucc (n := m + 1) k) ∉ S :=
    transposition_apply_strand (n := m + 1) k ▸ (hmemA _).not.mp hdown.1
  have hk2 : πp (strand (n := m + 1) k) ∈ S :=
    transposition_apply_strandSucc (n := m + 1) k ▸ (hmemA _).mp hdown.2
  have hconj_w : πp * (s * τ) * πp⁻¹ = πw := by rw [hπw]; dsimp only [τ]; group
  have hnot_sc : ¬ (s * τ).SameCycle (strand (n := m + 1) k) (strandSucc (n := m + 1) k) := fun h ↦
    hk1 ((hcyc _ _).mp (hconj_w ▸ h.map fun z ↦ by simp [Perm.mul_apply]) |>.mp hk2)
  have horb_w : orbitCount (s * τ) = 2 := by
    rw [← orbitCount_conj πp, hconj_w]
    simpa only [MarkovBraid.componentCount_eq_orbitCount] using h2
  have hmerge : orbitCount (s * (s * τ)) + 1 = orbitCount (s * τ) := by
    have hs : s = Equiv.swap (strand (n := m + 1) k) (strandSucc (n := m + 1) k) :=
      transposition_eq_swap (n := m + 1) k
    rw [hs] at hnot_sc ⊢; exact orbitCount_swap_mul_add_one_of_not_sameCycle hnot_sc
  rw [← mul_assoc, transposition_mul_self, one_mul, horb_w] at hmerge
  rw [MarkovBraid.componentCount_eq_orbitCount, show permHom (m + 1) (p ++ v).toBraid =
    πp * τ * πp⁻¹ by rw [toBraid_append, map_mul]; dsimp only [τ, πp, πv]; group,
    orbitCount_conj]; omega

private theorem totalLinkingNumber_disjointUnion_of_isKnot {n₁ n₂ : ℕ}
    {w₂ : BraidWord (n₂ + 1)} {w₁ : BraidWord (n₁ + 1)}
    (hk₂ : (⟨n₂, w₂.toBraid⟩ : MarkovBraid).IsKnot)
    (hk₁ : (⟨n₁, w₁.toBraid⟩ : MarkovBraid).IsKnot) :
    PaperLib.MarkovBraid.totalLinkingNumber
      ((⟨n₂, w₂.toBraid⟩ : MarkovBraid).disjointUnion ⟨n₁, w₁.toBraid⟩) = 0 := by
  have hnot : ¬ (w₂.disjointUnion w₁).UsesAllLevels := by
    intro hu; obtain ⟨x, hx, hlev⟩ := usesAllLevels_iff.mp hu ⟨n₂, by omega⟩
    rw [disjointUnion_def, connectedSum_def, strandIncl_def] at hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      have hv := congrArg Fin.val hlev; simp at hv; have := z.1.isLt; omega
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp h; have hv := congrArg Fin.val hlev; simp at hv; omega
  have hc1 := PaperLib.MarkovBraid.coeff_one_conwayPolynomial
    ((⟨n₂, w₂.toBraid⟩ : MarkovBraid).disjointUnion ⟨n₁, w₁.toBraid⟩)
  rw [ite_eq_left (by rw [MarkovBraid.componentCount_disjointUnion,
      (MarkovBraid.isKnot_iff _).mp hk₂, (MarkovBraid.isKnot_iff _).mp hk₁]),
    MarkovBraid.disjointUnion_mk, ← toBraid_disjointUnion, MarkovBraid.conwayPolynomial_mk,
    conwayPolynomial_eq_zero_of_not_usesAllLevels hnot, Polynomial.coeff_zero] at hc1
  rw [MarkovBraid.disjointUnion_mk, ← toBraid_disjointUnion]; exact hc1.symm

private theorem totalLinkingNumber_sub_flipUnder_aux {m : ℕ} (S : Finset (Fin (m + 1))) :
    ∀ (u p v : BraidWord (m + 1)), u.IsPositive →
      (⟨m, (p ++ u ++ v).toBraid⟩ : MarkovBraid).componentCount = 2 →
      (∀ x y, (permHom (m + 1) (p ++ u ++ v).toBraid).SameCycle x y ↔ (x ∈ S ↔ y ∈ S)) →
      PaperLib.MarkovBraid.totalLinkingNumber ⟨m, (p ++ u ++ v).toBraid⟩ -
          PaperLib.MarkovBraid.totalLinkingNumber
            ⟨m, (p ++ flipUnder u (trackSubset v S) ++ v).toBraid⟩ =
        (mixedDownCount u (trackSubset v S) : ℤ) := by
  intro u; induction u with
  | nil => intro p v _ _ _; rw [flipUnder_def, mixedDownCount_def, mixedUpCount_def]; simp
  | cons x t ih =>
    intro p v hu h2 hcyc; rcases x with ⟨j, ε⟩
    have hε : ε = 1 := isPositive_iff.mp hu (j, ε) List.mem_cons_self; subst hε
    have ht : BraidWord.IsPositive t :=
      isPositive_iff.mpr fun y hy ↦ isPositive_iff.mp hu y (List.mem_cons_of_mem _ hy)
    have hshift : p ++ ((j, 1) :: t) ++ v = (p ++ [(j, 1)]) ++ t ++ v := by simp [List.append_assoc]
    by_cases hdown : strand j ∉ trackSubset t (trackSubset v S) ∧
        strandSucc j ∈ trackSubset t (trackSubset v S)
    · have hsmooth := componentCount_smooth_eq_one_of_mixed p (t ++ v) j 1
        (by simpa [List.append_assoc] using h2) (by simpa [List.append_assoc] using hcyc)
        ((trackSubset_append t v S).symm ▸ hdown)
      have hstep : PaperLib.MarkovBraid.totalLinkingNumber ⟨m, (p ++ ((j, 1) :: t) ++ v).toBraid⟩ -
          PaperLib.MarkovBraid.totalLinkingNumber ⟨m, (p ++ ((j, -1) :: t) ++ v).toBraid⟩ = 1 := by
        have hpos := toBraid_append_cons_zpow p t v j 1
        have hneg := toBraid_append_cons_zpow p t v j (-1)
        simp only [Units.val_one, zpow_one, Units.val_neg, zpow_neg_one] at hpos hneg
        rw [hpos, hneg]
        exact totalLinkingNumber_skein_merge p.toBraid (BraidWord.toBraid (t ++ v)) j
          (by rwa [← hpos]) (by rwa [← toBraid_append])
      have hperm_neg := permHom_append_neg_head p t v j
      have hih := ih (p ++ [(j, -1)]) v ht (by
        rw [MarkovBraid.componentCount_eq_orbitCount, hperm_neg]
        simpa only [MarkovBraid.componentCount_eq_orbitCount] using h2)
        (by rw [hperm_neg]; exact hcyc)
      rw [show (p ++ [(j, -1)]) ++ t ++ v = p ++ ((j, -1) :: t) ++ v by simp [List.append_assoc]]
        at hih
      rw [show p ++ flipUnder ((j, 1) :: t) (trackSubset v S) ++ v =
        (p ++ [(j, -1)]) ++ flipUnder t (trackSubset v S) ++ v by
        rw [flipUnder_cons_pos_of_down hdown]; simp [List.append_assoc], mixedDownCount_cons]
      dsimp only; rw [ite_eq_left hdown]; push_cast; omega
    · rw [hshift, show p ++ flipUnder ((j, 1) :: t) (trackSubset v S) ++ v =
        (p ++ [(j, 1)]) ++ flipUnder t (trackSubset v S) ++ v by
        rw [flipUnder_cons_pos_of_not_down hdown]; simp [List.append_assoc], mixedDownCount_cons]
      dsimp only; rw [ite_eq_right hdown, zero_add]
      exact ih (p ++ [(j, 1)]) v ht (hshift ▸ h2) (hshift ▸ hcyc)

/-- **Exact linking number of a positive two-component braid link**: for a positive braid word
`w : BraidWord (m + 1)` whose strand permutation has two cycles `S` and `Sᶜ`, the total linking
number equals `mixedDownCount w S`. -/
theorem IsPositive.totalLinkingNumber_eq_mixedDownCount {m : ℕ} {w : BraidWord (m + 1)}
    (hw : w.IsPositive) {S : Finset (Fin (m + 1))} (hSne : S.Nonempty) (hScne : Sᶜ.Nonempty)
    (hcyc : ∀ x y, (permHom (m + 1) w.toBraid).SameCycle x y ↔ (x ∈ S ↔ y ∈ S)) :
    PaperLib.MarkovBraid.totalLinkingNumber ⟨m, w.toBraid⟩ = (mixedDownCount w S : ℤ) := by
  obtain ⟨n₁, hS₁⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hSne).ne'
  obtain ⟨n₂, hS₂⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hScne).ne'
  have hn : (n₂ + 1) + n₁ + 1 = m + 1 := by have := card_compl_add_card_fin S; omega
  have hinvS : trackSubset w S = S := (trackSubset_eq_self_iff w S).mpr fun x ↦
    (hcyc (permHom (m + 1) w.toBraid x) x).mp (sameCycle_apply_left.mpr (SameCycle.refl _ _))
  have hk₁ := isKnot_extractSub hS₁ hinvS fun x hx y hy ↦ (hcyc x y).mpr (by simp [hx, hy])
  have hk₂ := isKnot_extractSub hS₂ (by rw [trackSubset_compl, hinvS]) fun x hx y hy ↦
    (hcyc x y).mpr (by simp [Finset.mem_compl.mp hx, Finset.mem_compl.mp hy])
  have hsplit := unshuffleBraid_mul_flipUnder w S hS₁ hS₂ hn; rw [hinvS] at hsplit
  have hmeq : MarkovEquiv ⟨m, (flipUnder w S).toBraid⟩
      ((⟨n₂, (BraidWord.extractSub w Sᶜ hS₂).toBraid⟩ : MarkovBraid).disjointUnion
        ⟨n₁, (BraidWord.extractSub w S hS₁).toBraid⟩) := by
    have hm1 := (IsMarkovMove.conj (flipUnder w S).toBraid (unshuffleBraid S)).markovEquiv.symm
    rwa [show unshuffleBraid S * (flipUnder w S).toBraid * (unshuffleBraid S)⁻¹ =
      PaperLib.BraidGroup.congr hn (BraidGroup.castAdd n₁ (BraidGroup.strandIncl
        (BraidWord.extractSub w Sᶜ hS₂).toBraid) *
        BraidGroup.natAdd (n₂ + 1) (BraidWord.extractSub w S hS₁).toBraid) by
      rw [hsplit, mul_inv_cancel_right],
      ← PaperLib.MarkovBraid.congr (by omega : (n₂ + 1) + n₁ = m) _,
      ← MarkovBraid.disjointUnion_mk] at hm1
  have h2 : (⟨m, w.toBraid⟩ : MarkovBraid).componentCount = 2 := by
    rw [MarkovBraid.componentCount_eq_orbitCount, ← permHom_flipUnder w S,
      ← MarkovBraid.componentCount_eq_orbitCount ⟨m, (flipUnder w S).toBraid⟩,
      hmeq.componentCount_eq, MarkovBraid.componentCount_disjointUnion,
      (MarkovBraid.isKnot_iff _).mp hk₂, (MarkovBraid.isKnot_iff _).mp hk₁]
  have htele := totalLinkingNumber_sub_flipUnder_aux S w [] [] hw
    (by simpa using h2) (by simpa using hcyc)
  simp only [List.nil_append, List.append_nil, trackSubset_nil] at htele
  rwa [PaperLib.MarkovEquiv.totalLinkingNumber_eq hmeq,
    totalLinkingNumber_disjointUnion_of_isKnot hk₂ hk₁, sub_zero] at htele

private theorem mul_sigma_two_cycles {m : ℕ} {α : BraidWord (m + 1)}
    (hk : (⟨m, α.toBraid⟩ : MarkovBraid).IsKnot) (i : Fin m) :
    let L : BraidWord (m + 1) := α ++ ([(i, 1)] : BraidWord (m + 1))
    let S₀ : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun x ↦ (permHom (m + 1) L.toBraid).SameCycle (strand (n := m + 1) i) x
    strand (n := m + 1) i ∈ S₀ ∧ strandSucc (n := m + 1) i ∉ S₀ ∧
      (∀ x y, (permHom (m + 1) L.toBraid).SameCycle x y ↔ (x ∈ S₀ ↔ y ∈ S₀)) := by
  classical
  intro L S₀; set π := permHom (m + 1) α.toBraid; set s := transposition (n := m + 1) i
  have hL : permHom (m + 1) L.toBraid = π * s := by
    dsimp only [L, π, s]; rw [toBraid_append, toBraid_cons, toBraid_nil]; simp
  have h1 : orbitCount π = 1 := by
    rw [← MarkovBraid.componentCount_eq_orbitCount ⟨m, α.toBraid⟩, (MarkovBraid.isKnot_iff _).mp hk]
  have hall : ∀ x y, π.SameCycle x y := orbitCount_le_one_iff.mp h1.le
  have h2 : orbitCount (π * s) = 2 := by
    rw [show s = Equiv.swap (strand (n := m + 1) i) (strandSucc (n := m + 1) i) from
      transposition_eq_swap (n := m + 1) i,
      orbitCount_mul_swap_of_sameCycle (strand_ne_strandSucc (n := m + 1) i) (hall _ _), h1]
  have hnot : ¬ (π * s).SameCycle (strand (n := m + 1) i) (strandSucc (n := m + 1) i) := fun hsc ↦
    by
    have hconj : (s * π).SameCycle (s (strand (n := m + 1) i)) (s (strandSucc (n := m + 1) i)) := by
      rw [show s * π = s * (π * s) * s⁻¹ by
        rw [inv_eq_of_mul_eq_one_right (transposition_mul_self (n := m + 1) i)]
        dsimp only [s]; rw [mul_assoc, mul_assoc, transposition_mul_self, mul_one]]
      exact hsc.map fun z ↦ by simp [Perm.mul_apply]
    rw [transposition_apply_strand, transposition_apply_strandSucc,
      show s = Equiv.swap (strand (n := m + 1) i) (strandSucc (n := m + 1) i) from
        transposition_eq_swap (n := m + 1) i] at hconj
    exact not_sameCycle_swap_mul_of_ne_of_sameCycle (strand_ne_strandSucc (n := m + 1) i)
      (hall _ _) hconj.symm
  refine ⟨by simp [S₀, SameCycle.refl], by simp [S₀, hL, hnot], fun x y ↦ ?_⟩
  rw [hL]; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, hL]
  refine ⟨fun hxy ↦ ⟨fun hx ↦ hx.trans hxy, fun hy ↦ hy.trans hxy.symm⟩, fun hiff ↦ ?_⟩
  have htwo (z : Fin (m + 1)) : (π * s).SameCycle (strand (n := m + 1) i) z ∨
      (π * s).SameCycle (strandSucc (n := m + 1) i) z := by
    let _ := Fintype.ofFinite (Quotient (SameCycle.setoid (π * s)))
    have hpair : ({Quotient.mk (SameCycle.setoid (π * s)) (strand (n := m + 1) i),
        Quotient.mk _ (strandSucc (n := m + 1) i)} : Finset _) = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        rw [Finset.card_pair (fun h ↦ hnot (Quotient.exact h)), ← Nat.card_eq_fintype_card,
          ← orbitCount_def, h2])
    rcases Finset.mem_insert.mp (hpair.symm ▸ Finset.mem_univ (Quotient.mk _ z)) with h | h
    · exact Or.inl (Quotient.exact h.symm)
    · exact Or.inr (Quotient.exact (Finset.mem_singleton.mp h).symm)
  by_cases hx : (π * s).SameCycle (strand (n := m + 1) i) x
  · exact hx.symm.trans (hiff.mp hx)
  · exact ((htwo x).resolve_left hx).symm.trans ((htwo y).resolve_left (mt hiff.mpr hx))

private theorem positive_mul_sigma_setup {m : ℕ} {α : BraidWord (m + 1)} (hα : α.IsPositive)
    (hk : (⟨m, α.toBraid⟩ : MarkovBraid).IsKnot) (i : Fin m) :
    ∃ (L : BraidWord (m + 1)) (S₀ : Finset (Fin (m + 1))) (n₁ n₂ : ℕ)
      (hS₁ : #S₀ = n₁ + 1) (hS₂ : #S₀ᶜ = n₂ + 1),
      L = α ++ ([(i, 1)] : BraidWord (m + 1)) ∧ (n₂ + 1) + n₁ = m ∧ L.IsPositive ∧
      strand (n := m + 1) i ∈ S₀ ∧ strandSucc (n := m + 1) i ∉ S₀ ∧ trackSubset L S₀ = S₀ ∧
      (⟨n₁, (extractSub L S₀ hS₁).toBraid⟩ : MarkovBraid).IsKnot ∧
      (⟨n₂, (extractSub L S₀ᶜ hS₂).toBraid⟩ : MarkovBraid).IsKnot ∧
      PaperLib.MarkovBraid.totalLinkingNumber ⟨m, α.toBraid * sigma (n := m + 1) i⟩ =
        (mixedDownCount L S₀ : ℤ) := by
  let L : BraidWord (m + 1) := α ++ ([(i, 1)] : BraidWord (m + 1))
  let S₀ : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun x ↦ (permHom (m + 1) L.toBraid).SameCycle (strand (n := m + 1) i) x
  obtain ⟨hi1, hi2, hcyc⟩ := mul_sigma_two_cycles hk i
  have hLpos : L.IsPositive := isPositive_iff.mpr fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    exacts [isPositive_iff.mp hα x h, List.mem_singleton.mp h ▸ rfl]
  have hLto : L.toBraid = α.toBraid * sigma (n := m + 1) i := by
    dsimp only [L]; rw [toBraid_append, toBraid_cons, toBraid_nil]; simp
  obtain ⟨n₁, hS₁⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_pos.mpr ⟨strand (n := m + 1) i, hi1⟩).ne'
  obtain ⟨n₂, hS₂⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_pos.mpr ⟨strandSucc (n := m + 1) i, Finset.mem_compl.mpr hi2⟩).ne'
  have hstr : (n₂ + 1) + n₁ = m := by
    have := card_compl_add_card_fin S₀; rw [hS₁, hS₂] at this; omega
  have hinvS : trackSubset L S₀ = S₀ := trackSubset_filter_sameCycle L (strand (n := m + 1) i)
  have hk₁ := isKnot_extractSub hS₁ hinvS fun x hx y hy ↦ (hcyc x y).mpr ⟨fun _ ↦ hy, fun _ ↦ hx⟩
  have hk₂ := isKnot_extractSub hS₂ (by rw [trackSubset_compl, hinvS]) fun x hx y hy ↦
    (hcyc x y).mpr ⟨fun h ↦ absurd h (Finset.mem_compl.mp hx),
      fun h ↦ absurd h (Finset.mem_compl.mp hy)⟩
  have hlk := hLpos.totalLinkingNumber_eq_mixedDownCount ⟨strand (n := m + 1) i, hi1⟩
    ⟨strandSucc (n := m + 1) i, Finset.mem_compl.mpr hi2⟩ hcyc
  exact ⟨L, S₀, n₁, n₂, hS₁, hS₂, rfl, hstr, hLpos, hi1, hi2, hinvS, hk₁, hk₂, hLto ▸ hlk⟩

/-- **Positivity of the linking number**: for any positive braid word `α` closing to a knot and
any generator index `i`, the two-component positive link `α · σᵢ` has total linking number at
least `1`. -/
theorem IsPositive.one_le_totalLinkingNumber_mul_sigma {m : ℕ} {α : BraidWord (m + 1)}
    (hα : α.IsPositive) (hk : (⟨m, α.toBraid⟩ : MarkovBraid).IsKnot) (i : Fin m) :
    1 ≤ PaperLib.MarkovBraid.totalLinkingNumber ⟨m, α.toBraid * sigma (n := m + 1) i⟩ := by
  obtain ⟨L, S₀, _, _, _, _, hL, _, _, hi1, hi2, hinvS, _, _, hlk⟩ :=
    positive_mul_sigma_setup hα hk i
  have hup : 1 ≤ mixedUpCount L S₀ := by
    rw [hL, mixedUpCount_append, mixedUpCount_cons, mixedUpCount_nil, trackSubset_nil]
    dsimp only; rw [ite_eq_left ⟨hi1, hi2⟩]; omega
  rw [hlk, ← mixedUpCount_eq_mixedDownCount hinvS]; exact Int.ofNat_le.mpr hup

/-- **Van Buskirk linking upper bound**: for any positive braid word `α` closing to a knot and any
generator index `i`, the total linking number of `α · σᵢ` is bounded above by the braided Seifert
genus of `α · σᵢ²`. -/
theorem IsPositive.totalLinkingNumber_mul_sigma_le_braidSeifertGenus {m : ℕ}
    {α : BraidWord (m + 1)} (hα : α.IsPositive)
    (hk : (⟨m, α.toBraid⟩ : MarkovBraid).IsKnot) (i : Fin m) :
    PaperLib.MarkovBraid.totalLinkingNumber ⟨m, α.toBraid * sigma (n := m + 1) i⟩ ≤
      PaperLib.MarkovBraid.braidSeifertGenus ⟨m, α.toBraid * sigma (n := m + 1) i ^ 2⟩ := by
  obtain ⟨L, S₀, n₁, n₂, hS₁, hS₂, hL, hstr, _, _, _, hinvS, hk₁, hk₂, hlk⟩ :=
    positive_mul_sigma_setup hα hk i
  have hlen₁ := (PaperLib.BraidWord.le_length_and_even_length_sub_of_isKnot hk₁).1
  have hlen₂ := (PaperLib.BraidWord.le_length_and_even_length_sub_of_isKnot hk₂).1
  have hpart := length_extractSub_add_mixed L S₀ hS₁ hS₂
  have hbal := mixedUpCount_eq_mixedDownCount hinvS
  let β : BraidWord (m + 1) := α ++ ([(i, 1), (i, 1)] : BraidWord (m + 1))
  have hβpos : β.IsPositive := isPositive_iff.mpr fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · exact isPositive_iff.mp hα x h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl
  have hβto : β.toBraid = α.toBraid * sigma (n := m + 1) i ^ 2 := toBraid_append_sq α i
  have hgen := PaperLib.BraidWord.IsPositive.two_mul_braidSeifertGenus_eq_sub hβpos
    (hβto.symm ▸ isKnot_mul_sigma_sq hk i)
  have hLlen : L.length = α.length + 1 := by simp [hL]
  have hβlen : β.length = α.length + 2 := by simp [β]
  rw [hlk, ← hβto]; exact Int.ofNat_le.mpr (by omega)

end LinkingBounds

/-! ### Section 4: Telescoping Casson Bound and Positive Braid Unshuffle Splitting -/

section UnshuffleSplitting

/-- Exact closed form `∑ r < ℓ, ⌊r / 2⌋ = ⌊ℓ / 2⌋ ⌊(ℓ - 1) / 2⌋`. -/
theorem sum_range_div_two (ℓ : ℕ) :
    ∑ r ∈ Finset.range ℓ, (r / 2) = (ℓ / 2) * ((ℓ - 1) / 2) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.sum_range_succ, ih]; rcases Nat.even_or_odd ℓ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases k with _ | k
      · simp
      · rw [show (k + 1 + (k + 1) + 1) / 2 = k + 1 by omega,
          show (k + 1 + (k + 1) + 1 - 1) / 2 = k + 1 by omega,
          show (k + 1 + (k + 1)) / 2 = k + 1 by omega,
          show (k + 1 + (k + 1) - 1) / 2 = k by omega]; ring
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 + 1 - 1) / 2 = k by omega,
        show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 - 1) / 2 = k by omega]; ring

/-- Quadratic upper bound `4 * ∑ r < ℓ, ⌊r / 2⌋ ≤ ℓ²`. -/
theorem four_mul_sum_range_div_two_le (ℓ : ℕ) :
    4 * (∑ r ∈ Finset.range ℓ, (r / 2)) ≤ ℓ * ℓ := by
  rw [sum_range_div_two]
  calc 4 * ((ℓ / 2) * ((ℓ - 1) / 2)) = (2 * (ℓ / 2)) * (2 * ((ℓ - 1) / 2)) := by ring
    _ ≤ ℓ * ℓ := Nat.mul_le_mul (by omega) (by omega)

private theorem componentCount_smooth_knot_eq_two {m : ℕ} (p v : BraidWord (m + 1))
    (k : Fin m) (ε : ℤˣ)
    (hk : (⟨m, (p ++ (((k, ε) :: v) : BraidWord (m + 1))).toBraid⟩ : MarkovBraid).IsKnot) :
    (⟨m, (p ++ v).toBraid⟩ : MarkovBraid).componentCount = 2 := by
  set πp := permHom (m + 1) p.toBraid; set πv := permHom (m + 1) v.toBraid
  set s := transposition (n := m + 1) k; set τ := πv * πp
  have h1 : orbitCount (s * τ) = 1 := by
    rw [← orbitCount_conj πp, show πp * (s * τ) * πp⁻¹ =
      permHom (m + 1) (p ++ (((k, ε) :: v) : BraidWord (m + 1))).toBraid by
      rw [toBraid_append, toBraid_cons, map_mul, map_mul, map_zpow, permHom_sigma,
        transposition_zpow]; dsimp only [τ, πp, πv, s]; group]
    simpa only [MarkovBraid.componentCount_eq_orbitCount] using (MarkovBraid.isKnot_iff _).mp hk
  rw [MarkovBraid.componentCount_eq_orbitCount, show permHom (m + 1) (p ++ v).toBraid =
      πp * τ * πp⁻¹ by rw [toBraid_append, map_mul]; dsimp only [τ, πp, πv]; group,
    orbitCount_conj,
    show τ = Equiv.swap (strand (n := m + 1) k) (strandSucc (n := m + 1) k) * (s * τ) by
      rw [← transposition_eq_swap (n := m + 1) k, ← mul_assoc, transposition_mul_self, one_mul],
    orbitCount_swap_mul_of_sameCycle (strand_ne_strandSucc (n := m + 1) k)
      (orbitCount_le_one_iff.mp h1.le _ _), h1]

private theorem cassonInvariant_flipUnder_sub_le_aux {m : ℕ} (T : Finset (Fin (m + 1))) :
    ∀ (u p v : BraidWord (m + 1)), u.IsPositive →
      (⟨m, (p ++ u ++ v).toBraid⟩ : MarkovBraid).IsKnot →
      let c := p.countP (fun x ↦ decide (x.2 = -1)) + v.countP (fun x ↦ decide (x.2 = -1))
      PaperLib.MarkovBraid.cassonInvariant ⟨m, (p ++ flipUnder u T ++ v).toBraid⟩ -
          ((∑ r ∈ Finset.range (mixedDownCount u T), ((c + r) / 2 : ℕ) : ℕ) : ℤ) ≤
        PaperLib.MarkovBraid.cassonInvariant ⟨m, (p ++ u ++ v).toBraid⟩ := by
  intro u; induction u with
  | nil => intro p v _ _; rw [flipUnder_def, mixedDownCount_def, mixedUpCount_def]; simp
  | cons x t ih =>
    intro p v hu hk; rcases x with ⟨j, ε⟩
    have hε : ε = 1 := isPositive_iff.mp hu (j, ε) List.mem_cons_self; subst hε
    have ht : BraidWord.IsPositive t :=
      isPositive_iff.mpr fun y hy ↦ isPositive_iff.mp hu y (List.mem_cons_of_mem _ hy)
    set c := p.countP (fun x ↦ decide (x.2 = -1)) + v.countP (fun x ↦ decide (x.2 = -1))
    have hshift : p ++ ((j, 1) :: t) ++ v = (p ++ [(j, 1)]) ++ t ++ v := by simp [List.append_assoc]
    by_cases hdown : strand j ∉ trackSubset t T ∧ strandSucc j ∈ trackSubset t T
    · have hsmooth := componentCount_smooth_knot_eq_two p (t ++ v) j 1
        (by simpa [List.append_assoc] using hk)
      have hsk : PaperLib.MarkovBraid.cassonInvariant ⟨m, (p ++ ((j, 1) :: t) ++ v).toBraid⟩ -
          PaperLib.MarkovBraid.cassonInvariant ⟨m, (p ++ ((j, -1) :: t) ++ v).toBraid⟩ =
          PaperLib.MarkovBraid.totalLinkingNumber
            ⟨m, (p ++ (t ++ v : BraidWord (m + 1))).toBraid⟩ := by
        have hpos := toBraid_append_cons_zpow p t v j 1
        have hneg := toBraid_append_cons_zpow p t v j (-1)
        simp only [Units.val_one, zpow_one, Units.val_neg, zpow_neg_one] at hpos hneg
        rw [hpos, hneg]; conv_rhs => rw [toBraid_append]
        exact PaperLib.MarkovBraid.cassonInvariant_skein p.toBraid (BraidWord.toBraid (t ++ v)) j
          (by rwa [← toBraid_append])
      have hlk_ge : -((c / 2 : ℕ) : ℤ) ≤
          PaperLib.MarkovBraid.totalLinkingNumber
            ⟨m, (p ++ (t ++ v : BraidWord (m + 1))).toBraid⟩ := by
        have ht0 : t.countP (fun x ↦ decide (x.2 = -1)) = 0 := List.countP_eq_zero.mpr fun y hy hd ↦
          by have := isPositive_iff.mp ht y hy; have := of_decide_eq_true hd; simp_all
        simpa only [List.countP_append, ht0, zero_add] using
          PaperLib.BraidWord.neg_div_two_le_totalLinkingNumber (p ++ (t ++ v : BraidWord (m + 1)))
      have hk' : (⟨m, ((p ++ [(j, -1)]) ++ t ++ v).toBraid⟩ : MarkovBraid).IsKnot := by
        rw [MarkovBraid.isKnot_iff, MarkovBraid.componentCount_eq_orbitCount,
          permHom_append_neg_head p t v j]
        simpa only [MarkovBraid.componentCount_eq_orbitCount] using (MarkovBraid.isKnot_iff _).mp hk
      have hih := ih (p ++ [(j, -1)]) v ht hk'; dsimp only at hih
      rw [show (p ++ ([(j, -1)] : BraidWord (m + 1))).countP (fun x ↦ decide (x.2 = -1)) +
          v.countP (fun x ↦ decide (x.2 = -1)) = c + 1 by
          rw [List.countP_append]; dsimp only [c]; simp; omega,
        show (p ++ [(j, -1)]) ++ t ++ v = p ++ ((j, -1) :: t) ++ v by simp [List.append_assoc]]
        at hih
      have hsum_eq : ∑ r ∈ Finset.range (mixedDownCount t T + 1), ((c + r) / 2) =
          (c / 2) + ∑ r ∈ Finset.range (mixedDownCount t T), ((c + 1 + r) / 2) := by
        rw [Finset.sum_range_succ', add_comm]
        congr 1; exact Finset.sum_congr rfl fun r _ ↦ by congr 1; omega
      dsimp only
      rw [show p ++ flipUnder ((j, 1) :: t) T ++ v = (p ++ [(j, -1)]) ++ flipUnder t T ++ v by
        rw [flipUnder_cons_pos_of_down hdown]; simp [List.append_assoc],
        show mixedDownCount ((j, 1) :: t) T = mixedDownCount t T + 1 by
          rw [mixedDownCount_cons]; dsimp only; rw [ite_eq_left hdown]; omega,
        hsum_eq, Nat.cast_add]; omega
    · have hih := ih (p ++ [(j, 1)]) v ht (hshift ▸ hk); dsimp only at hih ⊢
      rw [show (p ++ ([(j, 1)] : BraidWord (m + 1))).countP (fun x ↦ decide (x.2 = -1)) +
          v.countP (fun x ↦ decide (x.2 = -1)) = c by
          rw [List.countP_append]; dsimp only [c]; simp] at hih
      rw [hshift, show p ++ flipUnder ((j, 1) :: t) T ++ v =
        (p ++ [(j, 1)]) ++ flipUnder t T ++ v by
        rw [flipUnder_cons_pos_of_not_down hdown]; simp [List.append_assoc], mixedDownCount_cons]
      dsimp only; rw [ite_eq_right hdown, zero_add]; exact hih

private theorem conj_disjointUnion_blocks {n₁ n₂ : ℕ} (c₁ w₁ : BraidGroup (n₁ + 1))
    (c₂ w₂ : BraidGroup (n₂ + 1)) :
    (BraidGroup.castAdd n₁ (BraidGroup.strandIncl c₂) * BraidGroup.natAdd (n₂ + 1) c₁) *
      (BraidGroup.castAdd n₁ (BraidGroup.strandIncl w₂) * BraidGroup.natAdd (n₂ + 1) w₁) *
      (BraidGroup.castAdd n₁ (BraidGroup.strandIncl c₂) * BraidGroup.natAdd (n₂ + 1) c₁)⁻¹ =
    BraidGroup.castAdd n₁ (BraidGroup.strandIncl (c₂ * w₂ * c₂⁻¹)) *
      BraidGroup.natAdd (n₂ + 1) (c₁ * w₁ * c₁⁻¹) := by
  calc _ = BraidGroup.castAdd n₁ (BraidGroup.strandIncl c₂) *
          (BraidGroup.natAdd (n₂ + 1) c₁ * BraidGroup.castAdd n₁ (BraidGroup.strandIncl w₂)) *
          BraidGroup.natAdd (n₂ + 1) w₁ * (BraidGroup.natAdd (n₂ + 1) c₁)⁻¹ *
          (BraidGroup.castAdd n₁ (BraidGroup.strandIncl c₂))⁻¹ := by group
    _ = BraidGroup.castAdd n₁ (BraidGroup.strandIncl c₂) *
        BraidGroup.castAdd n₁ (BraidGroup.strandIncl w₂) *
        (BraidGroup.natAdd (n₂ + 1) (c₁ * w₁ * c₁⁻¹) *
          BraidGroup.castAdd n₁ (BraidGroup.strandIncl c₂⁻¹)) := by
        rw [(BraidGroup.commute_castAdd_strandIncl_natAdd_succ w₂ c₁).symm.eq]
        simp only [map_mul, map_inv, mul_assoc]
    _ = _ := by
        rw [(BraidGroup.commute_castAdd_strandIncl_natAdd_succ c₂⁻¹ _).symm.eq]
        simp only [map_mul, map_inv, mul_assoc]

private theorem cassonInvariant_disjointUnion_mul_bridge {n₁ n₂ : ℕ}
    {w₁ : BraidWord (n₁ + 1)} {w₂ : BraidWord (n₂ + 1)}
    (hk₁ : (⟨n₁, w₁.toBraid⟩ : MarkovBraid).IsKnot)
    (hk₂ : (⟨n₂, w₂.toBraid⟩ : MarkovBraid).IsKnot)
    (c₁ : BraidGroup (n₁ + 1)) (c₂ : BraidGroup (n₂ + 1)) :
    PaperLib.MarkovBraid.cassonInvariant ⟨(n₂ + 1) + n₁,
        (BraidGroup.castAdd n₁ (BraidGroup.strandIncl (c₂ * w₂.toBraid * c₂⁻¹)) *
          BraidGroup.natAdd (n₂ + 1) (c₁ * w₁.toBraid * c₁⁻¹)) *
        sigma (n := (n₂ + 1) + n₁ + 1) ⟨n₂, by omega⟩⟩ =
      PaperLib.MarkovBraid.cassonInvariant ⟨n₂ + n₁, (w₂.connectedSum w₁).toBraid⟩ := by
  set b₁ := c₁ * w₁.toBraid * c₁⁻¹; set b₂ := c₂ * w₂.toBraid * c₂⁻¹
  have hconj_cs : MarkovEquiv
      ⟨(n₂ + 1) + n₁, (BraidGroup.castAdd n₁ (BraidGroup.strandIncl b₂) *
        BraidGroup.natAdd (n₂ + 1) b₁) * sigma (n := (n₂ + 1) + n₁ + 1) ⟨n₂, by omega⟩⟩
      ((⟨n₂ + 1, BraidGroup.strandIncl b₂ * sigma (n := n₂ + 2) (Fin.last n₂)⟩ :
        MarkovBraid).connectedSum ⟨n₁, b₁⟩) := by
    have hm_c := (IsMarkovMove.conj
      ((BraidGroup.castAdd n₁ (BraidGroup.strandIncl b₂) * BraidGroup.natAdd (n₂ + 1) b₁) *
        sigma (n := (n₂ + 1) + n₁ + 1) ⟨n₂, by omega⟩)
      (BraidGroup.natAdd (n₂ + 1) b₁)⁻¹).markovEquiv.symm
    rw [show (BraidGroup.natAdd (n₂ + 1) b₁)⁻¹ *
        ((BraidGroup.castAdd n₁ (BraidGroup.strandIncl b₂) * BraidGroup.natAdd (n₂ + 1) b₁) *
          sigma (n := (n₂ + 1) + n₁ + 1) ⟨n₂, by omega⟩) *
        ((BraidGroup.natAdd (n₂ + 1) b₁)⁻¹)⁻¹ =
        BraidGroup.castAdd n₁ (BraidGroup.strandIncl b₂ * sigma (n := n₂ + 2) (Fin.last n₂)) *
          BraidGroup.natAdd (n₂ + 1) b₁ by
      rw [inv_inv, map_mul (BraidGroup.castAdd n₁), BraidGroup.castAdd_sigma,
        show Fin.castAdd n₁ (Fin.last n₂) = (⟨n₂, by omega⟩ : Fin ((n₂ + 1) + n₁)) from
          Fin.ext (by simp), (BraidGroup.commute_castAdd_strandIncl_natAdd_succ b₂ b₁).eq]; group]
      at hm_c
    simpa only [MarkovBraid.connectedSum_mk] using hm_c
  have hmeq_b₂ : MarkovEquiv
      ⟨n₂ + 1, BraidGroup.strandIncl b₂ * sigma (n := n₂ + 2) (Fin.last n₂)⟩ ⟨n₂, w₂.toBraid⟩ :=
    (by simpa using PaperLib.MarkovBraid.markovEquiv_strandIncl_mul_sigma_last_zpow b₂ 1 :
      MarkovEquiv _ ⟨n₂, b₂⟩).trans (IsMarkovMove.conj w₂.toBraid c₂).markovEquiv
  have hmeq_b₁ : MarkovEquiv ⟨n₁, b₁⟩ ⟨n₁, w₁.toBraid⟩ :=
    (IsMarkovMove.conj w₁.toBraid c₁).markovEquiv
  rw [PaperLib.MarkovEquiv.cassonInvariant_eq hconj_cs,
    PaperLib.MarkovBraid.cassonInvariant_connectedSum
      (by rwa [MarkovBraid.isKnot_iff, hmeq_b₂.componentCount_eq, ← MarkovBraid.isKnot_iff])
      (by rwa [MarkovBraid.isKnot_iff, hmeq_b₁.componentCount_eq, ← MarkovBraid.isKnot_iff]),
    PaperLib.MarkovEquiv.cassonInvariant_eq hmeq_b₂,
    PaperLib.MarkovEquiv.cassonInvariant_eq hmeq_b₁,
    ← PaperLib.MarkovBraid.cassonInvariant_connectedSum hk₂ hk₁, MarkovBraid.connectedSum_mk,
    ← toBraid_connectedSum]

/-- **Unshuffle splitting theorem for positive braid knots**: given a positive braid word
`α : BraidWord (m + 1)` closing to a knot and `i : Fin m`, there exist positive knot braid words
`w₁, w₂`, a flipped word `α'`, and conjugates `b₁, b₂` satisfying length partitioning,
block-conjugacy to the bridge braid, Casson equality with `w₂ # w₁`, and the telescoping Casson
lower bound. -/
theorem IsPositive.exists_unshuffle_splitting {m : ℕ} {α : BraidWord (m + 1)}
    (hα : α.IsPositive) (hk : (⟨m, α.toBraid⟩ : MarkovBraid).IsKnot) (i : Fin m) :
    ∃ (n₁ n₂ : ℕ) (w₁ : BraidWord (n₁ + 1)) (w₂ : BraidWord (n₂ + 1))
      (α' : BraidWord (m + 1)) (b₁ : BraidGroup (n₁ + 1)) (b₂ : BraidGroup (n₂ + 1))
      (hstr : (n₂ + 1) + n₁ = m),
      w₁.IsPositive ∧ w₂.IsPositive ∧
      (⟨n₁, w₁.toBraid⟩ : MarkovBraid).IsKnot ∧
      (⟨n₂, w₂.toBraid⟩ : MarkovBraid).IsKnot ∧
      w₁.length + w₂.length +
        2 * (PaperLib.MarkovBraid.totalLinkingNumber
          ⟨m, α.toBraid * sigma (n := m + 1) i⟩).toNat = α.length + 1 ∧
      (∃ g₁ : BraidGroup (n₁ + 1), b₁ = g₁ * w₁.toBraid * g₁⁻¹) ∧
      (∃ g₂ : BraidGroup (n₂ + 1), b₂ = g₂ * w₂.toBraid * g₂⁻¹) ∧
      (∃ g : BraidGroup (m + 1),
        g * (α'.toBraid * sigma (n := m + 1) i ^ 2) * g⁻¹ =
          PaperLib.BraidGroup.congr (by omega : (n₂ + 1) + n₁ + 1 = m + 1)
            ((BraidGroup.castAdd n₁ (BraidGroup.strandIncl b₂) *
                BraidGroup.natAdd (n₂ + 1) b₁) *
              sigma (n := (n₂ + 1) + n₁ + 1) ⟨n₂, by omega⟩)) ∧
      PaperLib.MarkovBraid.cassonInvariant ⟨m, α'.toBraid * sigma (n := m + 1) i ^ 2⟩ =
        PaperLib.MarkovBraid.cassonInvariant ⟨n₂ + n₁, (w₂.connectedSum w₁).toBraid⟩ ∧
      PaperLib.MarkovBraid.cassonInvariant ⟨n₂ + n₁, (w₂.connectedSum w₁).toBraid⟩ -
          ((∑ r ∈ Finset.range
              (PaperLib.MarkovBraid.totalLinkingNumber
                ⟨m, α.toBraid * sigma (n := m + 1) i⟩).toNat,
              (r / 2 : ℕ) : ℕ) : ℤ) ≤
        PaperLib.MarkovBraid.cassonInvariant ⟨m, α.toBraid * sigma (n := m + 1) i ^ 2⟩ := by
  obtain ⟨L, S₀, n₁, n₂, hS₁, hS₂, hL, hstr, hLpos, hi1, hi2, hinvS, hk₁, hk₂, hlk⟩ :=
    positive_mul_sigma_setup hα hk i
  have hn : (n₂ + 1) + n₁ + 1 = m + 1 := by omega
  set w₁ : BraidWord (n₁ + 1) := extractSub L S₀ hS₁
  set w₂ : BraidWord (n₂ + 1) := extractSub L S₀ᶜ hS₂
  have hlk_nat :
      (PaperLib.MarkovBraid.totalLinkingNumber ⟨m, α.toBraid * sigma (n := m + 1) i⟩).toNat =
        mixedDownCount L S₀ := by rw [hlk]; simp
  have hlen : w₁.length + w₂.length +
      2 * (PaperLib.MarkovBraid.totalLinkingNumber ⟨m, α.toBraid * sigma (n := m + 1) i⟩).toNat =
      α.length + 1 := by
    have hp := length_extractSub_add_mixed L S₀ hS₁ hS₂
    have hb := mixedUpCount_eq_mixedDownCount hinvS
    have hl : L.length = α.length + 1 := by simp [hL]
    dsimp only [w₁, w₂]; rw [hlk_nat]; omega
  set S₁ : Finset (Fin (m + 1)) := trackSubset ([(i, 1)] : BraidWord (m + 1)) S₀
  set α' : BraidWord (m + 1) := flipUnder α S₁
  have hflipL : flipUnder L S₀ = α' ++ ([(i, 1)] : BraidWord (m + 1)) := by
    rw [hL, flipUnder_append, flipUnder_cons, flipUnder_nil, trackSubset_nil]
    dsimp only; rw [ite_eq_left ⟨hi1, hi2⟩]
  have hdown_eq : mixedDownCount α S₁ = mixedDownCount L S₀ := by
    rw [hL, mixedDownCount_append, mixedDownCount_cons, mixedDownCount_nil, trackSubset_nil]
    dsimp only [S₁]; rw [ite_eq_right (fun h ↦ hi2 h.2)]; simp
  obtain ⟨c₁, c₂, hcsig⟩ := exists_conj_unshuffleBraid_mul_sigma hS₂ hn hi1 hi2; dsimp only at hcsig
  set g₀ : BraidGroup (m + 1) := PaperLib.BraidGroup.congr hn
    (BraidGroup.castAdd n₁ (BraidGroup.strandIncl c₂) * BraidGroup.natAdd (n₂ + 1) c₁)
  set g : BraidGroup (m + 1) := g₀ * unshuffleBraid S₀
  set b₁ : BraidGroup (n₁ + 1) := c₁ * w₁.toBraid * c₁⁻¹
  set b₂ : BraidGroup (n₂ + 1) := c₂ * w₂.toBraid * c₂⁻¹
  have hsplit := unshuffleBraid_mul_flipUnder L S₀ hS₁ hS₂ hn
  rw [hinvS, hflipL, toBraid_append, toBraid_cons, toBraid_nil, mul_one, Units.val_one, zpow_one]
    at hsplit
  have hconj : g * (α'.toBraid * sigma (n := m + 1) i ^ 2) * g⁻¹ =
      PaperLib.BraidGroup.congr hn
        ((BraidGroup.castAdd n₁ (BraidGroup.strandIncl b₂) * BraidGroup.natAdd (n₂ + 1) b₁) *
          sigma (n := (n₂ + 1) + n₁ + 1) ⟨n₂, by omega⟩) := by
    calc g * (α'.toBraid * sigma (n := m + 1) i ^ 2) * g⁻¹
        = (g₀ * (unshuffleBraid S₀ * (α'.toBraid * sigma (n := m + 1) i) *
            (unshuffleBraid S₀)⁻¹) * g₀⁻¹) * (g * sigma (n := m + 1) i * g⁻¹) := by
          rw [sq]; dsimp only [g]; group
      _ = _ := by
          rw [show unshuffleBraid S₀ * (α'.toBraid * sigma (n := m + 1) i) * (unshuffleBraid S₀)⁻¹
            = PaperLib.BraidGroup.congr hn
                (BraidGroup.castAdd n₁ (BraidGroup.strandIncl w₂.toBraid) *
                BraidGroup.natAdd (n₂ + 1) w₁.toBraid) by rw [hsplit, mul_inv_cancel_right],
            show g₀ * PaperLib.BraidGroup.congr hn
                (BraidGroup.castAdd n₁ (BraidGroup.strandIncl w₂.toBraid)
                * BraidGroup.natAdd (n₂ + 1) w₁.toBraid) * g₀⁻¹ =
              PaperLib.BraidGroup.congr hn (BraidGroup.castAdd n₁ (BraidGroup.strandIncl b₂) *
                BraidGroup.natAdd (n₂ + 1) b₁) by
              dsimp only [g₀, b₁, b₂]; rw [← map_inv, ← map_mul, ← map_mul,
                conj_disjointUnion_blocks],
            show g * sigma (n := m + 1) i * g⁻¹ = sigma (n := m + 1) ⟨n₂, by omega⟩ by
              rw [hcsig, mul_inv_cancel_right],
            show sigma (n := m + 1) ⟨n₂, by omega⟩ =
              PaperLib.BraidGroup.congr hn (sigma (n := (n₂ + 1) + n₁ + 1) ⟨n₂, by omega⟩) by
              rw [PaperLib.BraidGroup.congr_sigma]; congr 1,
            ← map_mul (PaperLib.BraidGroup.congr hn)]
  have hcas_eq : PaperLib.MarkovBraid.cassonInvariant ⟨m, α'.toBraid * sigma (n := m + 1) i ^ 2⟩ =
      PaperLib.MarkovBraid.cassonInvariant ⟨n₂ + n₁, (w₂.connectedSum w₁).toBraid⟩ := by
    have hm1 := (IsMarkovMove.conj (α'.toBraid * sigma (n := m + 1) i ^ 2) g).markovEquiv.symm
    rw [hconj, ← PaperLib.MarkovBraid.congr hstr _] at hm1
    rw [PaperLib.MarkovEquiv.cassonInvariant_eq hm1]
    exact cassonInvariant_disjointUnion_mul_bridge hk₁ hk₂ c₁ c₂
  let v₂ : BraidWord (m + 1) := [(i, 1), (i, 1)]
  have hto1 : BraidWord.toBraid (([] : BraidWord (m + 1)) ++ α ++ v₂) =
      α.toBraid * sigma (n := m + 1) i ^ 2 := by rw [List.nil_append]; exact toBraid_append_sq α i
  have hto2 : BraidWord.toBraid (([] : BraidWord (m + 1)) ++ α' ++ v₂) =
      α'.toBraid * sigma (n := m + 1) i ^ 2 := by rw [List.nil_append]; exact toBraid_append_sq α' i
  have htele := cassonInvariant_flipUnder_sub_le_aux S₁ α ([] : BraidWord (m + 1)) v₂ hα
    (hto1.symm ▸ isKnot_mul_sigma_sq hk i)
  dsimp only at htele
  rw [show ([] : BraidWord (m + 1)).countP (fun x ↦ decide (x.2 = -1)) +
      v₂.countP (fun x ↦ decide (x.2 = -1)) = 0 by dsimp only [v₂]; simp,
    hdown_eq, ← hlk_nat, hto1, hto2, hcas_eq] at htele
  simp only [Nat.zero_add] at htele
  exact ⟨n₁, n₂, w₁, w₂, α', b₁, b₂, hstr, isPositive_extractSub hLpos S₀ hS₁,
    isPositive_extractSub hLpos S₀ᶜ hS₂, hk₁, hk₂, hlen, ⟨c₁, rfl⟩, ⟨c₂, rfl⟩, ⟨g, hconj⟩,
    hcas_eq, htele⟩

end UnshuffleSplitting

end BraidWord
end TauCeti
