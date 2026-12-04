module

public import PaperLib.Combinatorics.Matroid.TuttePolynomial

import Mathlib.Algebra.Field.GeomSum

/-!
# Matroid Thickening and the Jaeger–Vertigan–Welsh Tutte Formula

Develops the $k$-thickening $M^{(k)}$ (`Matroid.thickening`) of a matroid `M : Matroid α` as the
comap along `Prod.fst : α × Fin k → α`, together with its structural API (ground set,
independence, finiteness, loops, nonloops, parallel circuits, coloop absence and dual looplessness
for `2 ≤ k`, rank invariance for `1 ≤ k`, isomorphism functoriality, and boundary/sharpness
witnesses) and the Jaeger–Vertigan–Welsh Tutte polynomial thickening formula.

## Main declarations

- `Matroid.thickening`, `Matroid.thickening_def`, `Matroid.thickening_ground`,
  `Matroid.thickening_indep_iff`, `Matroid.thickening_finite`, `Matroid.thickening_rankFinite`,
  `Matroid.thickening_isLoop_iff`, `Matroid.thickening_loopless`,
  `Matroid.thickening_isNonloop_iff`, `Matroid.thickening_two_le_isCircuit_pair`,
  `Matroid.thickening_not_isColoop`, `Matroid.thickening_dual_loopless`,
  `Matroid.thickening_rk_eq`, `Matroid.thickening_rank_eq`, `Matroid.Iso.thickening`,
  `Matroid.Iso.thickening_isIso`, `Matroid.IsIso.thickening`:
  definition and structural API for $k$-thickenings.
- `Matroid.thickening_zero_ground`, `Matroid.thickening_one_coloop_witness`,
  `Matroid.thickening_zero_rank_witness`: boundary and sharpness witnesses.
- `Matroid.thickening_aeval_tuttePoly_of_isUnit`, `Matroid.thickening_aeval_tuttePoly`,
  `Matroid.thickening_two_aeval_tuttePoly_zero_right`,
  `Matroid.thickening_two_aeval_tuttePoly_zero_left`,
  `Matroid.thickening_two_eval_one_one_tuttePoly`,
  `Matroid.thickening_two_aeval_one_one_tuttePoly`,
  `Matroid.thickening_aeval_tuttePoly_hy_sharpness`:
  the Jaeger–Vertigan–Welsh thickening formula for the Tutte polynomial and its specializations.
-/

@[expose] public section

open Set Function

namespace Matroid

/-! ### 1. Definition and Structural API of $k$-Thickening -/

section Thickening

variable {α β : Type*} {M N : Matroid α} {k : ℕ}

/-- The $k$-thickening $M^{(k)}$ of a matroid `M : Matroid α`, obtained by replacing each element
of `M` with `k` parallel copies via `M.comap Prod.fst`. -/
def thickening (M : Matroid α) (k : ℕ) : Matroid (α × Fin k) := M.comap Prod.fst

/-- Unfolded definition of `Matroid.thickening`. -/
lemma thickening_def (M : Matroid α) (k : ℕ) : M.thickening k = M.comap Prod.fst := rfl

/-- The ground set of `M.thickening k` is `M.E ×ˢ Set.univ`. -/
@[simp] theorem thickening_ground (M : Matroid α) (k : ℕ) :
    (M.thickening k).E = M.E ×ˢ (univ : Set (Fin k)) := by
  rw [thickening_def, comap_ground_eq, Set.prod_univ]

/-- Preimage form of the ground set of `M.thickening k`. -/
theorem thickening_ground_eq_preimage (M : Matroid α) (k : ℕ) :
    (M.thickening k).E = Prod.fst ⁻¹' M.E := rfl

/-- Independence characterization of `M.thickening k`. -/
@[simp] theorem thickening_indep_iff (M : Matroid α) (k : ℕ) {I : Set (α × Fin k)} :
    (M.thickening k).Indep I ↔ M.Indep (Prod.fst '' I) ∧ InjOn Prod.fst I := Iff.rfl

/-- The $k$-thickening of a finite matroid is finite. -/
instance thickening_finite [M.Finite] (k : ℕ) : (M.thickening k).Finite :=
  ⟨by rw [thickening_ground]; exact M.ground_finite.prod finite_univ⟩

/-- The $k$-thickening of a finite-rank matroid has finite rank. -/
instance thickening_rankFinite [RankFinite M] (k : ℕ) : (M.thickening k).RankFinite :=
  inferInstanceAs (M.comap Prod.fst).RankFinite

/-- An element `e : α × Fin k` is a loop of `M.thickening k` iff `e.1` is a loop of `M`. -/
theorem thickening_isLoop_iff {e : α × Fin k} :
    (M.thickening k).IsLoop e ↔ M.IsLoop e.1 :=
  comap_isLoop_iff

/-- The $k$-thickening of a loopless matroid is loopless. -/
instance thickening_loopless [M.Loopless] (k : ℕ) : (M.thickening k).Loopless :=
  loopless_iff_forall_not_isLoop.mpr fun e _ ↦ by
    rw [thickening_isLoop_iff]; exact M.not_isLoop e.1

/-- An element `e : α × Fin k` is a nonloop of `M.thickening k` iff `e.1` is a nonloop of `M`. -/
theorem thickening_isNonloop_iff {e : α × Fin k} :
    (M.thickening k).IsNonloop e ↔ M.IsNonloop e.1 :=
  comap_isNonloop_iff

/-- Distinct parallel copies `(e, j)` and `(e, j')` of a nonloop `e` form a circuit in
`M.thickening k`. -/
theorem thickening_two_le_isCircuit_pair {e : α} {j j' : Fin k} (hj : j ≠ j')
    (he : M.IsNonloop e) : (M.thickening k).IsCircuit {(e, j), (e, j')} := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, thickening_ground,
    thickening_indep_iff, insert_subset_iff, singleton_subset_iff]
  refine ⟨⟨fun ⟨_, hinj⟩ ↦ ?_, ⟨he.mem_ground, mem_univ j⟩, ⟨he.mem_ground, mem_univ j'⟩⟩, ?_⟩
  · have hpair : ((e, j) : α × Fin k) = (e, j') :=
      hinj (mem_insert _ _) (mem_insert_of_mem _ rfl) rfl
    exact hj (Prod.ext_iff.mp hpair).2
  · have hne : ((e, j) : α × Fin k) ≠ (e, j') := fun h ↦ hj (Prod.ext_iff.mp h).2
    rintro x (rfl | rfl)
    · rw [pair_sdiff_left hne]
      exact (thickening_isNonloop_iff.mpr he).indep
    · rw [pair_sdiff_right hne]
      exact (thickening_isNonloop_iff.mpr he).indep

/-- For `2 ≤ k`, `M.thickening k` has no coloops (for any matroid `M`). -/
theorem thickening_not_isColoop (hk : 2 ≤ k) (e : α × Fin k) :
    ¬ (M.thickening k).IsColoop e := by
  intro hc
  have he : M.IsNonloop e.1 := (thickening_isNonloop_iff.mp hc.isNonloop)
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨j', hj'⟩ := exists_ne e.2
  have hC : (M.thickening k).IsCircuit {(e.1, e.2), (e.1, j')} :=
    thickening_two_le_isCircuit_pair hj'.symm he
  exact hC.not_isColoop_of_mem (mem_insert e _) hc

/-- For `2 ≤ k`, the dual `(M.thickening k)✶` is loopless (for any matroid `M`). -/
theorem thickening_dual_loopless (hk : 2 ≤ k) : (M.thickening k)✶.Loopless :=
  loopless_iff_forall_not_isLoop.mpr fun e _ ↦ by
    rw [dual_isLoop_iff_isColoop]; exact thickening_not_isColoop hk e

/-- Natural-number subset rank in `M.thickening k` equals rank of the first-coordinate image. -/
theorem thickening_rk_eq (M : Matroid α) (k : ℕ) (X : Set (α × Fin k)) :
    (M.thickening k).rk X = M.rk (Prod.fst '' X) := by
  rw [rk_def, thickening_def, eRk_comap, ← rk_def]

/-- For `1 ≤ k`, the ambient rank of `M.thickening k` equals `M.rank`. -/
@[simp] theorem thickening_rank_eq (M : Matroid α) {k : ℕ} (hk : 1 ≤ k) :
    (M.thickening k).rank = M.rank := by
  have hne : (univ : Set (Fin k)).Nonempty := ⟨⟨0, hk⟩, mem_univ _⟩
  rw [← rk_ground, thickening_rk_eq, thickening_ground, Set.fst_image_prod _ hne, rk_ground]

/-- Functorial action of `Matroid.thickening` on bundled matroid isomorphisms. -/
def Iso.thickening {N : Matroid β} (e : M.Iso N) (k : ℕ) :
    (M.thickening k).Iso (N.thickening k) :=
  let g : (M.thickening k).E ≃ (N.thickening k).E :=
    { toFun := fun x ↦ ⟨((e.toEquiv ⟨x.1.1, x.2⟩).1, x.1.2), (e.toEquiv ⟨x.1.1, x.2⟩).2⟩
      invFun := fun y ↦ ⟨((e.toEquiv.symm ⟨y.1.1, y.2⟩).1, y.1.2), (e.toEquiv.symm ⟨y.1.1, y.2⟩).2⟩
      left_inv := fun x ↦ Subtype.ext <| Prod.ext
        (congr_arg Subtype.val (e.toEquiv.symm_apply_apply ⟨x.1.1, x.2⟩)) rfl
      right_inv := fun y ↦ Subtype.ext <| Prod.ext
        (congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y.1.1, y.2⟩)) rfl }
  Iso.ofForallIndep g fun I ↦ by
    let I₀ : Set M.E := (fun x : (M.thickening k).E ↦ (⟨x.1.1, x.2⟩ : M.E)) '' I
    have hfst : Prod.fst '' ((↑) '' I : Set (α × Fin k)) = (↑) '' I₀ := by
      ext a; constructor
      · rintro ⟨_, ⟨⟨⟨a', j⟩, ha'⟩, hx, rfl⟩, rfl⟩
        exact ⟨⟨a', ha'⟩, ⟨⟨(a', j), ha'⟩, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨⟨a', j⟩, ha'⟩, hx, rfl⟩, rfl⟩
        exact ⟨(a', j), ⟨⟨(a', j), ha'⟩, hx, rfl⟩, rfl⟩
    have hfst_g : Prod.fst '' ((↑) '' (g '' I) : Set (β × Fin k)) = (↑) '' (e.toEquiv '' I₀) := by
      ext b; constructor
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨e.toEquiv ⟨x.1.1, x.2⟩, ⟨⟨x.1.1, x.2⟩, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨(g x).1, ⟨g x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    have hinj_iff : InjOn Prod.fst ((↑) '' (g '' I) : Set (β × Fin k)) ↔
        InjOn Prod.fst ((↑) '' I : Set (α × Fin k)) := by
      constructor
      · rintro h _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ (ha : x₁.1.1 = x₂.1.1)
        have hx_eq : Prod.fst (g x₁).1 = Prod.fst (g x₂).1 :=
          congr_arg (fun a : M.E ↦ (e.toEquiv a).1) (Subtype.ext ha)
        have hg_eq := h ⟨g x₁, mem_image_of_mem g hx₁, rfl⟩
          ⟨g x₂, mem_image_of_mem g hx₂, rfl⟩ hx_eq
        exact congr_arg Subtype.val (g.injective (Subtype.ext hg_eq))
      · rintro h _ ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩ _ ⟨_, ⟨x₂, hx₂, rfl⟩, rfl⟩
          (hb : Prod.fst (g x₁).1 = Prod.fst (g x₂).1)
        have hx_eq : x₁.1.1 = x₂.1.1 :=
          congr_arg Subtype.val (e.toEquiv.injective (Subtype.ext hb))
        have hx := h ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩ hx_eq
        exact congr_arg (fun z : (N.thickening k).E ↦ z.1) (congr_arg g (Subtype.ext hx))
    have hind : N.Indep ((↑) '' (e.toEquiv '' I₀)) ↔ M.Indep ((↑) '' I₀) := by
      rw [← restrictSubtype_indep_iff, ← e.mapEquiv_restrictSubtype, mapEquiv_indep_iff,
        Equiv.symm_image_image, restrictSubtype_indep_iff]
    rw [thickening_indep_iff, thickening_indep_iff, hfst, hfst_g, hinj_iff, hind]

/-- Bundled isomorphism transport for `Matroid.thickening` as `IsIso`. -/
theorem Iso.thickening_isIso {N : Matroid β} (e : M.Iso N) (k : ℕ) :
    (M.thickening k).IsIso (N.thickening k) :=
  ⟨e.thickening k⟩

/-- Propositional isomorphism invariance of `Matroid.thickening`. -/
theorem IsIso.thickening {N : Matroid β} (h : M.IsIso N) (k : ℕ) :
    (M.thickening k).IsIso (N.thickening k) :=
  h.map (·.thickening k)

/-! #### Boundary and Sharpness Witnesses -/

/-- The `0`-thickening of any matroid has empty ground set. -/
theorem thickening_zero_ground (M : Matroid α) : (M.thickening 0).E = ∅ := by simp

/-- Sharpness of `2 ≤ k` in `thickening_not_isColoop` and `thickening_dual_loopless`:
`(unif 1 1).thickening 1` has a coloop and its dual is not loopless. -/
theorem thickening_one_coloop_witness :
    ((unif 1 1).thickening 1).IsColoop (0, 0) ∧ ¬ ((unif 1 1).thickening 1)✶.Loopless := by
  have hc : ((unif 1 1).thickening 1).IsColoop (0, 0) := by
    rw [isColoop_iff_forall_mem_isBase]
    intro B hB
    have hcard : B.ncard = ((unif 1 1).thickening 1).rank := hB.ncard_eq_rank
    rw [thickening_rank_eq _ le_rfl, unif_rank_eq, min_self] at hcard
    obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (by omega : B.ncard ≠ 0)
    have hx_eq : x = (0, 0) := Prod.ext (Fin.eq_zero x.1) (Fin.eq_zero x.2)
    exact hx_eq ▸ hx
  refine ⟨hc, fun hloop ↦ ?_⟩
  have h1 : ((unif 1 1).thickening 1)✶.IsLoop (0, 0) := dual_isLoop_iff_isColoop.mpr hc
  exact loopless_iff_forall_not_isLoop.mp hloop (0, 0) (by simp) h1

/-- Sharpness of `1 ≤ k` in `thickening_rank_eq`: `(unif 1 1).thickening 0` has rank `0 ≠ 1`. -/
theorem thickening_zero_rank_witness :
    ((unif 1 1).thickening 0).rank = 0 ∧ (unif 1 1).rank = 1 := by
  have h0 : ((unif 1 1).thickening 0).rank = 0 := by
    rw [← rk_ground, thickening_zero_ground, rk_empty]
  have h1 : (unif 1 1).rank = 1 := by rw [unif_rank_eq, min_self]
  exact ⟨h0, h1⟩

end Thickening

/-! ### 2. Jaeger–Vertigan–Welsh Thickening Formula for the Tutte Polynomial -/

section TutteThickening

variable {α : Type*}

private lemma aeval_tuttePoly_eq_sum {R : Type*} [CommRing R] (M : Matroid α) [M.Finite]
    (v : Fin 2 → R) :
    MvPolynomial.aeval v M.tuttePoly =
      ∑ A ∈ M.ground_finite.toFinset.powerset,
        (v 0 - 1) ^ M.corank (A : Set α) * (v 1 - 1) ^ M.nullity (A : Set α) := by
  classical
  rw [tuttePoly_def, finsum_subtype_eq_finsum_cond (f := fun A ↦
    (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ M.corank A *
      (MvPolynomial.X 1 - 1) ^ M.nullity A) (· ⊆ M.E)]
  change (MvPolynomial.aeval v) (∑ᶠ A ∈ 𝒫 M.E,
    (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ M.corank A *
      (MvPolynomial.X 1 - 1) ^ M.nullity A) = _
  rw [finsum_mem_eq_finite_toFinset_sum _ M.ground_finite.powerset, map_sum]
  refine (Finset.sum_bij (fun (A : Finset α) _ ↦ (A : Set α)) ?_ ?_ ?_ ?_).symm
  · intro A hA
    rw [Finite.mem_toFinset, mem_powerset_iff]
    exact (Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)).trans
      M.ground_finite.coe_toFinset.subset
  · intro A₁ _ A₂ _ h; exact Finset.coe_injective h
  · intro S hS
    rw [Finite.mem_toFinset, mem_powerset_iff] at hS
    have hSfin : S.Finite := M.ground_finite.subset hS
    refine ⟨hSfin.toFinset, Finset.mem_powerset.mpr ?_, hSfin.coe_toFinset⟩
    intro x hx; exact M.ground_finite.mem_toFinset.mpr (hS (hSfin.mem_toFinset.mp hx))
  · intro A _; simp

private lemma sum_powerset_erase_empty_sub_one {R : Type*} [CommRing R] (y : R) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅, (y - 1) ^ (S.card - 1) =
      ∑ i ∈ Finset.range k, y ^ i := by
  induction k with
  | zero =>
    have hempty : (Finset.univ : Finset (Finset (Fin 0))).erase ∅ = ∅ := by
      ext S
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
        not_not]
      ext j; exact Fin.elim0 j
    rw [hempty, Finset.sum_empty, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    let lift : Finset (Fin k) → Finset (Fin (k + 1)) := fun S ↦ S.map Fin.castSuccEmb
    let liftIns : Finset (Fin k) → Finset (Fin (k + 1)) :=
      fun S ↦ insert (Fin.last k) (S.map Fin.castSuccEmb)
    have hsplit : (Finset.univ : Finset (Finset (Fin (k + 1)))).erase ∅ =
        ((Finset.univ : Finset (Finset (Fin k))).erase ∅).image lift ∪
          (Finset.univ : Finset (Finset (Fin k))).image liftIns := by
      ext S
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_image,
        lift, liftIns]
      constructor
      · intro hSne
        let S₀ : Finset (Fin k) := Finset.univ.filter (fun j ↦ Fin.castSucc j ∈ S)
        have hS₀ : S₀.map Fin.castSuccEmb = S.erase (Fin.last k) := by
          ext x
          simp only [S₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.castSuccEmb_apply, Finset.mem_erase, ne_eq]
          constructor
          · rintro ⟨j, hj, rfl⟩
            exact ⟨Fin.castSucc_ne_last j, hj⟩
          · rintro ⟨hne, hx⟩
            have hlt : x.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.2)
              (fun h ↦ hne (Fin.ext h))
            exact ⟨⟨x.1, hlt⟩, hx, rfl⟩
        by_cases hlast : Fin.last k ∈ S
        · right; refine ⟨S₀, trivial, ?_⟩
          rw [hS₀, Finset.insert_erase hlast]
        · left; refine ⟨S₀, fun h0 ↦ hSne ?_, ?_⟩
          · rw [Finset.erase_eq_self.mpr hlast, h0, Finset.map_empty] at hS₀
            exact hS₀.symm
          · rw [hS₀, Finset.erase_eq_self.mpr hlast]
      · rintro (⟨S₀, hS₀, rfl⟩ | ⟨S₀, -, rfl⟩)
        · intro h0; apply hS₀
          rw [Finset.map_eq_empty] at h0; exact h0
        · exact Finset.insert_ne_empty _ _
    have hdisj : Disjoint (((Finset.univ : Finset (Finset (Fin k))).erase ∅).image lift)
        ((Finset.univ : Finset (Finset (Fin k))).image liftIns) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨S₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨S₂, _, hEq⟩
      have hmem : Fin.last k ∈ lift S₁ := hEq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
      exact Fin.castSucc_ne_last j hj
    have hlift_inj : Function.Injective lift := fun S₁ S₂ h ↦ Finset.map_injective _ h
    have hliftIns_inj : Function.Injective liftIns := by
      intro S₁ S₂ h
      have h1 : Fin.last k ∉ S₁.map Fin.castSuccEmb := fun hm ↦ by
        rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj
      have h2 : Fin.last k ∉ S₂.map Fin.castSuccEmb := fun hm ↦ by
        rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj
      have her := congr_arg (fun T ↦ T.erase (Fin.last k)) h
      dsimp only [liftIns] at her
      rw [Finset.erase_insert h1, Finset.erase_insert h2] at her
      exact Finset.map_injective Fin.castSuccEmb her
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hliftIns_inj h)]
    have hsum1 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
        (y - 1) ^ ((lift S).card - 1) = ∑ i ∈ Finset.range k, y ^ i := by
      refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans ih
      simp [lift, Finset.card_map]
    have hsplit2 : (Finset.univ : Finset (Finset (Fin k))) =
        insert ∅ ((Finset.univ : Finset (Finset (Fin k))).erase ∅) := by
      ext S; simp
    have hsum2 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))),
        (y - 1) ^ ((liftIns S).card - 1) = y ^ k := by
      rw [hsplit2, Finset.sum_insert (Finset.notMem_erase _ _)]
      have h0 : (y - 1) ^ ((liftIns ∅).card - 1) = 1 := by simp [liftIns]
      have hrest : ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
          (y - 1) ^ ((liftIns S).card - 1) =
          (y - 1) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
            (y - 1) ^ (S.card - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hnot : Fin.last k ∉ S.map Fin.castSuccEmb := fun hm ↦ by
          rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
        simp only [liftIns, Finset.card_insert_of_notMem hnot, Finset.card_map,
          Nat.add_sub_cancel]
        rw [← Nat.sub_add_cancel hpos, pow_succ', Nat.sub_add_cancel hpos]
      rw [h0, hrest, ih, mul_geom_sum, add_sub_cancel]
    rw [hsum1, hsum2, Finset.sum_range_succ]

private lemma fiber_sum_eq_pow {R : Type*} [CommRing R] [DecidableEq α]
    (E_M A : Finset α) (hA : A ∈ E_M.powerset) (y : R) (k : ℕ) :
    ∑ B ∈ (E_M ×ˢ (Finset.univ : Finset (Fin k))).powerset with B.image Prod.fst = A,
      (y - 1) ^ (B.card - A.card) =
      (∑ i ∈ Finset.range k, y ^ i) ^ A.card := by
  classical
  let nonEmptyFin : Finset (Finset (Fin k)) := (Finset.univ : Finset (Finset (Fin k))).erase ∅
  let toB : ∀ g ∈ A.pi (fun _ ↦ nonEmptyFin), Finset (α × Fin k) :=
    fun g _ ↦ (A ×ˢ Finset.univ).filter fun p ↦ ∃ h : p.1 ∈ A, p.2 ∈ g p.1 h
  have hbij : ∑ B ∈ (E_M ×ˢ (Finset.univ : Finset (Fin k))).powerset with B.image Prod.fst = A,
      (y - 1) ^ (B.card - A.card) =
      ∑ g ∈ A.pi (fun _ ↦ nonEmptyFin), ∏ a ∈ A.attach, (y - 1) ^ ((g a.1 a.2).card - 1) := by
    refine Finset.sum_bij'
      (fun B hB a ha ↦ Finset.univ.filter (fun j ↦ (a, j) ∈ B))
      (fun g hg ↦ toB g hg) ?_ ?_ ?_ ?_ ?_
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_powerset] at hB
      refine Finset.mem_pi.mpr fun a ha ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rw [← hB.2] at ha
      obtain ⟨⟨a', j⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.ne_empty_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)
    · intro g hg
      have hAE : A ⊆ E_M := Finset.mem_powerset.mp hA
      simp only [Finset.mem_filter, Finset.mem_powerset, toB]
      refine ⟨fun ⟨a, j⟩ hp ↦ ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
        exact Finset.mem_product.mpr ⟨hAE hp.1, Finset.mem_univ j⟩
      · ext a
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          and_true, Prod.exists]
        refine ⟨fun ⟨_, j, ⟨haA, _⟩, rfl⟩ ↦ haA, fun haA ↦ ?_⟩
        have hne : g a haA ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_pi.mp hg a haA)).1
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact ⟨a, j, ⟨haA, haA, hj⟩, rfl⟩
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_powerset] at hB
      ext ⟨a, j⟩
      simp only [toB, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, true_and]
      refine ⟨fun ⟨_, haA, hmem⟩ ↦ hmem, fun hmem ↦ ?_⟩
      have haA : a ∈ A := hB.2 ▸ Finset.mem_image.mpr ⟨(a, j), hmem, rfl⟩
      exact ⟨haA, haA, hmem⟩
    · intro g hg
      ext a ha
      simp only [toB, Finset.mem_filter, Finset.mem_univ, Finset.mem_product, and_true, true_and]
      exact ⟨fun ⟨_, _, hmem⟩ ↦ hmem, fun hmem ↦ ⟨ha, ha, hmem⟩⟩
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_powerset] at hB
      have hBcard : B.card = ∑ a ∈ A, (Finset.univ.filter (fun j ↦ (a, j) ∈ B)).card := by
        rw [Finset.card_eq_sum_card_image Prod.fst B, hB.2]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · intro ⟨a', j⟩ hp
          simp only [Finset.mem_filter] at hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hp.2]; exact hp.1
        · intro ⟨a₁, j₁⟩ hp₁ ⟨a₂, j₂⟩ hp₂ (hj : j₁ = j₂)
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) hj
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨(a, j), Finset.mem_filter.mpr ⟨hj, rfl⟩, rfl⟩
      have hge : ∀ a ∈ A, 1 ≤ (Finset.univ.filter (fun j ↦ (a, j) ∈ B)).card := by
        intro a ha
        rw [← hB.2] at ha
        obtain ⟨⟨a', j⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩⟩
      have hdiff : B.card - A.card =
          ∑ a ∈ A, ((Finset.univ.filter (fun j ↦ (a, j) ∈ B)).card - 1) := by
        have hsum_ge : A.card ≤ ∑ a ∈ A, (Finset.univ.filter (fun j ↦ (a, j) ∈ B)).card := by
          simpa using Finset.sum_le_sum hge
        have hsub : ∑ a ∈ A, ((Finset.univ.filter (fun j ↦ (a, j) ∈ B)).card - 1) + A.card =
            ∑ a ∈ A, (Finset.univ.filter (fun j ↦ (a, j) ∈ B)).card := by
          calc
            ∑ a ∈ A, ((Finset.univ.filter (fun j ↦ (a, j) ∈ B)).card - 1) + A.card
                = ∑ a ∈ A, ((Finset.univ.filter (fun j ↦ (a, j) ∈ B)).card - 1) +
                    ∑ _ ∈ A, 1 := by simp
            _ = ∑ a ∈ A, (((Finset.univ.filter (fun j ↦ (a, j) ∈ B)).card - 1) + 1) :=
                  (Finset.sum_add_distrib).symm
            _ = ∑ a ∈ A, (Finset.univ.filter (fun j ↦ (a, j) ∈ B)).card :=
                  Finset.sum_congr rfl fun a ha ↦ Nat.sub_add_cancel (hge a ha)
        omega
      rw [hdiff, Finset.prod_attach A (fun a ↦
        (y - 1) ^ ((Finset.univ.filter (fun j ↦ (a, j) ∈ B)).card - 1)), Finset.prod_pow_eq_pow_sum]
  rw [hbij, ← Finset.prod_sum (s := A) (t := fun _ ↦ nonEmptyFin)
    (f := fun _ S ↦ (y - 1) ^ (S.card - 1))]
  dsimp only [nonEmptyFin]
  rw [sum_powerset_erase_empty_sub_one, Finset.prod_const]

/-- **Jaeger–Vertigan–Welsh Thickening Formula** over any commutative ring `R`, when
`∑ i ∈ Finset.range k, y ^ i` is a unit `u : Rˣ`. -/
theorem thickening_aeval_tuttePoly_of_isUnit {R : Type*} [CommRing R]
    (M : Matroid α) [M.Finite] {k : ℕ} (hk : 1 ≤ k) (x y : R) (u : Rˣ)
    (hu : (u : R) = ∑ i ∈ Finset.range k, y ^ i) :
    MvPolynomial.aeval ![x, y] (M.thickening k).tuttePoly =
      (u : R) ^ M.rank *
        MvPolynomial.aeval ![(∑ i ∈ Finset.Ico 1 k, y ^ i + x) * (↑u⁻¹ : R), y ^ k]
          M.tuttePoly := by
  classical
  rw [aeval_tuttePoly_eq_sum (M.thickening k), aeval_tuttePoly_eq_sum M, Finset.mul_sum]
  have hground : (M.thickening k).ground_finite.toFinset =
      M.ground_finite.toFinset ×ˢ (Finset.univ : Finset (Fin k)) := by
    ext ⟨a, j⟩; simp [thickening_ground]
  rw [hground]
  let E_M := M.ground_finite.toFinset
  have hmaps : ∀ B ∈ (E_M ×ˢ (Finset.univ : Finset (Fin k))).powerset,
      B.image Prod.fst ∈ E_M.powerset := fun B hB ↦ by
    rw [Finset.mem_powerset] at hB ⊢
    intro a ha
    obtain ⟨⟨a', j⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp (hB hmem)).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAE : (A : Set α) ⊆ M.E := by
    intro a ha
    exact M.ground_finite.mem_toFinset.mp (Finset.mem_powerset.mp hA (Finset.mem_coe.mp ha))
  have hinner :
      ∑ B ∈ (E_M ×ˢ (Finset.univ : Finset (Fin k))).powerset with B.image Prod.fst = A,
        ((![x, y] : Fin 2 → R) 0 - 1) ^ (M.thickening k).corank (B : Set (α × Fin k)) *
          ((![x, y] : Fin 2 → R) 1 - 1) ^ (M.thickening k).nullity (B : Set (α × Fin k)) =
      (x - 1) ^ M.corank (A : Set α) * (y - 1) ^ M.nullity (A : Set α) * (u : R) ^ A.card := by
    have hterm : ∀ B ∈ (E_M ×ˢ (Finset.univ : Finset (Fin k))).powerset.filter
        (fun B ↦ B.image Prod.fst = A),
        ((![x, y] : Fin 2 → R) 0 - 1) ^ (M.thickening k).corank (B : Set (α × Fin k)) *
          ((![x, y] : Fin 2 → R) 1 - 1) ^ (M.thickening k).nullity (B : Set (α × Fin k)) =
        (x - 1) ^ M.corank (A : Set α) * (y - 1) ^ M.nullity (A : Set α) *
          (y - 1) ^ (B.card - A.card) := by
      intro B hB
      simp only [Finset.mem_filter, Finset.mem_powerset] at hB
      have hBE : (B : Set (α × Fin k)) ⊆ (M.thickening k).E := by
        intro ⟨a, j⟩ hp
        have hm := Finset.mem_product.mp (hB.1 (Finset.mem_coe.mp hp))
        rw [thickening_ground]
        exact ⟨M.ground_finite.mem_toFinset.mp hm.1, mem_univ j⟩
      have hfstB : Prod.fst '' (B : Set (α × Fin k)) = (A : Set α) := by
        rw [← Finset.coe_image, hB.2]
      have hcor : (M.thickening k).corank (B : Set (α × Fin k)) = M.corank (A : Set α) := by
        rw [corank_def, corank_def, thickening_rank_eq M hk, thickening_rk_eq, hfstB]
      have hnull : (M.thickening k).nullity (B : Set (α × Fin k)) =
          M.nullity (A : Set α) + (B.card - A.card) := by
        have h1 : (M.thickening k).rk (B : Set (α × Fin k)) +
            (M.thickening k).nullity (B : Set (α × Fin k)) = B.card := by
          have hsub : (B : Set (α × Fin k)) ∩ (M.thickening k).E = (B : Set (α × Fin k)) :=
            inter_eq_self_of_subset_left hBE
          have hrn := (M.thickening k).rk_add_nullity (X := (B : Set (α × Fin k)))
            (hsub.symm ▸ B.finite_toSet)
          rwa [hsub, ncard_coe_finset] at hrn
        have h2 : M.rk (A : Set α) + M.nullity (A : Set α) = A.card := by
          have hsub : (A : Set α) ∩ M.E = (A : Set α) := inter_eq_self_of_subset_left hAE
          have hrn := M.rk_add_nullity (X := (A : Set α)) (hsub.symm ▸ A.finite_toSet)
          rwa [hsub, ncard_coe_finset] at hrn
        have hle : A.card ≤ B.card := by
          rw [← hB.2]; exact Finset.card_image_le
        rw [thickening_rk_eq, hfstB] at h1
        omega
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hcor, hnull,
        pow_add]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, fiber_sum_eq_pow E_M A hA y k, hu]
  rw [hinner]
  have hrhs_x : (∑ i ∈ Finset.Ico 1 k, y ^ i + x) * (↑u⁻¹ : R) - 1 = (x - 1) * (↑u⁻¹ : R) := by
    have hsplit : ∑ i ∈ Finset.range k, y ^ i = 1 + ∑ i ∈ Finset.Ico 1 k, y ^ i := by
      have h1 : Finset.range k = insert 0 (Finset.Ico 1 k) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert (by simp), pow_zero]
    have hsum_eq : ∑ i ∈ Finset.Ico 1 k, y ^ i + x = (u : R) + (x - 1) := by
      rw [hu, hsplit]; ring
    rw [hsum_eq, add_mul, Units.mul_inv, add_sub_cancel_left]
  have hrhs_y : y ^ k - 1 = (y - 1) * (u : R) := by
    rw [hu, mul_geom_sum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hrhs_x, hrhs_y,
    mul_pow]
  have hrk_cor : M.rk (A : Set α) + M.corank (A : Set α) = M.rank := M.rk_add_corank (A : Set α)
  have hrk_null : M.rk (A : Set α) + M.nullity (A : Set α) = A.card := by
    have hsub : (A : Set α) ∩ M.E = (A : Set α) := inter_eq_self_of_subset_left hAE
    have hrn := M.rk_add_nullity (X := (A : Set α)) (hsub.symm ▸ A.finite_toSet)
    rwa [hsub, ncard_coe_finset] at hrn
  have hu_pow : (u : R) ^ A.card =
      (u : R) ^ M.rank * (↑u⁻¹ : R) ^ M.corank (A : Set α) * (u : R) ^ M.nullity (A : Set α) := by
    rw [← hrk_cor, pow_add, mul_assoc, mul_assoc, ← mul_assoc ((u : R) ^ M.corank (A : Set α)),
      ← mul_pow, Units.mul_inv, one_pow, one_mul, ← pow_add, hrk_null]
  rw [hu_pow]; ring

/-- **Jaeger–Vertigan–Welsh Thickening Formula** over any field `F` when
`∑ i ∈ Finset.range k, y ^ i ≠ 0`. -/
theorem thickening_aeval_tuttePoly {F : Type*} [Field F] (M : Matroid α) [M.Finite]
    {k : ℕ} (hk : 1 ≤ k) {x y : F} (hy : ∑ i ∈ Finset.range k, y ^ i ≠ 0) :
    MvPolynomial.aeval ![x, y] (M.thickening k).tuttePoly =
      (∑ i ∈ Finset.range k, y ^ i) ^ M.rank *
        MvPolynomial.aeval ![(∑ i ∈ Finset.Ico 1 k, y ^ i + x) / ∑ i ∈ Finset.range k, y ^ i,
          y ^ k] M.tuttePoly := by
  let u : Fˣ := Units.mk0 (∑ i ∈ Finset.range k, y ^ i) hy
  simpa [u, div_eq_mul_inv] using thickening_aeval_tuttePoly_of_isUnit M hk x y u rfl

/-- `k = 2` specialization at `(x, 0)`: `T_{M^{(2)}}(x, 0) = T_M(x, 0)` over any `CommRing R`. -/
theorem thickening_two_aeval_tuttePoly_zero_right {R : Type*} [CommRing R] (M : Matroid α)
    [M.Finite] (x : R) :
    MvPolynomial.aeval ![x, 0] (M.thickening 2).tuttePoly =
      MvPolynomial.aeval ![x, 0] M.tuttePoly := by
  have hu : ((1 : Rˣ) : R) = ∑ i ∈ Finset.range 2, (0 : R) ^ i := by
    simp [Finset.sum_range_succ]
  have h := thickening_aeval_tuttePoly_of_isUnit M (by omega : 1 ≤ 2) x 0 1 hu
  simpa [Finset.sum_Ico_succ_top] using h

/-- `k = 2` specialization at `(0, x)`: `T_{M^{(2)}}(0, x) = (x + 1)^{r(M)} T_M(x / (x + 1), x^2)`
over any field `F` with `x + 1 ≠ 0`. -/
theorem thickening_two_aeval_tuttePoly_zero_left {F : Type*} [Field F] (M : Matroid α)
    [M.Finite] {x : F} (hx : x + 1 ≠ 0) :
    MvPolynomial.aeval ![0, x] (M.thickening 2).tuttePoly =
      (x + 1) ^ M.rank * MvPolynomial.aeval ![x / (x + 1), x ^ 2] M.tuttePoly := by
  have hsum : ∑ i ∈ Finset.range 2, x ^ i = x + 1 := by
    simp [Finset.sum_range_succ, add_comm]
  have hy : ∑ i ∈ Finset.range 2, x ^ i ≠ 0 := hsum ▸ hx
  have h := thickening_aeval_tuttePoly M (by omega : 1 ≤ 2) (x := 0) (y := x) hy
  simpa [hsum, Finset.sum_Ico_succ_top] using h

private lemma aeval_intCast_eq {R : Type*} [CommRing R] (p : MvPolynomial (Fin 2) ℤ)
    (v : Fin 2 → ℤ) :
    MvPolynomial.aeval (fun i ↦ (v i : R)) p = ((MvPolynomial.eval v p : ℤ) : R) := by
  have hhom : (MvPolynomial.aeval (fun i ↦ (v i : R))).toRingHom =
      (Int.castRingHom R).comp (MvPolynomial.eval v) :=
    MvPolynomial.ringHom_ext (fun n ↦ by simp) (fun i ↦ by simp)
  exact RingHom.congr_fun hhom p

/-- `k = 2` specialization at `(1, 1)` in `ℤ`: `T_{M^{(2)}}(1, 1) = 2^{r(M)} T_M(1, 1)`. -/
theorem thickening_two_eval_one_one_tuttePoly (M : Matroid α) [M.Finite] :
    MvPolynomial.eval ![1, 1] (M.thickening 2).tuttePoly =
      2 ^ M.rank * MvPolynomial.eval ![1, 1] M.tuttePoly := by
  apply Int.cast_injective (α := ℚ)
  have hv : ![(1 : ℚ), 1] = (fun i ↦ ((![1, 1] : Fin 2 → ℤ) i : ℚ)) := by
    ext i; fin_cases i <;> rfl
  have hsum : ∑ i ∈ Finset.range 2, (1 : ℚ) ^ i = 2 := by simp
  have hq := thickening_aeval_tuttePoly (F := ℚ) M (by omega : 1 ≤ 2) (x := 1) (y := 1)
    (by rw [hsum]; norm_num)
  have hico : (∑ i ∈ Finset.Ico 1 2, (1 : ℚ) ^ i + 1) / 2 = 1 := by
    rw [Finset.sum_Ico_succ_top (by omega)]; norm_num
  push_cast
  rw [← aeval_intCast_eq (R := ℚ), ← aeval_intCast_eq (R := ℚ), ← hv, hq, hsum, hico, one_pow]

/-- `k = 2` specialization at `(1, 1)` over any commutative ring `R`:
`T_{M^{(2)}}(1, 1) = 2^{r(M)} T_M(1, 1)`. -/
theorem thickening_two_aeval_one_one_tuttePoly {R : Type*} [CommRing R] (M : Matroid α)
    [M.Finite] :
    MvPolynomial.aeval ![(1 : R), 1] (M.thickening 2).tuttePoly =
      2 ^ M.rank * MvPolynomial.aeval ![(1 : R), 1] M.tuttePoly := by
  have hv : ![(1 : R), 1] = (fun i ↦ ((![1, 1] : Fin 2 → ℤ) i : R)) := by
    ext i; fin_cases i <;> simp
  rw [hv, aeval_intCast_eq, aeval_intCast_eq, thickening_two_eval_one_one_tuttePoly]
  push_cast; rfl

/-- Sharpness witness for the nonvanishing hypothesis `hy` in `thickening_aeval_tuttePoly`:
at `k = 2` and `y = -1` over `ℚ`, `∑ i ∈ Finset.range 2, (-1 : ℚ) ^ i = 0`, and the formula
fails on `unif 1 1` at `x = 2`. -/
theorem thickening_aeval_tuttePoly_hy_sharpness :
    ∑ i ∈ Finset.range 2, (-1 : ℚ) ^ i = 0 ∧
      MvPolynomial.aeval ![2, (-1 : ℚ)] ((unif 1 1).thickening 2).tuttePoly ≠
        (∑ i ∈ Finset.range 2, (-1 : ℚ) ^ i) ^ (unif 1 1).rank *
          MvPolynomial.aeval ![(∑ i ∈ Finset.Ico 1 2, (-1 : ℚ) ^ i + 2) /
            ∑ i ∈ Finset.range 2, (-1 : ℚ) ^ i, (-1 : ℚ) ^ 2] (unif 1 1).tuttePoly := by
  have hsum : ∑ i ∈ Finset.range 2, (-1 : ℚ) ^ i = 0 := by
    simp [Finset.sum_range_succ]
  have hrhs : (∑ i ∈ Finset.range 2, (-1 : ℚ) ^ i) ^ (unif 1 1).rank *
      MvPolynomial.aeval ![(∑ i ∈ Finset.Ico 1 2, (-1 : ℚ) ^ i + 2) /
        ∑ i ∈ Finset.range 2, (-1 : ℚ) ^ i, (-1 : ℚ) ^ 2] (unif 1 1).tuttePoly = 0 := by
    rw [hsum, unif_rank_eq, min_self, pow_one, zero_mul]
  have hnl0 : (unif 1 1).IsNonloop 0 := by
    rw [← indep_singleton, unif_indep_iff, encard_singleton]; norm_num
  have hnl : ((unif 1 1).thickening 2).IsNonloop (0, 0) :=
    thickening_isNonloop_iff.mpr hnl0
  have hnl1 : ((unif 1 1).thickening 2).IsNonloop (0, 1) :=
    thickening_isNonloop_iff.mpr hnl0
  have hl0 : ¬ ((unif 1 1).thickening 2).IsLoop (0, 0) := hnl.not_isLoop
  have hc0 : ¬ ((unif 1 1).thickening 2).IsColoop (0, 0) :=
    thickening_not_isColoop (by omega : 2 ≤ 2) (0, 0)
  have hdel_E : (((unif 1 1).thickening 2) ＼ {(0, 0)}).E = {(0, 1)} := by
    ext ⟨a, j⟩
    rw [Fin.eq_zero a]
    fin_cases j <;> simp [thickening_ground]
  have hcon_E : (((unif 1 1).thickening 2) ／ {(0, 0)}).E = {(0, 1)} := by
    ext ⟨a, j⟩
    rw [Fin.eq_zero a]
    fin_cases j <;> simp [thickening_ground]
  have hdel_coloop : (((unif 1 1).thickening 2) ＼ {(0, 0)}).IsColoop (0, 1) := by
    rw [isColoop_iff_forall_mem_isBase]
    intro B hB
    have hnl_del : (((unif 1 1).thickening 2) ＼ {(0, 0)}).IsNonloop (0, 1) :=
      delete_isNonloop_iff.mpr ⟨hnl1, by simp⟩
    by_contra hnot
    have hBe : B = ∅ :=
      (subset_singleton_iff_eq.mp (hB.subset_ground.trans hdel_E.subset)).resolve_right
        (fun h ↦ hnot (h ▸ mem_singleton (0, 1)))
    subst hBe
    exact absurd (hB.eq_of_subset_indep hnl_del.indep (empty_subset _))
      (singleton_ne_empty (0, 1)).symm
  have hcon_loop : (((unif 1 1).thickening 2) ／ {(0, 0)}).IsLoop (0, 1) := by
    have hcirc : ((unif 1 1).thickening 2).IsCircuit {(0, 0), (0, 1)} :=
      thickening_two_le_isCircuit_pair (by decide) hnl0
    have hcl := hcirc.mem_closure_sdiff_singleton_of_mem (mem_insert_of_mem _ rfl)
    rw [pair_sdiff_right (by decide)] at hcl
    rw [isLoop_iff, loops, contract_closure_eq, empty_union]
    exact ⟨hcl, by decide⟩
  have hdel_emp : (((unif 1 1).thickening 2) ＼ {(0, 0)}) ＼ {(0, 1)} = emptyOn (Fin 1 × Fin 2) :=
    ground_eq_empty_iff.mp (by rw [delete_ground, hdel_E, Set.sdiff_self])
  have hcon_emp : (((unif 1 1).thickening 2) ／ {(0, 0)}) ＼ {(0, 1)} = emptyOn (Fin 1 × Fin 2) :=
    ground_eq_empty_iff.mp (by rw [delete_ground, hcon_E, Set.sdiff_self])
  have htutte : ((unif 1 1).thickening 2).tuttePoly = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    rw [tuttePoly_eq_add_of_not_isLoop_of_not_isColoop (e := (0, 0)) (by simp [thickening_ground])
        hl0 hc0,
      hdel_coloop.tuttePoly_eq_deleteElem, hdel_emp, emptyOn_tuttePoly, mul_one,
      hcon_loop.tuttePoly_eq, hcon_emp, emptyOn_tuttePoly, mul_one]
  refine ⟨hsum, ?_⟩
  rw [htutte, hrhs, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  norm_num

end TutteThickening

end Matroid
